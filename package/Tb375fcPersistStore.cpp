/* SPDX-License-Identifier: BSD-2-Clause-Patent
 * TB375FC / MT6897 bounded UFS LUN2 persistence store for iPadOS 27 NativeRamBlock PersistOverlay.
 *
 * Boot-arg gated:
 *   data-persist=0 (default): completely disabled (volatile RAM Data disk)
 *   data-persist=1          : strictly READ-ONLY probe (verifies live GPT + samples target LBA window, ZERO writes)
 *   data-persist=2          : bounded READ-WRITE PersistOverlay strictly inside this 256 GB tablet's
 *                             tb_ipados free area [49,897,720 .. 62,410,743]
 *
 * Hard Triple-OS Safety Guarantees:
 *   - SINGLE write zone ONLY: [49,897,720 .. 62,410,744) (12,513,024 blocks = 47.73 GiB).
 *   - This tablet's GPT: userdata [2,803,712 .. 45,633,527], tb_ipados [45,633,528 .. 62,410,743].
 *   - Read-only root windows inside tb_ipados: OS [45,633,784 .. 49,172,215], SystemOS [49,172,216 .. 49,884,407],
 *     AppOS [49,884,408 .. 49,897,719]; the write zone starts strictly after all three.
 *   - Live LUN2 GPT verification (LBA 1 "EFI PART", "userdata" and "tb_ipados" names and bounds) required before open.
 *   - Underlying Tb375fcUfsTransport independently enforces [49,897,720 .. 62,410,744) directly on every WRITE(10) UPIU CDB.
 */
#include <IOKit/IOLib.h>
#include <pexpert/pexpert.h>
#include <stdint.h>
#include <string.h>
#include "Tb375fcUfsTransport.h"

extern "C" {
extern volatile uint64_t native_data_persist_writes;
extern volatile uint64_t native_data_persist_syncs;
}

namespace {
constexpr uint32_t kPersistFirstLba      = 49897720u; /* tb_ipados free area start, strictly after OS+SystemOS+AppOS windows */
constexpr uint32_t kPersistCeilExcl      = 62410744u; /* tb_ipados end exclusive (last LBA 62410743) */
constexpr uint32_t kPersistMaxBlocks     = kPersistCeilExcl - kPersistFirstLba; /* 12,513,024 blocks = 47.73 GiB */
constexpr uint32_t kUserdataFirstLba     = 2803712u;
constexpr uint32_t kUserdataLastLba      = 45633527u; /* 256 GB TB375FC Android userdata (strictly below tb_ipados) */
constexpr uint32_t kIpadOsFirstLba       = 45633528u;
constexpr uint32_t kIpadOsLastLba        = 62410743u;
constexpr unsigned kBusyRetries          = 2000u;

static uint32_t g_mode = 0;
static uint32_t g_first_lba = 0;
static uint32_t g_win_blocks = 0;
static bool     g_opened = false;

/* Bring-up diagnostics (2027-01-01): rate-limited status + sampled write-through verification. */
static uint32_t g_vlock = 0;
static uint8_t  g_vbuf[4096];
static uint8_t  g_selftest_a[65536];
static uint64_t g_wcalls, g_wblocks, g_wfail, g_syncs, g_sfail, g_vruns, g_vfail, g_stat_next_w = 2048u;

static uint32_t rd_le32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t rd_le64(const uint8_t *p)
{
    uint64_t v = 0;
    for (unsigned i = 0; i < 8; ++i) v |= (uint64_t)p[i] << (i * 8);
    return v;
}

static int ufs_read_retry(uint32_t lba, uint32_t count, void *dst)
{
    for (unsigned r = 0; ; ++r) {
        int rc = tb375fc_ufs_read_blocks(lba, count, dst);
        if (rc != -(int)TB375FC_UFS_BUSY || r >= kBusyRetries) return rc;
        IOSleep(1);
    }
}

static int ufs_write_retry(uint32_t lba, uint32_t count, const void *src, int fua)
{
    for (unsigned r = 0; ; ++r) {
        int rc = tb375fc_ufs_write_blocks(lba, count, src, fua);
        if (rc != -(int)TB375FC_UFS_BUSY || r >= kBusyRetries) return rc;
        IOSleep(1);
    }
}

static int ufs_sync_retry(void)
{
    for (unsigned r = 0; ; ++r) {
        int rc = tb375fc_ufs_sync_cache();
        if (rc != -(int)TB375FC_UFS_BUSY || r >= kBusyRetries) return rc;
        IOSleep(1);
    }
}

static void log_cmd_diag(const char *what, uint32_t lba, uint32_t count, int fua, int rc)
{
    uint32_t d[6] = {0, 0, 0, 0, 0, 0};
    tb375fc_ufs_get_last_cmd_diag(d);
    IOLog("Tb375fcPersistStore(iPadOS27): %s lba=%u count=%u fua=%d rc=%d ocs=%u resp0=0x%x scsi=%u key=%u asc=0x%x ascq=0x%x\n",
          what, lba, count, fua, rc, d[0], d[1], d[2], d[3], d[4], d[5]);
}

static int reset_requested(void)
{
    uint32_t v = 0;
    return PE_parse_boot_argn("data-reset", &v, sizeof(v)) && (v == 1u || v == 2u);
}

static uint8_t selftest_byte(uint32_t i, uint8_t seed)
{
    return (uint8_t)(((i * 131u) ^ (i >> 7) ^ (i >> 15) ^ seed) & 0xffu);
}

/* Raw transport self-test on the last 32 blocks of the window (fresh/reset boots only: all overlay
 * bits are about to be cleared, so the pages carry no live data). FUA=1 writes, read back, compare. */
static void raw_selftest(uint32_t first_lba, uint32_t window_blocks)
{
    if (window_blocks < 64u) return;
    const uint32_t rel = window_blocks - 32u;
    const uint32_t lba = first_lba + rel;
    unsigned passes_ok = 0;
    for (unsigned pass = 0; pass < 2u; ++pass) {
        const uint8_t seed = (uint8_t)(pass ? 0x5au : 0xa5u);
        unsigned ok = 1;
        for (unsigned chunk = 0; chunk < 2u && ok; ++chunk) {
            for (uint32_t i = 0; i < 65536u; ++i) g_selftest_a[i] = selftest_byte(chunk * 65536u + i, seed);
            int wrc = tb375fc_ufs_write_blocks(lba + chunk * 16u, 16u, g_selftest_a, 1);
            if (wrc != 0) { ok = 0; log_cmd_diag("SELFTEST write FAILED", lba + chunk * 16u, 16u, 1, wrc); }
        }
        for (unsigned chunk = 0; chunk < 2u && ok; ++chunk) {
            for (uint32_t k = 0; k < 16u && ok; ++k) {
                const uint32_t vlba = lba + chunk * 16u + k;
                int rrc = ufs_read_retry(vlba, 1u, g_vbuf);
                if (rrc != 0) { ok = 0; log_cmd_diag("SELFTEST read FAILED", vlba, 1u, 1, rrc); break; }
                for (uint32_t i = 0; i < 4096u; ++i) {
                    uint8_t want = selftest_byte((chunk * 16u + k) * 4096u + i, seed);
                    if (g_vbuf[i] != want) {
                        IOLog("Tb375fcPersistStore(iPadOS27): SELFTEST MISMATCH pass=%u lba=%u off=%u got=%02x want=%02x\n",
                              pass, vlba, i, g_vbuf[i], want);
                        ok = 0;
                        break;
                    }
                }
            }
        }
        if (ok) ++passes_ok;
    }
    IOLog("Tb375fcPersistStore(iPadOS27): SELFTEST 32blk rel=%u/%u passes_ok=%u/2 fua=1\n",
          rel, window_blocks, passes_ok);
}

static uint32_t count_nonzero(const uint8_t *buf, size_t n)
{
    uint32_t nz = 0;
    for (size_t i = 0; i < n; ++i) {
        if (buf[i] != 0) ++nz;
    }
    return nz;
}
} // namespace

extern "C" {

unsigned native_ufs_store_mode(void)
{
    uint32_t mode = 0;
    if (!PE_parse_boot_argn("data-persist", &mode, sizeof(mode))) return 0;
    if (mode == 1u || mode == 2u) return mode;
    return 0;
}

/* Returns 0 on verified LUN2 GPT match, non-zero on any mismatch or I/O error. */
unsigned native_ufs_store_gpt_check(void)
{
    uint8_t *blk = static_cast<uint8_t *>(IOMalloc(4096));
    if (!blk) return 10u;

    int rc = ufs_read_retry(1u, 1u, blk);
    if (rc != 0) {
        IOFree(blk, 4096);
        return 1u;
    }
    if (memcmp(blk, "EFI PART", 8) != 0) {
        IOFree(blk, 4096);
        return 2u;
    }
    const uint64_t entry_lba  = rd_le64(blk + 72);
    const uint32_t num_entries = rd_le32(blk + 80);
    const uint32_t entry_size = rd_le32(blk + 84);
    if (entry_lba != 2ULL || entry_size != 128u || num_entries < 80u || num_entries > 256u) {
        IOFree(blk, 4096);
        return 3u;
    }

    bool found = false, found_ipados = false;
    uint64_t ud_first = 0, ud_last = 0, ip_first = 0, ip_last = 0;
    const uint32_t per_block = 4096u / entry_size;
    const uint32_t table_blocks = (num_entries + per_block - 1u) / per_block;
    for (uint32_t b = 0; b < table_blocks; ++b) {
        if (ufs_read_retry((uint32_t)entry_lba + b, 1u, blk) != 0) {
            IOFree(blk, 4096);
            return 4u;
        }
        for (uint32_t e = 0; e < per_block; ++e) {
            const uint32_t idx = b * per_block + e;
            if (idx >= num_entries) break;
            const uint8_t *ent = blk + e * entry_size;
            static const char kTarget[9] = "userdata";
            static const char kIpadTarget[10] = "tb_ipados";
            bool match = true, match_ipados = true;
            for (unsigned c = 0; c < 9; ++c) {
                uint16_t ch = (uint16_t)ent[56 + c * 2] | ((uint16_t)ent[57 + c * 2] << 8);
                if (ch != (uint16_t)kTarget[c]) { match = false; break; }
            }
            for (unsigned c = 0; c < 10; ++c) {
                uint16_t ch = (uint16_t)ent[56 + c * 2] | ((uint16_t)ent[57 + c * 2] << 8);
                if (ch != (uint16_t)kIpadTarget[c]) { match_ipados = false; break; }
            }
            if (match) {
                ud_first = rd_le64(ent + 32);
                ud_last  = rd_le64(ent + 40);
                found = true;
            }
            if (match_ipados) {
                ip_first = rd_le64(ent + 32);
                ip_last  = rd_le64(ent + 40);
                found_ipados = true;
            }
        }
    }
    IOFree(blk, 4096);
    if (!found || !found_ipados) return 5u;
    if (ud_first != kUserdataFirstLba || ud_last != kUserdataLastLba) {
        IOLog("Tb375fcPersistStore(iPadOS27): GPT userdata mismatch got=[%llu..%llu] want=[%u..%u]\n",
              ud_first, ud_last, kUserdataFirstLba, kUserdataLastLba);
        return 6u;
    }
    if (ip_first != kIpadOsFirstLba || ip_last != kIpadOsLastLba) {
        IOLog("Tb375fcPersistStore(iPadOS27): GPT tb_ipados mismatch got=[%llu..%llu] want=[%u..%u]\n",
              ip_first, ip_last, kIpadOsFirstLba, kIpadOsLastLba);
        return 7u;
    }
    return 0u;
}

int native_ufs_store_open(uint64_t window_blocks, uint64_t *first_lba_out, const char **why_out)
{
    const uint32_t mode = native_ufs_store_mode();
    if (mode != 1u && mode != 2u) {
        if (why_out) *why_out = "data-persist not enabled";
        return 0;
    }
    if (window_blocks == 0 || window_blocks > kPersistMaxBlocks) {
        if (why_out) *why_out = "window_blocks exceeds 256 GB tb_ipados free zone";
        return 0;
    }
    const unsigned gpt = native_ufs_store_gpt_check();
    if (gpt != 0u) {
        if (why_out) *why_out = "live LUN2 GPT check failed";
        return 0;
    }
    const uint32_t chosen_first = kPersistFirstLba;
    const uint64_t end_lba_excl = (uint64_t)chosen_first + window_blocks;
    if (end_lba_excl > kPersistCeilExcl) {
        if (why_out) *why_out = "window exceeds tb_ipados ceiling 62410744";
        return 0;
    }

    uint8_t *sample = static_cast<uint8_t *>(IOMalloc(4096));
    uint32_t sample_nz[5] = {0, 0, 0, 0, 0};
    char hdr_sig[9] = "........";
    if (sample) {
        const uint32_t offsets[5] = {
            0u,
            (uint32_t)(window_blocks / 4u),
            (uint32_t)(window_blocks / 2u),
            (uint32_t)((window_blocks * 3u) / 4u),
            (uint32_t)(window_blocks - 1u),
        };
        for (unsigned i = 0; i < 5u; ++i) {
            if (ufs_read_retry(chosen_first + offsets[i], 1u, sample) == 0) {
                sample_nz[i] = count_nonzero(sample, 4096);
                if (i == 0u) {
                    for (unsigned c = 0; c < 8u; ++c) {
                        hdr_sig[c] = (sample[c] >= 32 && sample[c] < 127) ? (char)sample[c] : '.';
                    }
                    hdr_sig[8] = '\0';
                }
            } else {
                sample_nz[i] = 0xffffffffu;
            }
        }
        IOFree(sample, 4096);
    }

    if (mode == 2u) {
        int wrc = tb375fc_ufs_set_write_window(2u, chosen_first, (uint32_t)window_blocks);
        if (wrc != 0) {
            IOLog("Tb375fcPersistStore(iPadOS27): set_write_window failed rc=%d\n", wrc);
            if (why_out) *why_out = "set_write_window rejected";
            return 0;
        }
    }

    g_mode = mode;
    g_first_lba = chosen_first;
    g_win_blocks = (uint32_t)window_blocks;
    g_opened = true;
    if (first_lba_out) *first_lba_out = chosen_first;
    IOLog("Tb375fcPersistStore(iPadOS27): OPEN mode=%u (%s) lba=[%u..%u] blocks=%u gpt=0 hdr='%s' sample_nz=(%u,%u,%u,%u,%u)\n",
          mode, (mode == 2u) ? "RW" : "RO-PROBE",
          chosen_first, (uint32_t)(end_lba_excl - 1ULL), g_win_blocks, hdr_sig,
          sample_nz[0], sample_nz[1], sample_nz[2], sample_nz[3], sample_nz[4]);
    if (mode == 2u && reset_requested()) {
        raw_selftest(chosen_first, (uint32_t)window_blocks);
    }
    return 1;
}

int native_ufs_store_read(uint64_t rel_block, uint32_t count, void *dst)
{
    if (!g_opened || !dst || !count || rel_block >= g_win_blocks || count > g_win_blocks - rel_block) {
        return 0;
    }
    uint8_t *p = static_cast<uint8_t *>(dst);
    uint32_t lba = g_first_lba + (uint32_t)rel_block;
    while (count > 0u) {
        uint32_t chunk = (count > TB375FC_UFS_MAX_BLOCKS) ? TB375FC_UFS_MAX_BLOCKS : count;
        int rc = ufs_read_retry(lba, chunk, p);
        if (rc != 0) {
            IOLog("Tb375fcPersistStore(iPadOS27): read failed lba=%u count=%u rc=%d\n", lba, chunk, rc);
            return 0;
        }
        lba += chunk;
        p += (size_t)chunk * 4096u;
        count -= chunk;
    }
    return 1;
}

static int store_write_common(uint64_t rel_block, uint32_t count, const void *src, int fua)
{
    if (!g_opened || g_mode != 2u || !src || !count || rel_block >= g_win_blocks || count > g_win_blocks - rel_block) {
        return 0;
    }
    const uint8_t *base = static_cast<const uint8_t *>(src);
    const uint32_t first_lba = g_first_lba + (uint32_t)rel_block;
    const uint8_t *p = base;
    uint32_t lba = first_lba;
    uint32_t rem = count;
    while (rem > 0u) {
        uint32_t chunk = (rem > TB375FC_UFS_MAX_BLOCKS) ? TB375FC_UFS_MAX_BLOCKS : rem;
        int rc = ufs_write_retry(lba, chunk, p, fua);
        if (rc != 0) {
            uint64_t nf = __atomic_add_fetch(&g_wfail, 1u, __ATOMIC_RELAXED);
            if (nf <= 12u || (nf & 63u) == 0u) log_cmd_diag("write FAILED", lba, chunk, fua, rc);
            return 0;
        }
        lba += chunk;
        p += (size_t)chunk * 4096u;
        rem -= chunk;
    }
    uint64_t nw = __atomic_add_fetch(&g_wcalls, 1u, __ATOMIC_RELAXED);
    __atomic_fetch_add(&g_wblocks, count, __ATOMIC_RELAXED);
    __atomic_fetch_add(&native_data_persist_writes, count, __ATOMIC_RELAXED);

    /* Every 64th write: read back the first and last block just written and compare. */
    if ((nw & 63u) == 0u && __sync_lock_test_and_set(&g_vlock, 1u) == 0u) {
        for (unsigned which = 0; which < 2u; ++which) {
            const uint32_t vlba = which ? (first_lba + count - 1u) : first_lba;
            const uint8_t *want = base + (size_t)(vlba - first_lba) * 4096u;
            __atomic_fetch_add(&g_vruns, 1u, __ATOMIC_RELAXED);
            int rrc = ufs_read_retry(vlba, 1u, g_vbuf);
            if (rrc != 0) {
                uint64_t nf = __atomic_add_fetch(&g_vfail, 1u, __ATOMIC_RELAXED);
                if (nf <= 12u || (nf & 63u) == 0u) log_cmd_diag("VERIFY READ FAILED", vlba, 1u, fua, rrc);
                continue;
            }
            if (memcmp(g_vbuf, want, 4096u) != 0) {
                uint64_t nf = __atomic_add_fetch(&g_vfail, 1u, __ATOMIC_RELAXED);
                unsigned off = 0;
                while (off < 4096u && g_vbuf[off] == want[off]) ++off;
                if (nf <= 12u || (nf & 63u) == 0u)
                    IOLog("Tb375fcPersistStore(iPadOS27): VERIFY MISMATCH lba=%u fua=%d off=%u got=%02x%02x%02x%02x want=%02x%02x%02x%02x vruns=%llu vfail=%llu\n",
                          vlba, fua, off, g_vbuf[off], g_vbuf[(off + 1u) & 4095u], g_vbuf[(off + 2u) & 4095u],
                          g_vbuf[(off + 3u) & 4095u], want[off], want[(off + 1u) & 4095u], want[(off + 2u) & 4095u],
                          want[(off + 3u) & 4095u], g_vruns, nf);
            }
        }
        __sync_lock_release(&g_vlock);
    }
    if (nw >= g_stat_next_w) {
        g_stat_next_w = nw + 2048u;
        IOLog("Tb375fcPersistStore(iPadOS27): STAT wcall=%llu wblk=%llu sync=%llu wfail=%llu sfail=%llu vruns=%llu vfail=%llu\n",
              g_wcalls, g_wblocks, g_syncs, g_wfail, g_sfail, g_vruns, g_vfail);
    }
    return 1;
}

int native_ufs_store_write(uint64_t rel_block, uint32_t count, const void *src)
{
    return store_write_common(rel_block, count, src, 1);
}

int native_ufs_store_write_cached(uint64_t rel_block, uint32_t count, const void *src)
{
    return store_write_common(rel_block, count, src, 0);
}

int native_ufs_store_sync(void)
{
    if (!g_opened || g_mode != 2u) return 0;
    int rc = ufs_sync_retry();
    if (rc != 0) {
        uint64_t nf = __atomic_add_fetch(&g_sfail, 1u, __ATOMIC_RELAXED);
        if (nf <= 12u || (nf & 63u) == 0u) log_cmd_diag("sync_cache FAILED", 0u, 0u, 0, rc);
        return 0;
    }
    uint64_t ns = __atomic_add_fetch(&g_syncs, 1u, __ATOMIC_RELAXED);
    __atomic_fetch_add(&native_data_persist_syncs, 1, __ATOMIC_RELAXED);
    if ((ns & 255u) == 0u)
        IOLog("Tb375fcPersistStore(iPadOS27): STAT wcall=%llu wblk=%llu sync=%llu wfail=%llu sfail=%llu vruns=%llu vfail=%llu\n",
              g_wcalls, g_wblocks, g_syncs, g_wfail, g_sfail, g_vruns, g_vfail);
    return 1;
}

} // extern "C"
