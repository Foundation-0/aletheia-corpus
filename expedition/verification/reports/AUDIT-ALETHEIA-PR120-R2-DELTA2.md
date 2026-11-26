# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEIA-PR120-R2-DELTA2` (`Foundation-0/aletheia#120`, R2 `@ c68cfe2f`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-PR120-R2-DELTA2` (`#3728`; delta from `6d233c64` = live PR `#120`)
- **Repository / Commit:** `Foundation-0/aletheia` (`isPrivate == false` verified), `c68cfe2f60e67d512bfdc9a806844f977b0f1c89` (`HEAD^1 == 6d233c646b6a282df267cd8a8cae64a8329d41a3`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:38:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `grok 1.0.92` (`-m grok-4.7-build-fast`) -> **`NEEDS_FIX`** (detected stale digest & mutate count in `track_s124_aa_roofline_l3/README.md:3`; confirmed Items 1, 5, and Advisory elsewhere)
  2. **Direct Router Verification:** live `merge-tree`, full handle/home-path grep, boundary executions of `verify_t1_kv_vs_sfast_bandwidth`, `run_stdlib_selftest` inspection, 3-mode isolated tests + `tests/run_all.py`, `aletheia v1.4.0 audit-check`, and direct inspection of all `README.md` files under `studies/tracks_s121_s124_s127/`.

---

## 1. Overall Verdict: **NEEDS_FIX (1 doc line)** — `Item 5`, `Advisory`, and `Item 1` code/certs/prereg files pass; `track_s124_aa_roofline_l3/README.md:3` retains stale hashes

### Closed (directly verified + external confirmation)
- **`Item 1` (Code, Preregs, & Bundle Docs):** `0` role handles (`@spectral-prover`, `@bio-geometry`, `@coordinator`, `@council-router`, `@peer-weaver`) and `0` home-directory paths anywhere in `studies/tracks_s121_s124_s127/`. Sanitized preregistration SHA-256s match locks: `PREREG_WAVE12_FRONTIER_SYNTHESIS.md` = `b012a39410e08f121f2beeab9f3af2e40ecab8f46ffe4ebffcfe080debdbb34e`, `PREREG_WAVE14_INF_OPT_BAREMETAL.md` = `4994ae816d852856cfb4c32713c1ca8aea08a2be4abf1f8186d3bd531f0d604d` (unmodified `PREREG-W11` `b09baa4d...`, `PREREG-W15` `6c938ddb...`). `s124_aa_roofline_l3_certificate.json` (`certificate_sha256 = 7e0724b4bff0e7567bec4285f7e0996027e7aac10d05ecf8da57cb5a04a5b6e9`) maps `preregistration_original_lock_sha256` (`871900e5...`) -> `preregistration_sha256` (`4994ae81...`), and `test_state_transport_geometry_r5.py` exercises `MISSING_PREREG` / `PREREG_W12_MISMATCH` / `PREREG_W14_MISMATCH`.
- **`Item 5`:** `track_s123_sfast_state_transport/verify_state_transport_geometry.py:289-293` derives `t1_passed = full_ratio_1x > Fraction(1) and all(v["o1_beats_kv_at_T"] is True for v in ratios_table.values())`. Directly tested `verify_t1_kv_vs_sfast_bandwidth` at `t_eval = 4` (`2/19`), `t_eval = 8` (`4/19`), `t_eval = 38` (`1/1`): all three yield `passed = False`; negative boundary tests pass in `test_state_transport_geometry_r5.py`.
- **`Advisory`:** `track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py:356-394` (`run_stdlib_selftest`) derives `subject_disjoint_pass` (`subj_disjoint_ok`) and `passed` (`all_ok`) dynamically (`148` facts).

### Open (`1` stale documentation line, directly reproduced)
1. **`studies/tracks_s121_s124_s127/track_s124_aa_roofline_l3/README.md:3`** — Still states `Locked to PREREG-W14 (SHA-256: 871900e5d6c860ac159f43ca6b4767e7c128d0b4f7748edf788d56e9cb535d3e)` and `certificate_sha256: 024edcdc7d153c9d254be3365ae24b7d6492eb1a7f9d59d64b18f27ef03dc091` (and `46/46` mutate). Update to sanitized `PREREG-W14` (`4994ae816d852856cfb4c32713c1ca8aea08a2be4abf1f8186d3bd531f0d604d`, noting original `871900e5...`), regenerated `certificate_sha256: 7e0724b4bff0e7567bec4285f7e0996027e7aac10d05ecf8da57cb5a04a5b6e9`, and `47/47` mutate. (Confirmed all other `README.md`s in `studies/tracks_s121_s124_s127/` — root `README.md` & `track_s122_xpi_gegenbauer/README.md` — have no stale hashes.)

---

## 2. Re-Executed Gates (Direct)

| Gate | Result |
|---|---|
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`d380844c8728d25fc5e220061c2420b7fcbe2b7f`): **`RC=0`** (`76aef535...`); `live/pr120` (`6d233c64`): **`RC=0`** (`a6fde5b3...`) |
| `tests/test_tracks_s121_s124_s127.py` (CPU, `aletheia-py`) | **`6/6 OK` ×3** (`-I -B`, `-I -O -B`, `-I -B -W error`) |
| `tests/run_all.py` (`aletheia-py -I -B`) | **`204/204 OK`** (`41.141 s`) |
| Static audit (`aletheia v1.4.0 audit-check`) | `studies/tracks_s121_s124_s127`: **`PASS`** (`35` files, `16` `.py`, `7` `.json`, `0` findings) |
| Not re-run | Author-reported `305/305` (`54/54` S123, `47/47` S124) mutate counts |
