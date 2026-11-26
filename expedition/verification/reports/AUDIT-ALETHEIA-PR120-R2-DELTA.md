# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEIA-PR120-R2-DELTA` (`Foundation-0/aletheia#120`, R2 `@ eb272a04`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-PR120-R2-DELTA` (`#3708` / `#3711`; closes Review `6073192146` Items 1–9)
- **Commit:** `eb272a048187396b2872e3d26a3754575f460a6c` (strict-FF child of pushed PR head `6d233c646b6a282df267cd8a8cae64a8329d41a3`; `23` files, `+1061/-116`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:21:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`) -> **`PASS`** (all 9 items reported closed)
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`) -> **`NEEDS_FIX`** (Items 1 and 5 open; 2, 3, 4, 6, 7, 8, 9 closed)
  3. **Direct Router Verification** — reviewers disagreed on Items 1 and 5; both open findings reproduced directly.

---

## 1. Overall Verdict: **NEEDS_FIX (minor)** — 7/9 items closed; Items 1 and 5 need one more small pass

### Closed (both reviewers + direct where noted)
- **Item 2** S124 verdicts derived from `_g1/_g2/_g3_gate_ok` ternaries (`verify_s124_aa_roofline_l3.py:543-545`, direct grep); R5 flips each gate -> `FALSIFIED`.
- **Item 3** S122 `--check` re-grades from stored seed metrics; rehashed MSE edit -> `SUMMARY_METRIC_MISMATCH`, verdict flip -> `GRADED_VERDICT_MISMATCH` (`test_bench_gegenbauer_r5.py:171-215`).
- **Item 4** S121 Zone-B receipt bound to results payload/file hashes and to `profile_sha256` of the shipped `ux582hs-rtx3080-8gb.toml`; `energy_power_status = UNCONTROLLED_LAPTOP_TELEMETRY_NOT_AN_ENERGY_CLAIM`.
- **Items 6–9** claim-label taxonomy (`README.md`), neutral notes on the merged kernel PR and standalone compiler repo, S121 `--check` clean rc 2 on `LoopCDGeometryError`, CI coverage documented and the unified test now runs `--check-zone-b` and S122 `--check`.

### Open
1. **Item 1 — preregistrations ship with collaborator handles.** The four files are in-tree and their SHA-256 values match the code/README locks (`b09baa4d…`, `08ce3b2a…`, `871900e5…`, `6c938ddb…`; `0` home paths). But directly reproduced: `preregistrations/PREREG_WAVE12_FRONTIER_SYNTHESIS.md:50` contains `@spectral-prover` and `preregistrations/PREREG_WAVE14_INF_OPT_BAREMETAL.md:32` contains `@bio-geometry` (absent from the parent tree). Because the locks pin exact bytes, the clean fix is to ship sanitized copies, pin their new SHA-256 values, and record the original-lock -> sanitized-copy mapping (a one-line provenance table), rather than editing a pinned file in place. *(Internal `EXP-Q…`/`PREREG-W…` IDs already appear in the parent tree, so they are not new leaks.)*
2. **Item 5 — S123 T1 `passed` is effectively tautological.** Directly reproduced at `track_s123_sfast_state_transport/verify_state_transport_geometry.py:293`: `t1_passed = full_ratio_1x > Fraction(0) and all("o1_beats_kv_at_T" in v for v in ratios_table.values())` checks key *presence*, not the stored boolean `o1_beats_kv_at_T = ratio_full > 1` (`:289`). A ratio of exactly `1` yields `passed = True` while `o1_beats_kv_at_T = False`; the boundary test (`test_state_transport_geometry_r5.py:45-48`) does not require `passed` to fall. Fix: derive `t1_passed` from the stored booleans (and the intended crossover condition) and add a negative test.

### Advisory
- `run_stdlib_selftest` still sets `"passed": True` literally (`run_w11_live_loopcd_platosphere.py:374-375`) — outside the nine items.

## 2. Re-Executed Gates (Direct)

| Gate | Result |
|---|---|
| Lineage | `HEAD^1 = 6d233c64…` = live PR `#120` `headRefOid` (strict FF) |
| Merge-tree vs live `main` | scratch clone, `Foundation-0/aletheia` `main @ d380844c`: **RC=0** (tree `8cb4a8c0…`) |
| Suites (torch venv, CPU) | `tests/run_all.py` RC=0; `tests/test_tracks_s121_s124_s127.py` OK in `-I -B`, `-I -O -B`, `-I -B -W error` |
| Static audit | `aletheia audit-check studies/tracks_s121_s124_s127 --strict-ancestors --strict-unseeded`: **PASS** (`35` files, `16` `.py`, `7` `.json`, `0` leaks/pycache/bare asserts) |
| Not re-run | author-reported `305/305` mutate |

### SHA-256 (key delta files)
- `preregistrations/PREREG_W11_LIVE_LOOPCD_PLATOSPHERE.md`: `b09baa4d6adab2b2883064b294b7e66656b135bca09ee672d50f60e14539ef05`
- `preregistrations/PREREG_WAVE12_FRONTIER_SYNTHESIS.md`: `08ce3b2a752107b17fa67c3f530b6d28706b5115fc01349f146aaf18fa74f031`
- `preregistrations/PREREG_WAVE14_INF_OPT_BAREMETAL.md`: `871900e5d6c860ac159f43ca6b4767e7c128d0b4f7748edf788d56e9cb535d3e`
- `preregistrations/PREREG_WAVE15_TENSORFOLD_RATNCAP_PSYCHOSCRIPT.md`: `6c938ddb41b912f01dba3ccb58e3f8cb54ebe60f93f6bc0eaec134bc93f189a0`
- `track_s123_sfast_state_transport/verify_state_transport_geometry.py`: `608e3e4449aae7752d609dd0c8ab2c78e10c976a0239eacf70f82ee85300d6ec`
