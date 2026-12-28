# Blinded 7-Gate Audit — Exact Rank 17 of the Fixed `⟨4,4,4⟩` Remainder Core `T_core`

You are an independent adversarial verifier performing a blinded 7-gate pre-PR audit.
**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Cap every command at `<= 60s` (`timeout 60`). Start by cleaning any stale `/tmp/audit_tcore/` (`rm -rf /tmp/audit_tcore && mkdir -p /tmp/audit_tcore`) and delete `/tmp/audit_tcore/` before finishing. Keep `deliverable/` 100% read-only and re-verify `SHA256SUMS` at the end!
- **TIME BUDGET (`<= 14 min` total):** Complete all 7 gates efficiently and write `BLINDED_AUDIT_PLAY2_TCORE.md` BEFORE minute 15 (do not iterate on extra scratch C fuzzers beyond one clean differential verification of the orbit/support test!).

## Target Package
- Package directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/`
- Reference input scheme: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/schemes/q444.json`

## Mandatory 7 Gates
1. **Gate 1 — Manifest & File Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` (100% OK before and after all runs!).
   - Verify 1:1 census (every non-manifest file covered), zero `__pycache__`, zero `.pyc`, zero symlinks, zero weight files, zero bare `assert`s in Python files.
2. **Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan (R1):**
   - Recursive case-insensitive scan across EVERY file in `deliverable/` (including any log files!) for `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dashes (`—`), en dashes (`–`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `ASTRA`, `OPUS`, `CODEX`, `CLAUDE`, `sprint_dec24`, `expedition`, `open_frontier`, `../`.
   - Zero hits allowed!
3. **Gate 3 — Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on ALL `.md` files in `deliverable/` (`README.md`, `RESULTS.md`, etc.). Must pass `0/0`.
4. **Gate 4 — Zero-Shared-Code Independent Mathematical Verification (R2 — CRITICAL!):**
   Write a clean from-scratch Python verifier in `/tmp/audit_tcore/verify_indep.py` (ZERO imports from `deliverable/src/`) and verify EVERY headline mathematical claim:
   - **(a) Exact `T_B` & SNF `(1^8, 0^8)`:** Rebuild `T_A` (32 integral terms) and `T_B = T_{⟨4,4,4⟩} - T_A` from raw `q444.json`. Verify all 3 flattenings of `T_B` have exact integer Smith Normal Form with 8 ones and 8 zeros (confirming unimodular integer projection preserves minimum integer rank: `R_ℤ(T_B) = R_ℤ(T_core)`!).
   - **(b) Exact 17-Term Integer Witness (`data/integer17.txt`) & 18-Term Ternary Witness:** Independently parse `data/integer17.txt` (and any ternary 18-term witness), check ALL entries are exact integers (max abs value `<= 2`), sum the 17 outer products, and confirm 100% bit-exact agreement on all `512` core entries AND all `4,096` ambient entries of `T_B` (and thus `T_A + T_B_int17 = T_{⟨4,4,4⟩}` with `32 + 17 = 49` integer products!).
   - **(c) Soundness Audit of the Exhaustive `R_{𝔽_2}(T_core) ≥ 17` Proof:**
     - Read the exact proof explanation in `RESULTS.md` AND the proof/search code in `deliverable/src/` line by line!
     - Independently verify the `255` nonzero contractions in each mode over `𝔽_2` (exact minimum slice rank & weight distribution!).
     - Independently verify the linear-code / weight-domination argument: why a hypothetical 16-term `𝔽_2` decomposition forces a linear code word (or dual vector) whose Hamming weight dominates every contraction's slice rank, why minimum weight `≥ 5` is impossible, and carefully check the `357` symmetry orbits (`68,040` matrix factorizations) and `30` surviving cases for ANY missed symmetry case, off-by-one bug, or hidden assumption!
     - Explicitly verify at least a randomized/exhaustive cross-check of the orbit reduction & the `30` support tests!
   - **(d) Structural Claims Spot-Check:** Verify first coordinate slice has rank 4 in every mode over `ℚ`, and check the recorded octic determinant polynomial / irreducibility / dyadic rank `≤ 16` / `𝔽_3` rank bounds consistency!
5. **Gate 5 — Code Security & Python R4 Parity:**
   - Run the deliverable's own test/verifier scripts in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1` on a clean copy (or confirm `deliverable/` has zero `__pycache__` and unchanged `SHA256SUMS` after).
6. **Gate 6 — Honest Scope Check:**
   - Verify `README.md` and `RESULTS.md` clearly state that unrestricted integer rank of `⟨4,4,4⟩` remains open (`49` is the exact minimum holding the 32 integral terms `A` fixed!).
7. **Gate 7 — Cleanup & Verdict:**
   - Delete `/tmp/audit_tcore/`.
   - Re-verify `sha256sum -c SHA256SUMS` inside `deliverable/`.
   - Write complete audit report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/BLINDED_AUDIT_PLAY2_TCORE.md`
   - Put a clear `## VERDICT: PASS` (ONLY if `R1 = 0` and `R2 = 0`) or `## VERDICT: FAIL` at the top with a 7-gate table and exact remediation if any gate fails.
