# Close Blinded Audit R1 Defects (`D1`–`D9`) on `k = 4` Taletskii Package

An independent read-only audit of your package (`FINDINGS.md`, `PROOF_FULL_K4_TALETSKII.md`, `verify_taletskii_k4_full.py`, `SHA256SUMS`) returned **`VERDICT: PASS_WITH_FIXES`** with **0 critical**, **2 major (`D1`, `D2`)**, and **7 minor (`D3`–`D9`)** defects. The principal connected $G_{61}$ witness and infinite connected $\{1,4\}$ family $H_r$ ($\Phi(H_r) > (100137/100000)^{r+1}$) were independently recomputed and confirmed exact.

## Full Audit Report
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/taletskii_k4_blinded_audit/BLINDED_AUDIT_R1.md` completely.

## Mandatory Tasks (Fix EVERY SINGLE Defect `D1`–`D9` Root-Cause Cleanly!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_taletskii_full_k4_attack/`:
1. **`D1` (MAJOR, P:186–188):** Repair the proof/explanation of attaching a leaf to a degree-3 vertex and clearly separate dominating sets from admissible subsets (or prove the exact algebraic effect on $D_4$ and $i$ without false invariance claims!). Check whether any downstream lemma depends on it and verify every algebraic step by exact arithmetic in `verify_taletskii_k4_full.py`.
2. **`D2` (MAJOR, P:232):** Remove or properly qualify the unsupported global extremal claim that $K_6$ alone among connected graphs reaches $22/7$ at surplus $6$ — state strictly what is proved (e.g. exhaustive range $n \le 9$ / proved classes) with zero overclaiming.
3. **`D3` (MINOR, P:195):** State the exact conditioning convention for the outside-weight calculation in the $J$ construction, fixing the two successive leaf factorizations cleanly.
4. **`D4` (MINOR, P:174, 244):** Report the $K_8$ potential entry accurately (exact fraction or honest truncated decimal expansion, never presenting a rounded-up value with `...`).
5. **`D5` (MINOR, P:210–224, 254; F:21; V:497–503, 725–728):** Synchronize the highlighted necessary upper bound on $q$ across `PROOF_FULL_K4_TALETSKII.md`, `FINDINGS.md`, and `verify_taletskii_k4_full.py` so the strongest proved witness bound is stated consistently everywhere!
6. **`D6` (MINOR, F:11; P:244–256):** Qualify "best connected $S=0$ test" honestly — acknowledge regular graphs attain $D_4/i = 1$ (e.g., $K_5$ or 4-regular graphs? Check exact $S=0$ regular case!) and clearly distinguish nonregular connected tests and any stronger extensions of your own nonregular construction noted by the audit.
7. **`D7` (MINOR, F:23; V:13–17, 661–666, 731–749):** Report the exact breakdown of checks transparently (mathematical assertions vs AST/source-hygiene checks vs deliberate negative-control failure tests) rather than lumping them into one opaque total.
8. **`D8` (MINOR, P:100, 270–275; V:441–457, 671–690):** Update `verify_taletskii_k4_full.py` so it parses the ACTUAL adjacency table directly from `PROOF_FULL_K4_TALETSKII.md` and verifies it matches the constructed $G_{61}$ graph (eliminating transcription drift!).
9. **`D9` (MINOR, F:14, 27–28; P:25, 56, 277–284):** Tighten prior-art attribution, historical priority wording, companion-proof references, and repository scope honestly per the audit's exact notes.

## Strict Re-Verification & Seal
- Ensure ZERO vendor/LLM/CLI/workflow names and ZERO `[REDACTED_SECRET:unix_home_path]` host paths appear in `FINDINGS.md`, `PROOF_FULL_K4_TALETSKII.md`, or `verify_taletskii_k4_full.py`.
- Re-run `verify_taletskii_k4_full.py` in all 3 R4 modes (`PYTHONDONTWRITEBYTECODE=1`):
  - `python3 -I -B verify_taletskii_k4_full.py`
  - `python3 -I -O -B verify_taletskii_k4_full.py`
  - `python3 -I -B -W error verify_taletskii_k4_full.py`
  Verify exit 0, empty stderr, zero bare `assert`s, identical deterministic stdout SHA-256 across all 3 modes, and update `FINDINGS.md` with the new SHA-256 and exact check breakdown.
- Regenerate `SHA256SUMS` covering `FINDINGS.md`, `PROOF_FULL_K4_TALETSKII.md`, `verify_taletskii_k4_full.py` and verify `sha256sum -c SHA256SUMS` passes 100%.
- Write a compact `AUDIT_R1_FIX_RECEIPT.md` (`<=30` lines) mapping `D1`–`D9` to exact file:line fixes and the new `3× R4` stdout SHA-256 so we can immediately run a fast R2 blinded re-audit!
