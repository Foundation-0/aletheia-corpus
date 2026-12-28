# Brief: Independent Blinded 7-Gate Audit — FMM Exact Integrality Rigidity & Ternary Search Study

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

You are conducting a strict, independent, adversarial, read-only, CPU-only pre-PR audit of a pure-mathematics computational & algebraic study on Fast Matrix Multiplication integrality rigidity. Do NOT modify any file inside `deliverable/` and do NOT push or open any PR.

## Candidate Artifacts to Audit
- Deliverable root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/`
- Summary report (cross-check only): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/ASTRA_PLAY2_FMM_REPORT.md`

## Output Verdict Report
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/BLINDED_AUDIT_PLAY2_FMM.md`

## Mandatory 7-Gate Audit Checklist (`PYTHONDONTWRITEBYTECODE=1`)
1. **Manifest & File Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and verify 100% OK, 1:1 census (every file except `SHA256SUMS` covered), 0 `__pycache__`/`.pyc`, 0 symlinks, 0 model weights, check `du -sh deliverable/`.
2. **Leak, Secret, Host-Path & Internal-ID Scan:**
   - Recursively grep `deliverable/` for `/home/`, `shahid`, secrets (`hf_`, `ghp_`, `sk-`, `AIza`), em dashes (`—`), and internal tracking IDs (`Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `ASTRA`, `#45`). Flag any real public hit as **R1 blocker**.
3. **Prose Gate (`verify_apros_gate.py --dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `deliverable/README.md` and `deliverable/RESULTS.md` (and `PR_BODY.md` if present). Require `0` errors and `0` warnings.
4. **Independent Mathematical & Zero-Shared-Code Verification of the 32-Term Rigidity Theorem!**
   - Write a tiny **0-shared-code** Python verification script in `/tmp/audit_fmm_rigidity.py` (delete when done!) that loads `deliverable/schemes/q444.json` and `deliverable/results/rigidity.jsonl` directly using exact `fractions.Fraction`:
     - Verify `q444.json` satisfies ALL `4^6 = 4,096` exact Brent equations for `⟨4,4,4⟩` over `Fraction`!
     - Verify the partition `|A| = 32` integral terms and `|B| = 16` non-integral terms (`|scalar| = 1/4`)!
     - Verify ALL `256` pairs in `rigidity.jsonl` genuinely have a **non-integer six-matrix trace** (and verify algebraically that the six-matrix word truly uses every factor of `i` and `j` once in cyclic gauge-invariant order: `tr(U_i V_j W_i U_j V_i W_j)` or exact word specified in `rigidity.jsonl`, so it is invariant under `GL_4(Q)^3 × (Q^*)^48`!!)!
     - Verify every vertex in `A` has degree `8` and every vertex in `B` has degree `16` in the conflict graph (`32*8 = 16*16 = 256`), confirming `16k <= 8|N(S)| => |N(S)| >= 2k => <= 32 - k` integral terms!
     - Verify the determinant `±1` unimodularity claim at equality (`k = 0`) on the 16 spanning words in each mode!
     - Spot-check the other claimed obstructions (`2×4×5`, `3×3×6`, `3×4×7`, `2×6×8`, `2×7×7`, and 58 oblique formulas single-trace obstruction) directly against `deliverable/results/`!
5. **Code Security & Python R4 Parity:**
   - Check `deliverable/src/` for bare `assert`s in production/library code or hardcoded host paths.
   - Run ALL unit tests in `deliverable/tests/` under ALL THREE Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) without leaving `__pycache__` behind.
6. **Honest Scope & Prior-Art Honesty:**
   - Confirm the docs clearly state that: (a) no new world record was found, (b) the 32-term rigidity theorem rules out any gauge/rescaling conversion of the published `q444` orbit (leaving open existence of a different ternary rank-48 decomposition), (c) `Example.lean` is an uncompiled example (NOT claimed as a verified Lean proof), and (d) priority has not been established (`N0` default!).
7. **Final Verdict:**
   - Output `VERDICT: PASS` (ONLY if `R1=0` and `R2=0`) or `VERDICT: FAIL` with exact `file:line` remediation steps.
