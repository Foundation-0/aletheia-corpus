You are an independent blinded mathematical and software auditor. Do NOT speculate about author identity.

EXECUTION RULE (CRITICAL — READ FIRST):
- NEVER call `self.wait` or sleep/poll background processes!
- Run EVERY verification command synchronously inside consolidated bash commands (`&&` / `;`), completing cleanly in ~3–4 minutes!
- NEVER write `.lake/` or `__pycache__/` inside the source deliverable directory! Copy the deliverable to `/tmp/audit_v34_final_sbx` (`cp -a`) for all builds and test runs, and delete `/tmp/audit_v34_final_sbx` before finishing.

TARGET DELIVERABLE TO AUDIT (READ-ONLY SOURCE):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/`

PRIMARY OUTPUT TO WRITE:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/AUDIT_FLASH_OPUS56_V34_VERDICT.md`

PERFORM ALL 7 BLINDED AUDIT GATES RIGOROUSLY:
1. **Gate 1 (Manifest, Hygiene & `apros`):**
   - In source deliverable, run `sha256sum -c SHA256SUMS` (must be `21/21 OK`).
   - Verify ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log` in `SHA256SUMS`, ZERO `/home/` host paths, ZERO internal IDs (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO model/vendor names, ZERO secrets.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md FINDINGS.md --dupes --strict` and verify `0/0`.

2. **Gate 2 (Lean 4.37.1 Clean Rebuild & `leanchecker --fresh` in `/tmp/audit_v34_final_sbx/lean`):**
   - Verify `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.toml` is `Init`-only (0 external deps).
   - Scan all `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern` (must be 0).
   - Run `lake build --wfail` (0 warnings, exit 0) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryDualSieve` (exit 0).
   - Confirm exact theorem count (`93`) and `0` forbidden axioms matching `data/lean_axioms_receipt.txt`.

3. **Gate 3 (Independent 3-Mode Python Execution & CodeQL Hygiene in `/tmp/audit_v34_final_sbx`):**
   - Run `src/verify.py` in all 3 modes in parallel (`& wait`, ~25s total!):
     * `PYTHONDONTWRITEBYTECODE=1 python3 -I -B src/verify.py > /tmp/audit_v34_m1.txt &`
     * `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B src/verify.py > /tmp/audit_v34_m2.txt &`
     * `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error src/verify.py > /tmp/audit_v34_m3.txt &`
     * `wait`
   - Verify exit code 0 in all 3 modes, `RESULT PASS`, byte-identical SHA-256 across all 3 modes AND exact byte-match with `data/verify_receipt.txt`!
   - Inspect `src/exotic.py` CLI/jobs and verify the two exotic witness cases from `FINDINGS.md` (`L = 0000000001101011` on `2x2x2x2` `p=2`: `|S| = 9`, `dim K = 2`, `dim R = 0`, `0` hits; and `2x2x3x3` `p=2`: `|S| = 81`, `dim K = 59`, `dim R = 55`, `0` hits) WITHOUT wasting >60s running unrelated slow jobs sequentially.
   - Check AST across `src/verify.py`, `src/dual_sieve.py`, `src/exotic.py`: 0 bare `assert`s, 0 shadowed nested loop vars, stdlib-only imports.

4. **Gate 4 (Zero-Shared-Code Independent Mathematical Spot-Checks):**
   - Write a concise throwaway script `/tmp/audit_v34_zsc.py` (delete afterward) that independently verifies from first principles (matching the indexing convention in `src/exotic.py` lines 1–40):
     * Witness 1 (`L = 0000000001101011` on `2x2x2x2` over `F_2`): `|S(L)| = 9`, `dim K(L) = 2`, `dim R(L) = 0` (genuine exotic kernel strictly outside fibre span!), AND Witt carry pairing `Q_L` vanishes identically on a full basis of `K(L)` (`0` hits)!
     * Spot-check Lean theorem statements in `lean/` for NON-VACUITY: `carry_pairing_linear`, `phi_congr`, order-2 universal collapse for all `Delta`, order-3 `Delta <= 3` universal collapse, and honest framing of open cases (`order 3 Delta >= 4`, `order >= 4`).

5. **Gate 5 (Fast Single Negative Control / Tamper Resistance):**
   - Run ONE fast targeted negative control (e.g., edit one number in `EXPECTED_A` inside `/tmp/audit_v34_final_sbx/src/verify.py` or test `carry_in_tangent` with a non-cancelling tuple via import from sandbox) to verify clean `VerifyError` / non-zero exit in < 5s. Do NOT make 3 redundant full copies of the sandbox!

6. **Gate 6 (Check Existing `SOP27_WHY_PEEL_OPUS56_V34.md`):**
   - Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/SOP27_WHY_PEEL_OPUS56_V34.md` exists, is substantive, and satisfies `SOP-27` bedrock + T1–T4 checks.

7. **Gate 7 (Teardown & Final Verdict):**
   - Delete `/tmp/audit_v34_final_sbx`, `/tmp/audit_v34_m*.txt`, and `/tmp/audit_v34_zsc.py`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/AUDIT_FLASH_OPUS56_V34_VERDICT.md` with clear top-line `VERDICT: PASS` or `VERDICT: FAIL`, defect counts (`R1_critical`, `R2_major`, `R3_minor`), exact command receipts, SHA-256 digests, and ZSC verification results.
