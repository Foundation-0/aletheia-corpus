You are an independent blinded mathematical and software auditor. Do NOT speculate about author identity.

EXECUTION RULE (CRITICAL — READ FIRST):
- NEVER call `self.wait` or sleep/poll background processes!
- Run EVERY verification command synchronously inside consolidated bash commands (`&&` / `;`), so the entire audit completes cleanly in ~3–5 minutes.
- Never write `__pycache__` or `.lake/` into the audited deliverable directory! Copy the deliverable to a clean temporary sandbox under `/tmp/audit_v39_sandbox` (using `cp -a`) for `lake build`, `leanchecker`, and Python execution, and delete `/tmp/audit_v39_sandbox` before exiting.

TARGET DELIVERABLE TO AUDIT (READ-ONLY SOURCE):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/deliverable/`

PRIMARY OUTPUTS TO WRITE:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/AUDIT_FLASH_OPUS56_V39_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/SOP27_WHY_PEEL_OPUS56_V39.md`

PERFORM ALL 7 BLINDED AUDIT GATES RIGOROUSLY:
1. **Gate 1 (Manifest & Cleanliness):**
   - Inside the source deliverable, verify `sha256sum -c SHA256SUMS` (exact count and 100% OK), verify ZERO `.lake/` directory, ZERO `__pycache__`, ZERO `.log` files in `SHA256SUMS`, ZERO `/home/` host paths, ZERO internal IDs (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO model/vendor names, ZERO secrets.
   - Check `README.md` and `FINDINGS.md` with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
     Record exact error/warning counts (must be `0/0`).

2. **Gate 2 (Lean 4.37.1 Clean Rebuild & Independent Kernel Check in `/tmp/audit_v39_sandbox`):**
   - Copy deliverable to `/tmp/audit_v39_sandbox`.
   - Verify `lean-toolchain` is `leanprover/lean4:v4.37.1`, `lakefile.toml` has ZERO external dependencies (`Init`-only).
   - Scan all `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern`. Must be 0 (outside comments/docstrings/negative tests if any; verify exact grep).
   - Run `lake build --wfail` (must exit 0 with 0 warnings) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v CombinatorialGames` (must exit 0).
   - Run `lake env lean AxiomAudit.lean` and verify exact theorem count (`422` claimed), axiom-free count, and `0` forbidden axioms.

3. **Gate 3 (Independent 3-Mode Python Verifier Parity & CodeQL Static Hygiene):**
   - In `/tmp/audit_v39_sandbox`, run `verify_independent.py` under all 3 modes in parallel or fast succession:
     * `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_independent.py`
     * `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_independent.py`
     * `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_independent.py`
     Verify byte-identical stdout SHA-256 across all 3 modes, exit code 0, and exact Lean kernel == Python parity count (`824/824` claimed) including exact fault codes.
   - Run `lake env lean PrintVerdicts.lean` and verify Lean kernel output matches `lean_verdicts.txt` and Python verdicts.
   - Check `verify_independent.py` for: ZERO bare `assert` statements, ZERO shadowed nested loop variables (CodeQL), ZERO third-party imports.

4. **Gate 4 (Zero-Shared-Code Independent Mathematical Spot-Checks):**
   Write a short throwaway script in `/tmp/audit_v39_zsc.py` (delete afterward) to independently verify from first principles (WITHOUT importing `verify_independent.py`):
   - Conway Nim-multiplication `a ⊗ b = mex { (a' ⊗ b) ⊕ (a ⊗ b') ⊕ (a' ⊗ b') }` on `[0..15]` and specifically verify:
     * `{0..3}` and `{0..15}` are closed fields (`n = 2^(2^k)` for `k=1,2`),
     * non-Fermat obstruction `{0..7}` is NOT closed under `⊗` because `2 ⊗ 4 = 8 >= 8` (and `4 ⊗ 4 = 6`, `2 ⊗ 2 = 3`),
     * `F ⊗ F = F ⊕ F/2` for Fermat 2-powers `F = 2, 4, 16`.
   - Wythoff cold positions `(a_n, b_n)` for `n = 0..40` via `mex` and verify exact integer Beatty inequalities `a_n^2 - a_n*n - n^2 <= 0` (strict for `n > 0`) and `(a_n+1)^2 - (a_n+1)*n - n^2 > 0`, plus `b_n = a_n + n` and disjoint partition of `N`.
   - Subtraction games `{1..k}` (period `k+1`), `{1,3,4}` (period 7), `{2,5}` (period 7), `{1,3,6}` (period 5), `{2,4,7}` (preperiod 8, verify exact period!).
   - Inspect Lean statements of key headline theorems in `CombinatorialGames/` to confirm NON-VACUITY:
     * Sprague–Grundy theorem,
     * Nim-product field laws for ALL `Nat` (not bounded!) + exact closure classification `m = 0 ∨ m = 2^k` and field classification `n = 2^(2^k)`,
     * Beatty/Wythoff theorem with explicit reply move,
     * Conway partizan order/group laws, dyadic embedding, simplicity, number avoidance, and `every all-small game < 1/2^n` for ALL `n`,
     * `check_sound` theorem connecting checker `.ok` to mathematical validity,
     * Verify the two reported corrections (`±x` fuzzy with endpoints `-x, x`; Beatty `n=0` `≤` vs strict `n>0`) are actually proved accurately in Lean.

5. **Gate 5 (Negative Controls & Tamper Resistance):**
   - Confirm Lean negative controls / refused false claims and Python tampered-package rejections actually fail as reported.

6. **Gate 6 (`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/SOP27_WHY_PEEL_OPUS56_V39.md`:
   - Stage A->B bare-operator extraction (strip CGT labels -> ordinal/well-founded `mex` recursion, characteristic-2 Artin–Schreier quadratic tower `x^2 + x + α`, Sturmian complementary spectra `1/φ + 1/φ^2 = 1`, Dedekind-cut dyadic completion & infinitesimal Archimedean quotient).
   - Future-Back Inversion (from a solved exact-operator world, what standard CGT/decision-tree assumptions look parochial?).
   - 5-Layer Recursive "Why?" peel down to certified algebraic/logical bedrock (with explicit T1–T4 false-bedrock sieve check) — WHY does Nim-product force Fermat `2^(2^k)` tower closure (`GF(2^2) ⊂ GF(2^4) ⊂ GF(2^16) ⊂ ...`), WHY does `±x` fail total order (`-x < ±x < x` false) while switches remain order-bounded by all strictly larger numbers, WHY do all-small games sit strictly below every dyadic `1/2^n`, and what concrete cross-pillar operator transfers (e.g., characteristic-2 carryless tower / Archimedean infinitesimal tie-breakers / exact integer Sturmian Beatty schedules) pass the bare-form transfer test (and which fail!).

7. **Gate 7 (Final Verdict & Clean Teardown):**
   - Remove `/tmp/audit_v39_sandbox` and `/tmp/audit_v39_zsc.py` completely.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v39_combinatorial_games/AUDIT_FLASH_OPUS56_V39_VERDICT.md` with clear top-line `VERDICT: PASS` or `VERDICT: FAIL`, defect counts (`R1_critical`, `R2_major`, `R3_minor`), exact command receipts, SHA-256 digests, and ZSC verification results.
