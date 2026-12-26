# Finish Verification, Exact Verifier, & Clean PR Staging for `phi4_lean_pr`

## Context
All 4 Pure-`Init` Lean 4.36.0 files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_lean_pr/` ALREADY build cleanly (`lake build` = 10/10 jobs, 0 warnings/errors, 0 `sorry`/axioms):
- `Phi4SecondPeak.lean`
- `AllRankCrtLift.lean`
- `CyclotomicBraidAndHenriksson.lean`
- `CheckAxioms.lean`

## Tasks (Work cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_lean_pr/` and stage in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_phi4_second_peak/`)
1. **Audit Lean statements & run standalone kernel replay:**
   - Read all 4 `.lean` files and verify every public theorem is non-vacuous, faithful to the mathematical claims ($\Phi_4$ second peak $\mu(m(m^2+1), 2, 3) = m^2$, all-rank CRT lift dichotomy $k \ge R - 1$, $\Phi_6$ gcd=7 law, Henriksson discriminant degeneration + Sturm rational checks), and check `#print axioms` via `lake env lean CheckAxioms.lean` (save output to `logs/axioms.log`).
   - Run `lake clean && lake build` (capture to `logs/lean_build.log` with `-DwarningAsError=true` active).
   - Run `$HOME/.local/bin/leanchecker -v Phi4SecondPeak AllRankCrtLift CyclotomicBraidAndHenriksson` AND `$HOME/.local/bin/leanchecker --fresh Phi4SecondPeak AllRankCrtLift CyclotomicBraidAndHenriksson` (capture RC=0 output to `logs/leanchecker.log`). Note: set `LEAN_PATH` via `lake env` if needed!
   - Also fix `chmod 644` on the `.lean` / `lakefile.toml` / `lean-toolchain` files when copying to staging (avoid `0600` mode).
2. **Independent Exact-Arithmetic Verifier (`verify_phi4_braid.py`):**
   - Write a fresh, zero-shared-code exact integer/`Fraction` Python verifier (ZERO floats, ZERO `math`, ZERO bare `assert`s — raise explicit `RuntimeError` on failure) verifying:
     - Rank-2 $\Phi_4$ second peak $m = 2..30$ + exhaustive $m = 6$ ($n = 216..222$: cliff $217..221 < 36$, break $222 = 36$) + negative controls;
     - All-rank CRT lift dichotomy $k \ge R - 1$ vs $1 \le k \le R - 2$ across $R = 2..6$, $m = 2..6$ + exact $R=3, m=2$ table $n = 16..24$;
     - $\Phi_6$ cyclotomic braid $m = 1..2000$ ($\gcd = 7 \iff m \equiv 5 \pmod 7$);
     - Henriksson $P_t(X) = 1 - tX + tX^{24} - X^{25}$ exact discriminant identity + exact Sturm root counts on $[-2, 2]$ for $\ge 12$ rational $t \in [-1, 25/23]$ and $\ge 8$ outside samples (rejecting outside!).
   - Run 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify byte-identical stdout SHA-256 and AST hygiene (0 floats, 0 `math`, 0 bare asserts). Save to `logs/verify_r4.log`.
3. **Stage Clean Git Commit (DO NOT PUSH OR OPEN PR!):**
   - Clone `https://github.com/Foundation-0/math0.git` fresh into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_phi4_second_peak/` and create branch `feat/phi4-second-peak-crt-lift-and-cyclotomic-braid`.
   - Place files under `studies/phi4-second-peak-and-cyclotomic-braid/` (`README.md`, `VERIFICATION_RECEIPT.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `lean/*.lean`, `scripts/verify_phi4_braid.py`, `scripts/audit_r4.sh`, `logs/*.log`). Ensure ZERO `.lake`/`.olean` tracked!
   - Write a crisp mathematical `README.md` (honest Law-4 scope: note clearly what is proved in Lean vs checked computationally) AND write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_lean_pr/PR_BODY.md`.
   - Strict hygiene check: ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-`, `SOP-`, `EXP-`, `AUDIT-`), ZERO model/CLI/vendor names, ZERO `Co-Authored-By`. Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Write `<=28`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_lean_pr/RECEIPT.md` with exact theorem counts, axiom audit, `leanchecker` RC, R4 check count & SHA-256, and staged commit SHA.
