# Surgical Closer Brief: Finalize Lean Check, R4 Parity & Open PR for Binary Matroidal KST `Vec_2[K_{3,5}]` on `Foundation-0/math0`

## Context & Current State (Already 90% Done!)
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2`

The previous worker ALREADY wrote and compiled:
- `lean/BinaryMatroidalKst.lean` (546 lines, pure `import Init`, already compiled to `lean/.lake/build/lib/lean/BinaryMatroidalKst.olean`!)
- `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` (`leanprover/lean4:v4.37.1`)
- `verify_matroidal_kst_f2.py` (30,399 B, stdlib-only, zero floats, zero bare asserts) + `supplementary_checks.py`
- Existing staging clone at `$HOME/.cache/pr_stage/math0_binary_matroidal_kst` (check its state or replace cleanly).

The prior run ONLY timed out because it lacked the Lean 4.37.1 CLI warning below. Finish cleanly in <= 15 minutes!

## CRITICAL HOST & LEAN SAFETY RULES (MUST OBEY)
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** Lean 4.37.1 has a CLI bug where `--help`/`--version` hangs forever and leaks 10–16 GiB RAM. Always call `timeout 300 $HOME/.local/bin/leanchecker --fresh BinaryMatroidalKst` directly!
2. **NO GPU + Lean overlap & Host Guard (`K-06`):** Before running `lake build` or `leanchecker --fresh`, verify `MemAvailable >= 12 GiB` and GPU memory `< 200 MiB`, and serialize Lean checks with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
3. **Staging hygiene:** Stage ONLY in `$HOME/.cache/pr_stage/math0_binary_matroidal_kst` (and fresh verify clone in `$HOME/.cache/pr_stage/math0_binary_matroidal_kst_verify`), NEVER `/tmp`, and delete both after push!

## Exact Steps
1. **Verify Lean 4.37.1 (`lean/`):**
   - Check `lean/BinaryMatroidalKst.lean` has zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, and only `import Init`.
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`, run `lake build` (`RC=0`), check `#print axioms` on all top-level theorems (standard axioms `[propext, Quot.sound, Classical.choice]` only), and run `timeout 300 $HOME/.local/bin/leanchecker --fresh BinaryMatroidalKst` (`RC=0`). (If any single `decide` theorem causes `leanchecker --fresh` to exceed 180s, identify which one and tighten its representation without weakening the theorem, then rebuild and re-check `leanchecker --fresh RC=0`.)
2. **Verify 3× R4 Exact Checker:**
   - Check `verify_matroidal_kst_f2.py` has zero floats and zero bare `assert`s.
   - Run 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming `RC=0`, empty stderr, and byte-identical stdout SHA-256.
3. **Stage, `apros`-Gate, Fresh-Clone Verify & Open PR on `Foundation-0/math0`:**
   - Read `$HOME/.agents/skills/apros/SKILL.md` first.
   - Check `gh pr list -R Foundation-0/math0 --state open --limit 15` to ensure zero branch or study-path collisions.
   - Place the study in `studies/binary-matroidal-kst-k35/` (branch `feat/binary-matroidal-kst-k35`), including `README.md`, `verify_matroidal_kst_f2.py`, `supplementary_checks.py` (if clean), `lean/` (`lean-toolchain`, `lakefile.toml`, `BinaryMatroidalKst.lean`, excluding `.lake/`), and `SHA256SUMS`.
   - Confirm honest Law-4 scope in README & PR body: proves `A_m = {(x, y, x^3 + x y^2 + y^3) : x, y in F_{2^m}}` is `C_3[5]`-free and `Vec_2[K_{3,5}]`-free (`|A_m| = 2^{2n/3}`) for `gcd(m, 6) = 1` (tightening Peng-Tesoro-Timmons `t=7 -> 5`), AND explicitly states our falsifications/sharpness boundaries (`K_{3,4}` occurs at `m=5,7`; `m=4` fails with faithful max `t=9`; `m=3` has distinct-only max `8` yet faithful matroidal max `4`), and clarifies what is kernel-proved in Lean vs checked in Python (`m=2..5`, algebraic factorization `t^5+t^4+1 = (t^2+t+1)(t^3+t+1)`, Frobenius obstruction for all `gcd(m,6)=1`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` (`0/0`) on `README.md`, staged PR body, and re-fetched live PR body. Zero em dashes, zero `@`-mentions, zero `/home/` paths, zero internal IDs (`QWEN4-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `Track *`), zero model/vendor/CLI names. End PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Push branch, open PR on `Foundation-0/math0`, clone pushed commit fresh into `$HOME/.cache/pr_stage/math0_binary_matroidal_kst_verify`, verify `sha256sum -c SHA256SUMS`, 3× R4 (`RC=0`), and `lake build` + `timeout 300 $HOME/.local/bin/leanchecker --fresh BinaryMatroidalKst` (`RC=0`), verify live PR body via `gh pr view <num> --json body` + `verify_apros_gate.py` (`0/0`), then delete BOTH staging directories!
4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2/MATH0_KST_F2_PR_RECEIPT.md` (`<= 60 lines`) with PR URL, commit SHA, theorem count, `#print axioms`, `leanchecker --fresh` fresh-clone RC=0, 3× R4 SHA-256, `SHA256SUMS` status, `apros 0/0` receipts, and cleanup confirmation.
