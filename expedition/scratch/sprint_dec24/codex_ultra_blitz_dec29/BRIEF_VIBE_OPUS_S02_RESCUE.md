# Rescue Audit, Exact Laver A_3 Tensor Rank Check, Pure-Init Lean & PR Ship: Opus Strike 2

## Working Directory & Source Artifacts
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor`
- Existing artifacts on disk:
  - `opus56_strike02.log` (check the final sections to locate where the compiled generic pure-`Init` Lean tensor-rank framework was written, e.g., rotation/swap of legs, linear precomposition, pivot elimination, flattening bound, iterated substitution!)
  - `explore/` (`laver.py`, `intdecomp.py`, `complements.py`, `slices.py`, `slices_bits.py`, `sphi.py`, `r12_s1.txt..r12_s4.txt`, `r13_s9.txt`)

## Mission (Exact Zero-Float Rational/Integer Check + Pure-Init Lean + Honest PR Ship)
1. **Locate & Inspect All Existing Work:**
   - Inspect `explore/` and the final assistant messages / file paths in `opus56_strike02.log` to find EVERY `.lean` file or directory created during the prior run (recover into `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor/lean/` if placed elsewhere).
   - Inspect `explore/intdecomp.py`, `explore/r13_s9.txt`, `explore/r12_s1.txt..s4.txt`, `explore/laver.py`, and `explore/sphi.py`.
2. **Exact Zero-Float Verification of Laver $A_3$ Tensor Rank (Upper & Lower Bounds):**
   - Test rigorously in zero-float exact arithmetic (`int` / `fractions.Fraction`) whether `r13_s9.txt` (`9.8e-15` numerical residual) or `intdecomp.py` yields an **EXACT integer or rational rank-13 (or rank-12) decomposition** of the Laver table $A_3$ multiplication tensor ($8\times 8\times 8$ over $\mathbb{Q}$ or $\mathbb{F}_2$ — check exact definition in `laver.py`!).
   - Verify the exact substitution / flattening / Alder-Strassen lower bound proved in the scripts (`sphi.py`, `slices.py`, `complements.py`) with zero floats under 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
   - Check prior art honestly (Law 4): distinguish exact certified lower bound, exact certified upper bound (explicit rational/integer witness checked entry-by-entry!), and any remaining gap (`[LB, UB]`). Never present a numerical `9.8e-15` approximation as an exact proof unless rounded and verified identically `== 0` in `Fraction`!
3. **Pure-Init Lean 4.37.1 Certification (`--pool lean`):**
   - Complete the generic pure-`Init` Lean 4.37.1 tensor-rank framework (leg rotation/swap, linear precomposition, pivot elimination, flattening bound, iterated substitution) PLUS the Laver $A_3$ exact theorem layer (certified lower bound and, if an exact integer/rational witness verifies `== 0`, certified upper bound!).
   - Strict Lean 4.37.1 rules: imports ONLY `Init`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Build & certify `leanchecker --fresh RC=0` under `flock` on `$HOME/.cache/aletheia-pools/lean.lock`.
4. **Stage, `apros`-Gate & Open PR on `Foundation-0/math0`:**
   - Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0_opus_s02` (NEVER `/tmp`), create branch `feat/laver-tensor-rank-bounds`, commit clean code, exact witness/verifier, Lean project, and `README.md`.
   - Gate `README.md` and PR body via `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (`0/0`), zero em dashes, zero `@`-mentions, zero internal IDs/host paths/model names, end PR body with automated-workflow note.
   - Re-verify 3x R4 + `leanchecker --fresh` in a fresh verify clone, open PR via `gh pr create`, remove `$HOME/.cache/pr_stage/math0_opus_s02`, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor/MATH0_OPUS_S02_PR_RECEIPT.md`.
