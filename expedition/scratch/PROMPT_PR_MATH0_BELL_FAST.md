# Ship Foundation-0/math0 PR for Bell Number Periods mod p^s & 2-Adic Period-3 Defect Law (`studies/bell-periods-2adic-defect/`)

Be maximally efficient (batch commands so you finish in <=12 turns!). Note: `leanchecker --fresh` checks `Init` (~25-60s), so give it `timeout 180s` and keep our own theorems fast (`by rfl` / small `Nat` modular recursion, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`).

Steps:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for `README.md` and PR body). Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/FINDINGS.md`.
2. Create worktree off `origin/main` from `[REDACTED_SECRET:unix_home_path]/Projects/math0`:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -b feat/bell-periods-2adic-defect [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell origin/main`
3. Populate `studies/bell-periods-2adic-defect/`:
   - `.gitignore` ignoring `.lake/` and `__pycache__/`
   - `verify_bell_periods.py`: copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/verify_bell_periods.py`, `chmod 644`, scrub any internal IDs or `/home/` paths in comments ONLY (do not touch any math check). Verify 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> identical SHA-256, 0 bare asserts, 0 `__pycache__`.
   - `lean/` pure-`Init` Lean 4.36.0 (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, `BellPeriods.lean`):
     * Implement Bell numbers mod `m` cleanly via Bell triangle step (`nextRow : List Nat -> Nat -> List Nat`) directly over `Nat` (pure `Init`, zero Mathlib).
     * Prove exact minimal periods over `Nat` (using `by rfl` / `by decide` on fast small modular Bell states — keep total `lean` compile <5s!):
       - `bell_period_mod_1`: period 1 mod 1
       - `bell_period_mod_2`: exact minimal period `a(2) = 3` (verified over Touchard state + non-period at 1)
       - `bell_period_mod_3`: exact minimal period `a(3) = 13` (verified over Touchard state + non-period at 1)
       - `bell_period_mod_4`: exact minimal period `a(4) = 12` (verified non-period at divisors 1, 2, 3, 4, 6 — directly certifying the exceptional 4x jump `a(2)=3 -> a(4)=12`!)
       - `bell_period_mod_8`: exact minimal period `a(8) = 24` (verified non-period at divisors 8, 12)
       - `bell_2adic_defect_s2` & `bell_2adic_defect_s3`: certify the period-3 2-adic defect law on full periods (`B(n + 3*2^s) ≡ B(n) (mod 2^s)` everywhere, and `mod 2^(s+1)` differs iff `n % 3 ∈ {0, 1}`, agrees iff `n % 3 = 2`, for `s = 2` and `s = 3`).
     * Run `lake build && timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh BellPeriods` and check `#print axioms` shows ONLY `[propext, Classical.choice, Quot.sound]` (or empty).
   - `README.md` in Raz's voice (`apros` style, zero internal IDs, zero `/home/` paths):
     * Present the exact 2-adic period tower $a(2^s) = 3 \cdot 2^s$ ($s \ge 2$, explaining the $4\times$ jump $a(2)=3 \to a(4)=12$) and the accompanying period-3 2-adic defect law $v_2(B_{n+3\cdot 2^s}-B_n)=s$ for $n \equiv 0,1\pmod 3$ and $\ge s+1$ for $n\equiv 2\pmod 3$.
     * Present the certified odd-prime Hensel lifting $a(p^s)=p^{s-1}(p^p-1)/(p-1)$ ($p\in\{3,5,7,11\}, s\in\{2,3,4\}$), exact Bareiss Hankel determinants $\det(B_{i+j})=\prod j!$ ($p=2..47$), and OEIS A054767 values $a(1)..a(27)$.
     * State exact certified scope honestly + reproducibility commands.
4. Leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/bell-periods-2adic-defect` -> 0 hits! Verify `git status` shows ONLY files under `studies/bell-periods-2adic-defect/` (0 `.lake/`, 0 `__pycache__`).
5. Commit, `git push -u origin feat/bell-periods-2adic-defect`, open PR on `Foundation-0/math0` (`gh pr create` with `apros` prose, zero internal IDs/host paths).
6. Remove worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell`.
7. Write compact <=20L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_BELL_RECEIPT.md` with PR URL, commit SHA, Lean theorems + `leanchecker --fresh` RC=0 + axioms, `verify_bell_periods.py` 3x R4 SHA-256, leak scan=0, worktree removed=YES.
