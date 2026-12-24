# Finish Foundation-0/math0 PR for Bell Number Periods (`studies/bell-periods-2adic-defect/`)

ALREADY DONE in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell/studies/bell-periods-2adic-defect/`:
- `.gitignore`, `verify_bell_periods.py`, `lean/lean-toolchain`, `lean/lakefile.toml` are ALREADY in place!
- DO NOT run `leanchecker --help` (it waits on stdin!) and DO NOT create `/tmp/leansmoke`!

Execute these exact 6 steps cleanly in <=10 turns:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` (mandatory for `README.md` and PR body) + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/FINDINGS.md`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell/studies/bell-periods-2adic-defect/lean/BellPeriods.lean` (~120L, pure `Init`, Lean 4.36.0, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`):
   - Define Bell triangle step mod `m` directly over `Nat`:
     * `def nextRow (m : Nat) (row : List Nat) : List Nat`
     * `def bellModList (m : Nat) (n : Nat) : List Nat` (returns `[B_0 mod m, ..., B_{n-1} mod m]`, computing in O(n^2) with small `n <= 48` so kernel reduction is <1s!)
   - Certify via `by rfl` / `by decide`:
     * `bell_period_mod_2`: `B(n+3) ≡ B(n) (mod 2)` for `n < 9` AND `B(0+1) % 2 ≠ B(0) % 2`? Wait: `B_0=1, B_1=1, B_2=2, B_3=5` so `B(1+1)%2 = 0 ≠ 1 = B(1)%2`! (minimal period `a(2) = 3`)
     * `bell_period_mod_3`: `B(n+13) ≡ B(n) (mod 3)` for `n < 13` AND non-period at `d=1` (`B_2 % 3 = 2 ≠ 1 = B_1 % 3`) (minimal period `a(3) = 13`)
     * `bell_period_mod_4`: `B(n+12) ≡ B(n) (mod 4)` for `n < 12` AND non-period at all proper divisors `d ∈ {1, 2, 3, 4, 6}` (certifying the exceptional 4x jump `a(2) = 3 -> a(4) = 12`!)
     * `bell_period_mod_8`: `B(n+24) ≡ B(n) (mod 8)` for `n < 24` AND non-period at maximal proper divisors `d ∈ {8, 12}` (certifying `a(8) = 24`)
     * `bell_2adic_defect_s2`: for every `n < 12`, `B(n+12) % 4 = B(n) % 4`, AND `(B(n+12) % 8 == B(n) % 8) = (n % 3 == 2)`!
     * `bell_2adic_defect_s3`: for every `n < 24`, `B(n+24) % 8 = B(n) % 8`, AND `(B(n+24) % 16 == B(n) % 16) = (n % 3 == 2)`!
   - Also prove Touchard's modular state shift invariant (`period_from_state_match`) or print `#print axioms` in a clean check showing ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound` or empty).
3. Run ONE batched build+verify command:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell/studies/bell-periods-2adic-defect/lean
   lake build
   timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh BellPeriods
   cd ..
   chmod 644 verify_bell_periods.py .gitignore lean/*
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bell_periods.py > /tmp/b1.out
   PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bell_periods.py > /tmp/b2.out
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bell_periods.py > /tmp/b3.out
   sha256sum /tmp/b1.out /tmp/b2.out /tmp/b3.out && rm -f /tmp/b1.out /tmp/b2.out /tmp/b3.out
   ```
4. Write `studies/bell-periods-2adic-defect/README.md` in Raz's voice (`apros` style, zero internal IDs, zero `/home/` paths) covering the 2-adic tower $a(2^s)=3\cdot 2^s$ ($s\ge 2$), the period-3 2-adic defect law $v_2(B_{n+3\cdot 2^s}-B_n)=s$ ($n\equiv 0,1\pmod 3$) vs $\ge s+1$ ($n\equiv 2\pmod 3$), odd-$p$ Hensel lifting $a(p^s)=p^{s-1}(p^p-1)/(p-1)$ ($p\in\{3,5,7,11\}, s\in\{2,3,4\}$), Bareiss Hankel determinants ($p=2..47$), OEIS A054767 $a(1)..a(27)$, exact scope, and reproducibility commands.
5. Leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/bell-periods-2adic-defect` -> 0 hits! Verify `git status` shows ONLY files under `studies/bell-periods-2adic-defect/` (0 `.lake/`, 0 `__pycache__`).
6. Commit, `git push -u origin feat/bell-periods-2adic-defect`, open PR on `Foundation-0/math0` (`gh pr create` with `apros` prose, zero internal IDs/host paths), remove temporary worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell`), and write compact <=20L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_BELL_RECEIPT.md`.
