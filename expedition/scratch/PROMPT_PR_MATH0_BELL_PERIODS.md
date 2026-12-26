# Open Clean apros PR on Foundation-0/math0 for Bell Number Periods mod p^s & 2-Adic Period-3 Defect Law

Be maximally efficient (batch shell commands so you finish in <=15 tool turns!).

Steps:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for `README.md` and PR body). Also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/FINDINGS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/BellPeriods.lean` (157L) for exact math details.
2. Create a clean git worktree off `origin/main` from `[REDACTED_SECRET:unix_home_path]/Projects/math0`:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main && git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -b feat/bell-periods-2adic-defect [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell origin/main`
3. Create directory `studies/bell-periods-2adic-defect/` inside the worktree with:
   - `.gitignore` ignoring `.lake/` and `__pycache__/`
   - `verify_bell_periods.py`: copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/verify_bell_periods.py`, `chmod 644`, check for any `/home/` paths, internal IDs (`LPI-`/`SOP-`/`W2-`/`CS-`/`EXP-`/`Track S`), or bare `assert`s (clean only comments/strings if any; keep all 61 exact integer certificates intact). Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and verify identical stdout SHA-256 and `0` `__pycache__`.
   - `lean/` pure-`Init` Lean 4.36.0 project (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, `BellPeriods.lean`) with ZERO Mathlib dependency, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`:
     * Formalize Touchard's congruence & modular Bell-state shift operator directly over `Nat` / `List Nat` (clean, fast kernel computation — keep `leanchecker --fresh` under 5 seconds!).
     * Prove the exact minimal periods `a(1) = 1`, `a(2) = 3`, `a(3) = 13`, `a(4) = 12`, `a(5) = 781` (OEIS A054767 — note for `m = 5`, verify `period_divides 5 781` and minimality via divisors `{1, 11, 71}` cleanly via the modular Touchard state transition so it builds and `leanchecker --fresh` verifies in <5 seconds!).
     * Prove the 2-adic tower exact witnesses: `a(8) = 24`, `a(16) = 48`, and the exact period-3 2-adic defect law `v_2(B_{n + 3*2^s} - B_n) = s` for `n % 3 ∈ {0, 1}` and `>= s+1` for `n % 3 = 2` for `s ∈ {2, 3, 4}` (over a full period).
     * Run `lake build && lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh BellPeriods` and check `#print axioms` shows ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - `README.md` in Raz's voice (`apros` style — direct, causally dense, zero stock hype, zero internal IDs, zero `/home/` paths):
     * Present the exact 2-adic period tower $a(2^s) = 3 \cdot 2^s$ for $s \ge 2$ (explaining the exceptional $4\times$ jump $a(2) = 3 \to a(4) = 12$) and the accompanying period-3 2-adic defect law $v_2(B_{n+3\cdot 2^s} - B_n) = s$ for $n \equiv 0,1 \pmod 3$ and $\ge s+1$ for $n \equiv 2 \pmod 3$.
     * Present the verified odd-prime Hensel lifting $a(p^s) = p^{s-1}(p^p - 1)/(p - 1)$ for $p \in \{3, 5, 7, 11\}$ and $s \in \{2, 3, 4\}$, exact Bareiss Hankel determinants $\det(B_{i+j})_{0\le i,j<k} = \prod_{j=0}^{k-1} j!$ ($p=2..47$), and OEIS A054767 values $a(1)..a(27)$.
     * State exact scope honestly (finite certified $s, p$ ranges in Python and Lean vs general conjectures).
     * Include reproducibility commands (`lake build`, `leanchecker --fresh`, `python3 -I -B verify_bell_periods.py`).
4. Hygiene check:
   `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/bell-periods-2adic-defect` -> 0 hits!
   Confirm `git status` shows ONLY files under `studies/bell-periods-2adic-defect/` (0 `.lake/`, 0 `__pycache__`).
5. Commit, `git push -u origin feat/bell-periods-2adic-defect`, open PR on `Foundation-0/math0` (`gh pr create` in `apros` prose, zero internal IDs/host paths).
6. Remove the temporary worktree cleanly:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_bell`
7. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_BELL_RECEIPT.md` with PR URL, commit SHA, Lean theorems + `leanchecker --fresh` RC=0 + axioms, `verify_bell_periods.py` 3x R4 SHA-256 + cert count, leak scan=0, worktree removed=YES.
