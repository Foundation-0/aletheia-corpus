# Upgrade `KrawtchoukZero` (`Init`-Only Lean 4.37.1) with Exact Duality, Pell/Vieta Families & `m=7` Thue Reduction + Fix T1 Search Bug

Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/SOP27_WHY_PEEL_KRAWTCHOUK_CURVES.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/OPUS56_KRAWTCHOUK_ZERO_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable/` (all existing Lean modules & scripts)
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## HARD REQUIREMENTS (ZERO SHORTCUTS)
1. **Pure `Init`-only Lean 4.37.1** (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`). Allowed axioms ONLY a subset of `[propext, Quot.sound, Classical.choice]` (prefer `[propext]` or `[propext, Quot.sound]`!).
2. **Lean Formalization Upgrades inside `deliverable/KrawtchoukZero/`:**
   - **Duality & Symmetries:** prove exact cleared-factorial / integer-identity versions of `choose_mul_coeff_dual` ($\binom{A+B}{A}\operatorname{coeff}(A,B,k) = \binom{A+B}{k} R_{A,m}(k)$), `coeff_swap`, `coeff_reflect`, and `coeff_eq_scaled_offset` (connecting `coeff` directly to the parity-branch falling-factorial polynomial $F_{m,p}(A,B)$).
   - **Exact Small-$m$ Exclusions:** prove `coeff_midpoint_eq_zero_iff` ($m=0$), AND exact universal nonvanishing for **$m = 1$** and **$m = 2$** (outside the diagonal $A=B$ where $k=A-1 < A$)!
   - **Exact Infinite Pell / Vieta Recurrence Families ($m = 3, 4, 5, 6, 8$):** prove by integer algebraic identities + induction that EVERY term in the infinite families (`m=3`: `(2n, 6n+1, 4n-1)`; `m=4`: $C_4=(S+1)^2-2d^2-1$ Pell recurrence from `(14, 84)`; `m=5`: alternating $(O,E)$ Vieta recurrence on $C_5$ from `(23,44)` and `(61,116)`; `m=6`: $C_6$ recurrence from `(34,480)` and `(62,870)` plus exact non-existence on $C'_6$ for $k \ge A$; `m=8`: $C_8=(S+1)^2-2d^2-17$ recurrence from `(19,113)` and `(31,183)`) satisfies `coeff(A, B, k) = 0`, `A <= k`, and `A + B - 2*k = m` for ALL $n \in \mathbb{N}$! (Thus proving sharpness of $m \le 8$ with infinitely many zeros in Lean!)
   - **Exact `m = 7` Thue Reduction:** formalize in Lean the exact algebraic reduction showing that any ordered integer zero with $m = 7$ yields coprime integers $(X, Y)$ satisfying $g^2 H(Y, X) = -32 t$ with $H(Y,X) = Y^3 - 21 Y^2 X + 35 Y X^2 - 7 X^3$ and $H(Y,X) \mid 23296$ (state explicitly that the finite Thue enumeration over divisors of `23296` is verified externally via PARI/GP 2.19.1, ZERO fake completeness claim in Lean!).
3. **Repair T1 Prototype Bug in Search Script (`deliverable/search/`):**
   - Fix the single-root Descartes endpoint shortcut bug identified in T1 (`x(x-13)` on `[0,14]` regression test MUST return BOTH `0` and `13`!).
   - Run exact repaired oracle under all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, 0 bare `assert`s) and confirm 0 counterexamples within documented exact bounds.
4. **Full Build, Kernel Verification & Clean Packaging:**
   - Wrap `lake build --wfail` and `$HOME/.local/bin/leanchecker --fresh KrawtchoukZero` inside `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`.
   - Run `AxiomAudit.lean` (`lake env lean` verifying exact theorem count & axioms subset of `[propext, Quot.sound]`, ZERO `sorryAx`/`Classical.choice` if avoidable).
   - Update `deliverable/README.md` with exact theorem-for-theorem alignment to Lean (no omitted hypotheses! Honest scope: finite scans + PARI/GP Thue completeness clearly tagged vs Lean-proved infinite families & reductions!). Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` exits `0` (`0` failures, `0` warnings, `0` em dashes, `0` host paths/usernames/internal IDs).
   - Delete `.lake/` and any `__pycache__/` BEFORE generating sorted self-excluding `deliverable/SHA256SUMS`; verify `cd deliverable && sha256sum -c --strict SHA256SUMS` exits `0`.

Write a concise report (`<= 35 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/KRAWTCHOUK_UPGRADE_RECEIPT.md` summarizing theorem counts, axioms, `leanchecker --fresh` RC, T1 fix verification, `apros 0/0`, and `SHA256SUMS` count/hash.
