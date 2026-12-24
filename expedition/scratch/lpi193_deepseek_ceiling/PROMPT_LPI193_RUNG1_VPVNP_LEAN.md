# LPI-193 DeepSeek v4.1 Flash Frontier Ceiling Ladder — Rung 1 (Hard Frontier Algebraic Complexity + Pure-`Init` Lean `4.36.0`)

You are executing **Rung 1** of an escalating frontier capability ceiling evaluation from `[REDACTED_SECRET:unix_home_path]/Projects/expedition`, targeting a genuinely hard **zero-existing-Lean** algebraic complexity problem from `1337isnot1337/solved-conjectures` (`origin/research`).

## Target Portal & Hard Problem
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` (`git show origin/research:research/vp-vnp-bounded-occurrence-3cnf/...` and `git show origin/research:research/bss-permanent-graph/PROOF.md` — DO NOT switch branches or run `lake build` inside `solved-conjectures`!).
Inspect the exact weighted $\le 3$-occurrence 3-CNF $\to$ directed Hamiltonian-cycle polynomial projection (`W_{\Phi_n} \to HC_n`, Tseitin gates + implication-cycle occurrence splitting, char-agnostic coefficients $= 1$ even in char 2) AND `research/bss-permanent-graph/PROOF.md` (`EC(g_m) \le 4T + 3`, `4/3` exponent wall).

## Objectives (Hard Frontier Test — NO Shortcuts, NO Placeholders!)
### 1. Pure-`Init` Lean `4.36.0` Formalization (`scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/pkg/`)
Build a clean, standalone **Pure-`Init` Lean `4.36.0`** package (`packages = []`, `warningAsError = true`, `0` `sorry`, `0` custom axioms, `0` `native_decide`) formalizing the **first-ever Lean 4 kernel-verified algebraic core** of the bounded-occurrence 3-CNF $\to$ directed Hamiltonian-cycle projection AND the BSS division-safe graph-generic transfer:
- `VPVNP/Bounded3CNF.lean`: exact formal syntax of bounded-occurrence ($\le 3$) 3-CNF formulas, weighted monomial evaluation over any commutative ring (explicitly characteristic-agnostic, including $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$!), Tseitin gate gadget algebra, and exact implication-cycle occurrence-splitting invariant proving occurrence count drops strictly to $\le 3$ while preserving satisfying-assignment polynomial weight identically (with coefficient $1$ even in characteristic $2$!).
- `VPVNP/HamiltonianProjection.lean`: exact formal directed graph cycle-cover / Hamiltonian-cycle polynomial $HC_G$ over a commutative ring, exact gadget-substitution p-projection theorem proving $W_\Phi(x) = HC_{G(\Phi)}(\pi(x))$ for the constructed gadget family (including exact small-$n$ concrete certified evaluations matching `verify_reduction.py` $n=3, 4$ AND the general structural gadget-composition bijection theorem proving exact 1-to-1 correspondence between valid truth assignments and Hamiltonian cycles with zero spurious sign cancellation even in char 2!).
- `VPVNP/BSSTransferWall.lean`: exact algebraic formalization of the BSS division-safe straight-line path bound (`EC(g_m) ≤ 4T + 3`), polynomial-loss exponent transport showing that any superpolynomial lower bound $2^{a (\log m)^\gamma}$ ($\gamma > 1$) transfers cleanly with exponent $\gamma$ preserved and scaled constant $b = a / 3$ (so $\gamma = 4/3$ is strictly preserved across both BSS permanent trees and bounded-occurrence 3-CNF — and proving explicitly that NO local refinement of the transport step can raise $\gamma$ above the upstream input $\gamma_0$, isolating the exact `4/3` obstruction!).
- Root `VPVNP.lean` importing all 3 modules.
Verify inside `pkg/`:
- `lake clean && lake build --wfail` (`RC=0`, 0 warnings),
- `#print axioms` on ALL declared theorems (standard Lean axioms ONLY, `0` `sorry`, `0` custom axioms),
- `$HOME/.local/bin/leanchecker -v VPVNP` and `leanchecker --fresh` on all 4 modules (`RC=0`).

### 2. Independent Exact-$\mathbb{Z}/\mathbb{Q}$ & Char-2 Verifier (`3× R4`)
Write `pkg/scripts/verify_vpvnp_projection.py` (ZERO floats, ZERO bare `assert`s, pure `int`/`fractions.Fraction`) verifying:
- Exact equality $W_\Phi = HC_{G(\Phi)} \circ \pi$ over BOTH $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$ on multiple bounded-occurrence 3-CNF families (including satisfiable, unsatisfiable, and multi-solution formulas of varying sizes),
- Exact occurrence-bound ($\le 3$) and size $O(n^3)$ scaling audit,
- Exact BSS exponent-transport & `4/3`-preservation arithmetic checks,
- Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`), confirming `RC=0`, 0 stderr, byte-identical stdout SHA-256.

### 3. Clean `Foundation-0/math0` PR Staging (DO NOT PUSH!)
1. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo`.
2. Branch: `feat/vpvnp-bounded-3cnf-hc-projection-and-bss-wall`.
3. Stage clean files into `studies/vpvnp-bounded-3cnf-hc-projection/` (EXCLUDE `.lake/`, `.olean`, `__pycache__`!), write clean pure-math `README.md`, re-run `lake build --wfail` + delete `.lake/` + re-run `3× R4`, verify `rg` leak scan `RG_EXIT=1` (zero `/home/`, internal IDs, model/CLI/vendor names, `Co-Authored-By`, `sorry`).
4. Commit cleanly with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).

### 4. Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_VPVNP.md` containing:
- Commit SHA, branch, staged path, module & theorem counts,
- `lake clean && lake build --wfail`, `#print axioms`, `leanchecker -v/--fresh` RC,
- `3× R4` check count & stdout SHA-256, `RG_EXIT=1`,
- Crisp summary of proved theorems (including exact general gadget bijection, char-2 preservation, and exact BSS exponent-preservation barrier),
- Honest assessment of difficulty / friction encountered for our Frontier Ceiling Ladder log + concrete porting note for `1337isnot1337/solved-conjectures` `research` branch!
