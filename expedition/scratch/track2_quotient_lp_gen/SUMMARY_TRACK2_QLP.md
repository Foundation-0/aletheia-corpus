# Track 2 Wrap-Up — Quotient-LP Bounded-Excursion Deficit Composition

**PR:** https://github.com/Foundation-0/quotient-lp-bounds/pull/19 (OPEN, `feat/l-excursion-deficit-composition` @ `2b4f82c` -> `main`; zero `.lake` files tracked). Tracker update posted on issue #13. Worktree `/tmp/wt_qlp_excursion` removed + pruned.

## Lean receipts (commit `2b4f82c`, Lean 4.36.0, core only)
- Theorems: `excursion_deficit_composition`, `excursion_dichotomy`, `infeasible_iff_short_refutingCycle`, `excursion_bound_attained`, `uniformBound_iff_potential`, `refutingCycle_length_tight`, `long_excursion_closes_cycle`, `zeroSelfLoop_deficit_composition` (case `L = 0`, statement unchanged).
- `lake build` exit 0; `leanchecker --fresh ExcursionDeficit` exit 0; `VerifyAxioms.lean`: 29 theorems, axioms only `propext`, `Classical.choice`, `Quot.sound`, zero `sorry`.
- Python: 48 tests pass under `-I -B` / `-I -O -B` / `-I -B -W error`, identical output; receipt `sha256 7da011a006dcc04f7d121c9a7dfc3ce55890908b6905b9349ad2a3e8701fdc52`.

## Exact-Q R4 / KG-MLC-1 numbers
- 32 states, `|V_Q| = 6` classes; 2-step dip of `-δ = -1/4` per step; start guess `4`, true cost `7/2`.
- Bounds by `L`: `0, -1/4, -1/2, -3/4, -1` for `L = 0..4`; at `L = 2` bound `-1/2` attained (`4 - 1/2 = 7/2`); same 25 inequalities serve 302 and 3,002 states; paths of 1..2,000 steps checked, minimum stays `-1/2`.
- `L = 5`: infeasible; shortest refuting loop has 8 edges (> `|V_Q| = 6`), weight `-1/4`. Loop bound is `(L+1)*|V_Q|`, not `|V_Q|` (`refutingCycle_length_tight`).
- 3-cycle refutation: triangle weights `-1, -1, 1` at `L = 2` infeasible; multipliers `1,1,1` sum to `0 <= -1`. At `L = 1` the same triangle is feasible.

## SOP-27 why-peel bedrock
- L1: telescoping `φ dst <= φ src + wt` in an ordered additive group kills global length `n` (`excursion_walk_bound`). L2: counter `0..L` removes quotient-merged loops; `L+1` residual languages need `L+1` memory states (paper remark). L3: pigeonhole on `(L+1)*|V_Q|` lifted vertices gives the dichotomy, no middle case. L4: `|S|` enters only via `ProjectsTo` + run bound, checked per step on listed systems.
- Bedrock: telescoping + pigeonhole on a finite graph; "a cycle defeats every bound" additionally needs the Archimedean property. False bedrock found: "local excursion depth beats global period" is only L2; below it the statement is classical finite memory + pigeonhole.

## Law-4 novelty tag + external submission verdict
- `N0`: potential/negative-cycle duality, graph-copy counting (classical). `N1`: combined statement (concrete system + quotient + run counter + corrected bound, `L = 0` recovers the prior theorem) and its Lean proof incl. the `(L+1)*|V|` tight family; no match found in searched prior art. `N2`: none.
- Verdict: **GO** on `Foundation-0/quotient-lp-bounds` (done, PR #19). **HOLD**: `leanprover-community/mathlib4` (REFRAME to a small general quiver lemma; ask on Lean Zulip first), `Foundation-0/math0` (link only), `cslib-community/cslib-frontier` (already has Bellman-Ford), `1337isnot1337/solved-conjectures` (not eligible).
