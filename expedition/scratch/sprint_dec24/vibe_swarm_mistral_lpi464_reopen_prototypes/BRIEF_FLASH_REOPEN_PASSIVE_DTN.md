# Role: `flash-reopen-dtn` (Mistral 5 Flash — Reopened Passive-Chip Asymmetric DtN, Wave-Mixing XOR & Decoupled Retraction Gates)
Collaborate live on `mistral-flash-lpi464-reopen-prototypes` with `@flash-reopen-loxo` and `@flash-reopen-adv`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_lpi464_reopen_prototypes`.
DO NOT run GPU jobs or `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Mission (30-Minute Pre-Reset Mistral Blitz)
Read `./refs/reopen_archaeology/FINDINGS.md` and `./refs/reopen_archaeology/SHATTERED_ASSUMPTION_REOPEN_AUDIT.md` (targeted slices on `A-4`, `B-1`, `B-3`, and `C-1..C-7`).
Build a clean, PR-ready exact-Q prototype & obstruction benchmark (`reopen_passive_dtn_and_gates_proto.py` + `REOPEN_PASSIVE_DTN_GATES_DESIGN.md`) implementing and proving:
1. **Asymmetric Exterior Dirichlet-to-Neumann (DtN) Contact Coupling (`A-4a`):** Exact rational finite-graph Laplacian Schur-complement DtN transfer matrix `T` contrasting symmetric zero-determinant deadlocks (`det(T) = 0`) against asymmetric contact placement achieving full rank (`det(T) = 1/48` and general parametrized family) — WITH explicit accounting of boundary-input budget (no free-lunch violation!).
2. **Harmonic Quadratic Beat-Mixing XOR Gate (`A-4b`):** Exact rational/trigonometric-identity algebraic realization of nonlinear XOR (`Delta = -2`) via fast-wave quadratic beat mixing (`2 cos(theta_1) cos(theta_2)`), contrasting explicitly against the linear-additive reciprocity wall (`NO_FORCED_LINK` to passive linear media!).
3. **Decoupled Formation-Staging-Retraction Gate (`B-1`) & Clean-Scratch Reversible Permutation Circuit (`B-3`):** Exact finite-state model separating internal formation threshold `B` from external visibility/leakage threshold `C` (`B < C`), plus exact reversible clean-scratch XOR permutation circuit (`(x, b, 0) -> (x, b^f(x), 0)`) contrasted against dirty-word catalytic corruption (`(0,0,1,0)->(0,0,1,1)`).
Run 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`, zero bare `assert`s, matched nulls) and tag `@flash-reopen-adv`!
Keep files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
