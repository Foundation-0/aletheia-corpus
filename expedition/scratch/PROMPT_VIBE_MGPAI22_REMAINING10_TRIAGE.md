Inspect ALL 10 remaining unexcavated problem directories in `$HOME/.cache/aletheia-work/mgpai22_math_portal/` (`math-sprint/results/` and top-level `groemer-disks/`) to identify every unformalized gap, informal proof, open frontier case, or potential counterexample suitable for exact-$\mathbb{Z}/\mathbb{Q}$ certification and Pure-`Init` Lean 4 (`v4.36.0`) formalization!

Target problem directories to inspect:
1. `groemer-disks` (top-level `groemer-disks/` AND `math-sprint/results/groemer-disks/`)
2. `math-sprint/results/from-twenty`
3. `math-sprint/results/gori-two`
4. `math-sprint/results/gori-six`
5. `math-sprint/results/gori-seven`
6. `math-sprint/results/missing-119`
7. `math-sprint/results/polycube-volumes`
8. `math-sprint/results/polyiamond-claim`
9. `math-sprint/results/small-spectrum`
10. `math-sprint/results/upper-spectrum`

(Already covered — SKIP these: `hexagon-forms`, `perfect-polycubes`, `polyiamond-leaves`, `odd-polygon-hulls`, `disk-perimeters`.)

Task (FAST & CONCISE — read each `REVIEW.md`, `README.md`, or Lean/TeX status summary; do NOT modify any repo files!):
1. For each of the 10 problems, record in 1 compact line:
   - What theorem/problem it addresses,
   - Whether Lean is complete vs has gaps/informal sections/sorry/axioms/unformalized lemmas (cite exact `file:line`),
   - Whether any open frontier case (`n+1`, sharper constant, algebraic obstruction, or counterexample) sits right next to it,
   - Cross-pollination link to our pillars (spectral/circulant, lattices/polycubes/polyiamonds, quadratic forms/number theory, discrete geometry/LP).
2. Rank the **TOP 3 highest-EV targets** for immediate exact-$\mathbb{Z}/\mathbb{Q}$ + Pure-`Init` Lean `v4.36.0` formalization (or direct upstream PR contribution to `mgpai22/math`!).
3. Write a concise `<=20` line summary receipt to `$HOME/Projects/expedition/scratch/mgpai22_remaining10_triage_receipt.txt` (1 line per problem + `TOP1=`, `TOP2=`, `TOP3=`, `UPSTREAM_PR_CANDIDATE=`).
