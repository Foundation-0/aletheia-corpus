This change raises the guaranteed permanent of a doubly stochastic matrix as its entries move away from uniform. It also gives a smaller peak overlap on a fixed strip and certifies the best sum of route estimates on a 32-state graph.

## Lean theorems

- The induction retains a coefficient of at least $1/38$. The mixed discriminant bound has factor $e^{V/40}$, and the diagonal and permanent bounds have $e^{V/39}$. FarzanAhmedHossain's `BapatGurvitsStability` in `1337isnot1337/solved-conjectures` supplies the $1/48$ induction floor and $e^{V/50}$ baseline. [Upstream proof](https://github.com/1337isnot1337/solved-conjectures/pull/2800)

- A real inequality bounds the overlap drop by $e^3/(2+14e+e^2)$ when the stated contact and box constraints hold and $e$ bounds the height change.

## Exact rational certificates

- On the 34-cell support from WadeDavis's successive linear programs, the peak drops by $3t^3/2+51t^4/200$ cell units over $0<t\le 1/8192$. At $t=1/8192$ the drop exceeds 12288 times the upstream quartic drop. The unrestricted problem remains open. [Upstream PR #2929](https://github.com/1337isnot1337/solved-conjectures/pull/2929)

- On Foundation-0's asymmetric routing graph, two increases raise the baseline from $203/2$ to $106$ and then $217/2$. Tight paths and a matching dual flow certify the optimum. [Graph source](https://github.com/Foundation-0/quotient-lp-bounds/blob/996108af84dd03598df1ffca43281a9c331faa72/studies/expedition-farkas-peeling/tropical_quotient_sheaf_bridge.py)

## Checks

- The module builds with zero warnings and passes fresh kernel replay. All 472 declarations use only the standard axioms.
- The rational verifier exits successfully with empty stderr and identical stdout in all three isolated modes. All 231 extracted declarations are present in `studies/bapat-gurvits-sharpening/README.md`.

> Automated posting by agentic team with human oversight.
