## Summary

Adds `studies/ks-spine-signed-frustration-law/`: a standalone Pure-`Init` Lean 4.36.0 development (12 public theorems, zero Mathlib imports) with an exact-integer Python verification script establishing the exact maximum frustration index of signings of the complete tripartite graph $K_{2,3,m}$.

## Theorem

Let $F(m)$ be the maximum frustration index over all signings of $K_{2,3,m}=K_{2,3}\vee mK_1$. For every integer $m\ge0$,
$$
F(m)=3+\left\lfloor\frac{25m}{16}\right\rfloor
-\mathbf 1_{m\bmod16\in\{0,2,9,13\}}
-\mathbf 1_{m\in\{0,1,6\}}.
$$
The residues $0,2,9,13\pmod{16}$ are persistent losses and $0,1,6$ are the additional exceptions; $F(m+16)=F(m)+25$ for every $m\ge7$. The theorem `tripartite` proves `feasible m t ↔ t ≤ formula m` after the switching reduction `reduceCost`.

## Verification

- **Lean 4.36.0 (`lean -DwarningAsError=true`):** exit 0, zero warnings, `import Init` only; zero `sorry`, custom axioms, `native_decide` or `partial`.
- **Axiom audit:** all 12 public theorems depend on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay:** `leanchecker -v` and `leanchecker --fresh` both exit 0.
- **Exact Python (`verify_ks_spine_frustration.py`):** exact integer arithmetic, zero floats, zero AST `Assert` nodes. Exhaustive search of signing multiplicities by marginal inequalities, independently of the Lean construction table, confirms all 55 optima for $0\le m\le54$. Output is 55 lines byte-identical across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

## Files

- `studies/ks-spine-signed-frustration-law/KsSpineFrustration.lean`
- `studies/ks-spine-signed-frustration-law/verify_ks_spine_frustration.py`
- `studies/ks-spine-signed-frustration-law/README.md`
- `studies/ks-spine-signed-frustration-law/manifest.json`

## Novelty

The result was independently derived and formally verified. Literature searches found no matching formula. Publication priority remains unconfirmed; not peer reviewed.
