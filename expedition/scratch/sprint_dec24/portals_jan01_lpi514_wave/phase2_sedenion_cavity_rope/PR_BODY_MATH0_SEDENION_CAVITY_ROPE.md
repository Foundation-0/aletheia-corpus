Add a standalone pure-`Init` Lean 4.37.1 formalization (206 public theorems) and an independent exact Python verifier in `studies/sedenion-cavity-rope-obstructions/` proving four algebraic limits and explicit breakdown witnesses.

## What Is Proved

| Section | Theorems | Scope and Key Results |
|---|---:|---|
| Section 0: Ring core | 41 | Standalone commutative ring class `CR`, `Int` instance, and additive and multiplicative cancellation laws. |
| Pillar 1: 16D sedenion ceiling and 32D pathions | 137 | Universal Cayley-Dickson tower `CD R n`; imaginary anticommutation; quaternion associativity; octonion alternativity and orthogonal imaginary Moufang; closed-form octonion reflection `T_{u,v}`; universal 16D `L_U^2 = -||u||^2 I`, `L_V^2 = -||v||^2 I`, and `M^4 = (||u||^2 ||v||^2)^2 I` over any `CR R`; 16D non-orthogonal failure witness (defect squared `64`); and 32D pathion counterexamples shattering all three identities on 16 of 32 basis vectors. |
| Pillar 2: Two-photon cavity 4:1 ellipse | 6 | Cleared-denominator identity for `4*k1^2 + k2^2 <= 16*g^2` over any `CR R`; integer asymptote walls `k1 < 2*g` and `k2 < 4*g`; failure of `k2 = 0` when `k1 > 2*g` and `k1`-only crossover when `k2 < 4*g`; cleared-integer benchmark brackets for Point 9, 850 nm, `Q_mat = 10^7`, and the Rayleigh penalty in `(11.0, 11.1)`. |
| Pillar 3: Commutator-imaginary phase and fields | 12 | Skew-symmetry of `A_{ij} = (m_i - m_j) K_{ij}`; real-valued `det(D + i A)` with zero cubic cross-term over any `CR R`; purely imaginary off-diagonal triple `Q_01 * Q_12 * Q_20` and diagonal unitary rephasing; universal rank-2 cross-product null vector and integer vector `n(r) = (3r - 9, -2r, 3r)`; universal infinite 2-descent proof of `p^2 != 234 q^2` and integer residual `855`. |
| Pillar 4: RoPE cancellation and 4-bit copy | 10 | Universal zero-sum 2x2 matrix orbit cancellation over any `CR R`; exact `P = 4` quarter-turn cancellation and isotropic squared sum `2 (k_0^2 + k_1^2)(u_0^2 + u_1^2)`; cleared `P = 3` cancellation; orthogonal evicted key floor; and exact 4-bit period-2 copy overlap separation (`16/16` vs `4/16`, factor of 4) with uniform adjacent pair marginals (`4/16`). |

## Evidence Boundary

- Lean proves the exact algebraic identities, integer inequalities, infinite descent (`p^2 != 234 q^2`), and concrete 16D/32D and 4-bit witnesses listed above.

- The independent Python script `verify_sedenion_cavity_rope.py` replays all four pillars using exact `int` and `fractions.Fraction` arithmetic (zero floats, zero bare `assert` statements) and additionally computes concrete rank (`8`, `8`) and kernel dimension (`4`, `4`) checks on five generic 16D pairs, exact rational cavity fractions, and three rational Hermitian test cases.

## Files Added

- `studies/sedenion-cavity-rope-obstructions/SedenionCavityRopeObstructionsCore.lean` (2,439 lines, 206 public theorems, zero external imports)

- `studies/sedenion-cavity-rope-obstructions/check_axioms.lean` (208 lines, prints axioms for all 206 public theorems)

- `studies/sedenion-cavity-rope-obstructions/verify_sedenion_cavity_rope.py` (464 lines, stdlib-only exact verifier)

- `studies/sedenion-cavity-rope-obstructions/README.md`

- `studies/sedenion-cavity-rope-obstructions/SHA256SUMS.txt`

## Verification

- `lean -DwarningAsError=true --root=. -o SedenionCavityRopeObstructionsCore.olean SedenionCavityRopeObstructionsCore.lean`: exit 0, zero warnings.

- `LEAN_PATH=".:$(lean --print-libdir)" leanchecker --fresh SedenionCavityRopeObstructionsCore`: exit 0.

- `LEAN_PATH=".:$(lean --print-libdir)" lean check_axioms.lean`: 206/206 public theorems checked; 163 depend on no axioms, 43 depend only on `propext`, `Classical.choice`, and `Quot.sound`, zero non-standard axioms.

- Uncached kernel-closure audit (`--all --compare-lean-cache --fail-on-cache-bug`): 567 roots audited, 2,567 exact / 2,655 hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`.

- `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `verify_sedenion_cavity_rope.py`: byte-identical stdout SHA-256 `64cefbab4534` (payload SHA-256 `d76ed7fe390b`, status `SEDENION_CAVITY_ROPE_PASS`), empty stderr.

- `sha256sum -c SHA256SUMS.txt`: 4/4 OK.

> Automated posting by agentic team with human oversight.
