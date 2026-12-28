# SOP-27 Recursive Why-Peel: Witt Carry Dual Sieve

Blinded audit. Labels stripped to bare operators. T1-T4 false-bedrock sieve at each layer.

## Layer 0: order-2 collapse, ALL Delta (matrix_witt_carry_trivial)

Operator: induction on Delta via integer column operations u_s -> u_s - gamma_s*u_D, v_D -> v_D + sum gamma_s*v_s, preserving sum u_s v_s^T over Z.

Why: last column either vanishes mod p (absorb into tangent) or has a unit coordinate; clear that row, making new last column divisible by p; induction applies. Constructive, total over all Delta, shapes, primes.

T1: No hiding place. T2: base Delta=0 trivial; step uses only EuclidPrime. T3: acyclic (reach_iff_border depends on this, not vice versa). T4: no scope gap.
Bedrock: CERTIFIED.

## Layer 1: order-3 collapse, Delta=2,3 (carry_trivial_two, carry_trivial_three)

Operator: kill degenerate terms -> ZeroTerm/NonDeg case split -> common-factor reduction to order-2.

Delta=2: one nondegenerate term cannot cancel (unit product != 0 mod p). Two nondegenerate cancelling terms have proportional first factors -> reduce to order-2 on (v_s, lambda_s*w_s).

Delta=3: three nondegenerate cancelling terms share a mode with all factors proportional (classify_three). If not, unit 2x2 minors in all three modes force a product of four units to be 0 mod p (no_three_nonprop), contradiction.

T1: Delta=4 can hide a counterexample; classify_three is specific to 3 terms. T2: kill is noncomputable but dichotomy exhaustive. T3: depends on Layer 0, acyclic. T4: Delta>=4 genuinely open.
Bedrock: CERTIFIED for Delta<=3. Wall at Delta=4 is structural.

## Layer 2: Q_L|_{K(L)} vanishes across >2.06M duals

Operator: dual sieve. Fix L, compute S(L), K(L)=ker M_L, carry pairing as linear functional c on K(L). One rank comparison per L.

Why vanishes (empirically): c always lies in row space of M_L. For p=2, Q_L(x)=sum_{a<b} x_a x_b <L, t_a o t_b> equals carry pairing on 0/1 kernel vectors (quadratic_soundness); Q_L additive on K(L) (quadratic_additive); basis checks suffice (quadratic_basis_criterion).

T1: Empirical only, 2,064,755 duals, 0 hits. T2: Lean proves the *criteria* but NOT Q_L=0 as an algebraic identity. T3: sieve independent of proofs. T4: finite shapes tested; identity may fail at untested dimensions.
Bedrock: NOT CERTIFIED. This is the false-bedrock layer.

## Layer 3: exotic kernel mystery (dim K > dim R2)

Witness: L=0000000001101011 in 2x2x2x2 p=2. |S|=9, dimK=2, dimR2=0.

Mystery: K(L) strictly larger than fibre-relation span R2(L) (here dimR2=0, no fibre relations at all), yet Q_L vanishes on all of K(L). Vanishing on fibre relations is explained (c_a linear on a fibre). Vanishing on K\R2 is unexplained by fibre linearity.

Why still isotropic: unknown. Evidence (0 hits on all tested exotic kernels, incl. 2x2x3x3 with |S|=81, dimK=59, dimR2=55) suggests a deeper identity: perhaps Q_L factors through K(L)/R2(L), or c is always in row space of M_L for structural reasons.

T1: No separation found in 2.06M duals; search space finite. T2: fibre-linearity certified for R2 only; false bedrock if extended to K. T3: no circularity. T4: gap dimK-dimR2>0 is where new ideas needed.
Bedrock: NOT CERTIFIED. Active research frontier.

## Next-wave attack 1: prove Q_L=0 on K(L) as algebraic identity (order-3)

Show carry coefficient vector c is always in row space of M_L. For each singular point x_a, L~(x~_a)=p*c_a; singularity means all contractions vanish. Express c_a as linear combination of rows of M_L (coordinates of rank-one tensors t_a). This is a statement about syzygies of the singular locus ideal. Formalize: for all L, rank(M_L) = rank(M_L augmented with c).

## Next-wave attack 2: extend classify_three to Delta=4 via 3x3 minor identity

For four nondegenerate cancelling terms t0+t1+t2+t3=0, consider 3x3 minors of any three terms. If no mode has all four factors proportional, derive contradiction via product-of-units generalizing no_three_nonprop. Key lemma: four rank-one tensors summing to zero mod p must have linear dependency among factors in some mode.

## Summary

| Layer | Statement | Status |
|-------|-----------|--------|
| 0 | Order-2 collapse, all Delta | CERTIFIED (Lean) |
| 1 | Order-3 collapse, Delta<=3 | CERTIFIED (Lean) |
| 2 | Q_L=0 on K(L), >2.06M duals | EMPIRICAL (sieve) |
| 3 | Exotic kernels (dimK>dimR2) still isotropic | MYSTERY (open) |

False bedrock is Layer 2: sieve evidence consistent with universal collapse but does not prove it. Layer 3 isolates the precise structural gap.
