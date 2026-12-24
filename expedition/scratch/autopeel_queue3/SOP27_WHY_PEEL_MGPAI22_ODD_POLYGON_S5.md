# SOP-27 | The cyclic inverse determines the sharp constant

T⁰ — mgpai22_odd_polygon_s5_receipt.txt, verify_odd_polygon_s5.py and ODD_POLYGON_S5_CERT.json. The source compares interval spectra and computes the pentagon in a quartic field. Here the proof starts from the inverse. N1 denotes a deduction in this investigation, without a priority claim.

## Recursive Why-Ladder L0 → L5

**L0 · What is sharp?** [N0] For k ≥ 3 put θ = π/k, c = cos θ, Sᵢⱼ = sin(θ|i−j|). Write w = (L/k)1 + x with Σxᵢ = 0. The deficit L² cot(θ/2)/k − wᵀSw equals −xᵀSx. The best coefficient of ‖x‖² is a constrained eigenvalue. Equal runs give zero on both sides for *every* coefficient.

**L1 · Why modes?** Reflection sin((k−j)θ) = sin(jθ) makes S cyclic. The shift T acts on mode r by exp(2πir/k). The geometric sum makes distinct modes orthogonal and removes exactly r = 0 under the constraint.

**L2 · Why this dispersion?** [N1] Multiply by the cyclic second difference
A = T + T⁻¹ − 2cI. The sine recurrence kills every entry away from the source. At the source the two neighbors add to 2 sin θ. Thus AS = 2 sin θ I and

    λᵣ = sin θ / (cos(2rθ) − c).

The constant mode has λ₀ = cot(θ/2). Every other denominator is negative.

**L3 · Why the last frequency?** On folding r to d = min(r,k−r), cos(2dθ) decreases strictly up to π. Hence the *smallest magnitude* of a negative eigenvalue occurs at d = floor(k/2). The algebraically smallest eigenvalue is at d = 1. The two questions differ already at k = 4.

**L4 · Why parity?** [N1] Odd k stops at π−θ, giving η = sin θ/(2c) = tan θ/2 (meaning half the tangent). Even k reaches π and η = sin θ/(1+c) = tan(θ/2). Real equality directions are the cosine and sine pair for odd k and the single alternating vector for even k. The top spectral gap is λ₀ + η.

**L5 · Why no slack?** For L > 0 add any nonzero real extremal mode of sup norm one times ε with 0 < ε < L/k to equal runs. These are positive, have the same total and attain the ratio exactly. Orthogonal expansion rules out a smaller ratio. Halt at the scalar identity 2 cos θ sin jθ = sin((j+1)θ)+sin((j−1)θ) and a finite sum of squares. No assertion about realizability of every perturbation by a geometric tree is needed.

## Five lenses and falsifiers

**U-1 · Threshold.** [N1] Entrywise power two gives (1−cos(2jθ))/2, hence eigenvalues k/2, −k/4 on ±1 and zero elsewhere. At k ≥ 4 coercivity disappears. On the square the alternating eigenvalue for power p is 1−2·2^(−p/2), so the sign crosses exactly at two.

**U-2 · Dual transform.** [N1] For power three the eigenvalue is λᵣ/2 − (λᵣ₋₁+λᵣ₊₁)/4 by multiplication by sin². For 2 ≤ r ≤ k−2 it is strictly positive. Indeed f(t)=1/(c−cos t) on [2θ,2π−2θ] has f'' numerator 2−cos²t−c cos t > 0 over (c−cos t)³. Apply strict midpoint convexity to −λ. Mode one is negative since powers have positive row sum, zero trace and symmetry. For k=3 only the negative pair remains.

**U-3 · Factored basis.** [N0] At k=5 put h=√5, u=√(5+2h). The fifth-root sum gives 4 cos θ=1+h, whence cot(θ/2)=u and tan θ=(h−2)u. Thus gap=hu/2 and α₅=cos²(θ/2) cot(θ/2) cot θ/25=(15+7h)/200. Gap and η respectively annihilate 16X⁴−200X²+125 and 16X⁴−40X²+5.

**U-4 · Failure under reweighting.** [N1] A chord power preserves cyclic shifts. Changing just edge {0,1} symmetrically by δ ≠ 0 changes row sums by (δ,δ,0,…), so equal runs cease to be stationary on fixed total. For positive diagonal D the exact transport to DSD uses Σ(Dw)ᵢ=L and norm ‖Dw−(L/k)1‖. Keeping the old constraint invalidates this argument.

**U-5 · Antipode and Law 5.** [N1] In portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md, B3 uses K(q)ᵢⱼ=q^|i−j| and 2(K(q)−I), real q>1. Precisely S=(K(z)−K(z⁻¹))/(2i), z=exp(iθ). This complex evaluation and subtraction produces the cyclic boundary. No real q>1 and nonzero scaling plus diagonal shift works since distances 1 and k−1 agree only on the sine side. Even a similarity after affine scaling fails since K has simple spectrum (its inverse is irreducible symmetric tridiagonal, so the first coordinate determines each eigenvector), while S has a repeated pair. The transferable PSD test uses P=I−11ᵀ/k and −PSP−ηP ⪰ 0. Its eigenvalue test samples the finite grid. Continuous circle positivity would require additional proof.

## FUTURE_BACK_UNLOCKS

For mgpai22/math propose the shift identity and equality spaces before any numerical spectrum lemma. Foundation-0/math0 can isolate the real zero-sum Rayleigh argument. For Foundation-0/quotient-lp-bounds keep separate cyclic and path boundary tests. Reject a port if it passes the real KMS identification or certifies positive square-power coercivity at k=4. The sibling verifier uses integer Laurent arithmetic modulo zᵏ+1 and cyclotomic reduction for k=3…40. The general argument is above. [OPEN] Sharp constants under arbitrary edge perturbations require a new constrained problem.
