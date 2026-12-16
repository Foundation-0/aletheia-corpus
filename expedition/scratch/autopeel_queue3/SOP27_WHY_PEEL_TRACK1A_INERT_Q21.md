# SOP-27 | Two parity chains and the first surviving digit

T⁰ — track1a_inert_q21_probe_receipt.txt, verify_inert_q21_probe.py and TRACK1A_INERT_Q21_CERT.json. Cross-checks use math0_inert_harmonic_q21_pr_receipt.txt, track1a_weighted_harmonic_receipt.txt and bala_full_lean/Bala/{Sequence,UniversalIff}.lean. N1 identifies deductions here, without asserting literature priority.

## Recursive Why-Ladder L0 → L5

**L0 · Which object gains digits?** [N0] Use the falling binomial convention and define

    V(N) = Σ_{j=0}^N C(N,j)(−4)^(N−j) C(2j,j) C(mN+sj,sj)
    Δᵣ = V(npʳ) − V(np^(r−1)),   Δ₀ = 0.

For s=3,4 use trace a=p+1−#E(Fₚ) for y²=x³+1, x³−x respectively. With L the backward shift set F=(1−apL+p³L²)Δ and G=Q21=(1−ap²L+p⁵L²)F, zeroing output slots below two at each stage. Inert means a=0. F then denotes the source's Q₀Δ.

**L1 · Why two steps?** The middle coefficient vanishes exactly. Now Fᵣ=Gᵣ−p⁵Fᵣ₋₂ for r≥4. Assume v(F₂)≥3, v(F₃)≥5 and v(Gᵣ)≥3r−4 for r≥4. The last assumption is a separate arithmetic problem. The source tests finite ranges.

**L2 · Why 5/2?** The homogeneous characteristic polynomial X²+p⁵ joins (0,5) to (2,0) on its Newton polygon. Equivalently a valuation tie requires 2v(X)=5. Integer depths keep separate offsets on the two parities. The seeds give b₂ₖ=5k−2 and b₂ₖ₊₁=5k, hence bᵣ=floor(5r/2)−2, an improvement floor(r/2)−1 over 2r−1.

**L3 · Why can forcing not erase the slope?** [N1, conditional] bᵣ=bᵣ₋₂+5 and 3r−4−bᵣ=floor((r−3)/2). Induction gives v(Fᵣ)≥bᵣ. More precisely for Uᵣ=Fᵣ/p^bᵣ,

    Uᵣ + Uᵣ₋₂ ≡ 0 mod p^floor((r−3)/2).

At four the tie allows cancellation. From five onward even the first digit is determined. Starting at any r≥3, (−1)^j Uᵣ₊₂ⱼ agrees with Uᵣ through floor((r−1)/2) digits for every j≥0 by telescoping. Thus each signed chain converges p-adically. Direct sums at (s,p,m,n)=(3,5,1,1),(4,7,1,1) give (U₃,U₄) mod p respectively (2,1),(5,3), with v(G₄)=8 in both cases. Under the forcing bound these witness sharpness at every depth including v(F₂)=3.

**L4 · Why a different odd-depth lift?** Δ₂ₖ₊₁=F₂ₖ₊₁−p³Δ₂ₖ₋₁. A first order one gives 3k+1 since 5k>3k+1 for k≥1. Order two gives at least 3k+2, with a tie at k=1. At (4,7,1,1) direct evaluation gives raw orders 2,3,5,6 and filtered 3,5,8. The depth-three equality propagates since 5k>3k+2 for k≥2. Falsifier for skipping the tie check is Δ₁=p², Δ₃=p⁶, which gives v(F₃)=5 anyway. The raw lift does not raise the filtered floor.

**L5 · Why the first digit?** For n=1,m≥0,p≥5 subtract the m=0 sum. Its difference vanishes mod p² by the central binomial identity V(N)=(-1)^N C(2N,N) (take the constant term of (z+z⁻¹−2)^N) and binomial lifting. At j=p the endpoint agrees with its depth-zero counterpart mod p² since C(pA,pB)≡C(A,B) mod p². This follows by grouping nonmultiples of p in blocks and pairing reciprocal residues. At 0<j<p the upper half carries in C(2j,j). For the rest put cⱼ=floor(sj/p), uⱼ=−C(2j,j)/(j4ʲ). Extracting coefficients via (1+x)^p ≡ 1+x^p gives the final binomial C(m+cⱼ,cⱼ) mod p. Since C(p,j)/p ≡ (−1)^(j−1)/j,

    Δ₁/p ≡ −4 Σ_{1≤j≤(p−1)/2} uⱼ [C(m+cⱼ,cⱼ)−1] mod p.

At m=1 the bracket equals cⱼ. For (4,7) the counts 0,1,1 give −6/32−20/192=−7/24 of order one. This forces divisibility by 49. Direct evaluation settles equality. Halt at coefficient extraction and integer divisibility.

## Five lenses and falsifiers

**U-1 · Threshold.** [N0] Work locally at p≥5 with p∤n and N=npʳ. The normalized difference Δᵣ/N vanishes modulo N² exactly when v(Δᵣ)≥3r. For p|n replace r by v(N) in this equivalence. The quadratic truncation of (1−exp(−NH))/N for integral H agrees with H−NH²/2 modulo N² since vₚ(j!)≤(j−1)/4 and j≥3 (handle j=3 separately). In the constant-term realization take A=(1−t⁻¹)⁻¹, X=Aᵐ(tˢ(2+z+z⁻¹)−4), H=log(Xᵖ/σX)/p with σ raising variables to p. Expand in an iterated Laurent series field at t infinity with integral leading coefficient inverse in the z series. The ratio is 1 mod p. Multiplying by AXᴺ and taking constant terms yields Δᵣ/N since CT A(σX)^(N/p)=V(N/p) by selecting multiples of p in A. At (3,5,1,1,1) the quotient (18464−4)/5 ≡ 17 mod 25 has order zero. This kills the universal SOP-25 strengthening.

**U-2 · Transform and quantifiers.** [N0] Bala.integerClassification at base −4 gives the 3r tower for all signed m, primes ≥5, n,r≥1 exactly for positive s≤2. At m=0 the central identity removes s, hence the same guarantee. This uses the existing theorem, without rebuilding it. A pointwise converse fails at (s,p,m,n,r)=(5,5,3,2,1), which passes. The universal bound is on 3r even when p divides n.

**U-3 · Carry basis.** [N1] At p=5 the two weights −4uⱼ both equal 2 mod 5. For any s≥3 let M be the least positive power of five exceeding floor(2s/5), m=M−1. For 0<c<M the coefficient C(M−1+c,c) vanishes mod 5 since (1+x)^M ≡ 1+x^M and c−1<c. Thus Δ₁/p equals −2 mod 5 for s=3,4 and −4 thereafter. This is a single constructive failure rule for every excluded step. The verifier tests s through 150.

**U-4 · Single-count failures.** [N1 finite] For every prime 5≤p≤997 use the L5 range. H₁ sums uⱼ once for cⱼ>0 and W sums cⱼuⱼ. Entries list every numerator hit in lowest terms.

| s | H₁ primes | W primes |
|---|---|---|
| 3 | none | none |
| 4 | 7 | 7 |
| 5 | 7,83 | 23,743 |
| 6 | 7 | 13 |

All listed numerator orders are one. Direct V at m=n=1 gives order two at every W hit and order one at each false positive. At (5,7) H₁=−7/24 but W=−19/48. The certificate records both fractions for every hit. No elliptic trace assumption extends here to steps five and six.

**U-5 · Antipode and Law 5.** The two shifts carry different multipliers p³ and p⁵. Their root valuations differ. Replacing either by the other breaks L4. For a≠0 the omitted one-step term returns. Cyclic archimedean Fourier order and affine prime sieves supply no valuation bound.

## FUTURE_BACK_UNLOCKS

Foundation-0/math0 can extend the PR 128 recurrence lemmas with signed stabilization and the explicit M−1 witness. [OPEN] Prove the unrestricted Q21 input and seed estimates independently, or find a violating family. One violation defeats that route to unconditional sharpness. Neither mgpai22/math nor Foundation-0/quotient-lp-bounds has a matching operator here. The sibling verifier recomputes the two seeds through depth four. The all-depth conclusions above are implications.
