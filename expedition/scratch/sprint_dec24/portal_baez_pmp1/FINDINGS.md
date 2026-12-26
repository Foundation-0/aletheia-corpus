# FINDINGS: Baez PMP#1 (Langlands Reciprocity + Grand RH)
Full report: `OPUS56_BAEZ_PMP1_ANALYSIS.md` · checks: `sanity_pmp1.py` → `sanity_pmp1.out` (18/18 PASS, exact ℤ/ℚ except S6) · nothing N2.

## Portal (what Baez actually states)
- Part 1, reciprocity: irreducible motive M ⊂ H^k(X), X smooth projective over ℚ ⇒ L(M,s) = L(s−k/2, π), π cuspidal on GL_n.
- Part 2, GRH: all zeros of Λ(s,π) on Re s = ½. Together ⇒ L(H^k(X),s) zeros on Re = (k+1)/2; ζ_X zeros on ½, 3/2, …, poles on 0, 1, 2, …
- Serre zeta ζ_X(s) = ∏_p exp(Σ_n |X(F_{p^n})| p^{−ns}/n). The 2026 Lean claims are flagged by Baez as unrefereed, and Lean-only proofs "don't count".
- Fine print (A1/A2/A5): "H^k is a sum of irreducible motives" is conjectural (semisimplicity); irreducible ⇒ cuspidal needs Tate-type input; L(s−k/2) normalization checks out. Baez's circle has ζ = ζ(s−1)/L(s,χ₋₄), which has poles on Re = ½ (non-proper case).

## Top 4 why-peel bedrocks
1. Missing surface: Weil's RH for curves is Hodge-index positivity on C×C. Spec ℤ×Spec ℤ = Spec ℤ, so there's no diagonal intersection form and no global Frobenius. Deligne 1974 used monodromy plus Rankin's tensor-square trick, not Hodge index (correction to brief). Over F_q the "point" has no zeros: ζ is the H¹ of an arithmetic curve.
2. GRH is ill-posed without continuation and a functional equation, which come only from automorphy. Reciprocity is blocked at (i) non-regular Hodge–Tate weights (most motives: h^{p,q} ≥ 2), (ii) residual automorphy beyond GL₂, (iii) non-endoscopic functoriality.
3. The critical line is Weil positivity: RH ⇔ W(φ*φ̃) ≥ 0, i.e. the explicit formula is a unitary trace. Symmetry s ↦ 1−s̄ only pairs zeros. Every program (Hilbert–Pólya, Connes–Consani, F₁, de Branges, which fails by Conrey–Li) stalls at constructing the positive form without assuming RH. de Bruijn–Newman: RH is a knife-edge (0 ≤ Λ ≤ 0.2).
4. Future-back: the completed Λ is primary (∞ is an equal place); RH means purity of weights, not zero locations; reciprocity is a trace of a categorical equivalence; motives may end up defined from automorphic data.
- Ladder placement: every 2026 claim sits where reciprocity is known. Nov/Dec-11 and repo Artin are k = 0; Dec-19 elliptic Sym^n is k ≥ 1 via Newton–Thorne. Reciprocity itself is untouched.

## Convergence verdicts (Law 5)
- **N1, `definition`:** the claimed RH route's root `ExplicitFormula.exists_castelnuovoSeveri` is literally Bedrock 1's Castelnuovo–Severi D·D ≤ 2d₁d₂ ("Obstruction C"). This is from repo docs only; upstream source and correctness not assessed.
- **N1:** the repo's claimed theorem set (RH, Dirichlet GRH, ERH, Artin holomorphy) is the k = 0 slice of PMP1, with no reciprocity content.
- **N0, `math0`:** Cohn–Elkies-style LP and the Weil explicit formula share the shape "positive-definite test function + summation formula", which is already known (Fourier optimization for zeros). math0 not inspected.
- **N0, `continuum`:** Weil q-numbers ("all conjugates of α/√q on the circle") vs Salem is the one exact match, and it's shallow. Sato–Tate shows up only numerically. Not inspected.

## Top 3 exact / Lean 4 strikes (Init + Int/Rat, no native_decide)
1. `WeilGram.lean`: integer Gram M_ij = q^{min(i,j)}(q^{|i−j|}+1−N_{|i−j|}) is PSD ⇔ RH, rank = #distinct Frobenius eigenvalues. Sharp witness v = (a,−2) gives 2(4p−a²). Verified for 11a3 (p<200, N≤8) and genus 2 (N≤10). Gate: specialize the repo's `primeSide ≤ degreeProduct + C·errorTerm` to this.
2. `CircleZeta.lean`: |X(F_p)| = p − χ₋₄(p) for x²+y²=1 (p<500, including p=2), plus the quadratic-reciprocity periodicity table. Shows GL₁ reciprocity and the non-proper pole caveat.
3. `ModularityShadow.lean`: a_p(11a3) = [q^p] η(z)²η(11z)² and a_p² ≤ 4p for p<200 by `decide +kernel` (verified in Python to p<1000, including 32a).
