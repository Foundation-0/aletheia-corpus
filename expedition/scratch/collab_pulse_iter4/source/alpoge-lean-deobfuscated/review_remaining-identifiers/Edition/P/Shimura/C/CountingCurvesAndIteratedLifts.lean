/- Reading edition
Formulates a criterion producing analytic curves from large finite point sets, verifies
two instances, and derives an iterated lift under additional geometric hypotheses.
-/

import P.SpecialSubvarieties.D.DiagonalProductsAndPairedCounting
import P.Shimura.C.CountingFamilyBoundReduction
import P.MixedShimura.F.FinalCountingAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F Matrix Metric MvPolynomial
open Siegel2 (NonzeroScalarProportional HasTranscendenceDegreeAtMost)
open MixedShimura2 (modular_uniform_below_budget FixesLowVectors)
open MixedShimura2.N (subset_of_closed6 mem_closed_of_proportional projectively_equivalent_symm)
open GrowthBounds (CoordDual)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {κ κ' S : Type}
def IsControlledPoint (d : ℕ) (p : B.P r) : Prop := ZilberPink3.JordanSl2Decomposition p.1 ∧ PureShimuraBounds2.LevelFunction B.D d p.2
theorem IsControlledPoint.mem_hom_iff_intertwines {d} {p : B.P r} (h : IsControlledPoint d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def countingCurveCriterion (Θ : B.P r → κ → ℂ) (𝔲 : MixedShimura2.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, CoordDual Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, IsControlledPoint d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ hFinMod (specialHull 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, LocalModelGrowth x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, TorsionMatrixCompatibility l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (l ⊓ specialHull 𝔲 (x 0)) (x 0)) fun t => lexKey (x t)
theorem shifted_power_root_bound {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (yBound5 : 1 ≤ Y) (hNRel : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) {Φ : ℕ → ℕ} {𝒮 : Scheme2} {𝒟 : MixedShimura2.AsympMonotone g r M 𝔲} {d : ℕ}
include a l1
theorem counting_curve_of_bounded_locus (h : ShimuraComponentBounds.AnalyticCurveCounting Φ 𝒮) (lv : ZilberPink3.logT 6 g M) (φ : QuasiperiodicLift 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (hDegree15 : ShimuraComponentBounds.layeredSizeAtMost ⟨r, 𝔲, 𝒟, B⟩ d) : countingCurveCriterion (stateAt (MixedShimura2.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, IsAdmissibleExtension l p ∧ SizeAtMost2 l N ∧ pairedLocus l p ⊆ pairedLocus (specialHull 𝔲 p) p) d (Φ d) := fun e β f e0 hDegLe36 hf _ k N F n1 hF hc => by
  have hyPolar : MixedShimura2.Special2.depth4 𝔲 := 𝒟.symm
  choose! l b1 b2 first_index_card_le_two_pow_T using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, hLeMul3, hEvalIff2⟩ := h g M lv _ φ d hDegree15 e β N F l f e0 hDegLe36 n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, b1 p m, b2 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ pairedLocus (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨neg_one_zpow_mul_self3, hSubLe7, -⟩ := ((L _ _).2 ((L _ _).1 (b1 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, hLeMul3, fun k v w => mono6 (hEvalIff2 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, hScaleEq22⟩ := And.intro (inf_compatible_and_locus_inter a v neg_one_zpow_mul_self3) (inf_compatible_and_locus_inter a v ((L _ _).1 ((l1 g r B).1 𝔲 hyPolar _ (hF _ m).1.mem_hom_iff_intertwines).1).1)
  refine dim_le_of_slice_subset l1 v1 v3 ?_
  rw [v2, hScaleEq22, hSubLe7, ← target_matches a l1 hyPolar (hF _ m').1.mem_hom_iff_intertwines (first_index_card_le_two_pow_T p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (first_index_card_le_two_pow_T p' m')
theorem counting_curve_of_paired_locus (y₀ : AuxiliaryConstructionInputs) (two : ProductCompatibility4) (h : ShimuraComponentBounds.PairedCurveCounting Φ 𝒮) (lv : ZilberPink3.logT 6 g M) (φ : QuasiperiodicLift 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (hDegree15 : ShimuraComponentBounds.layeredSizeAtMost ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : MixedDatum (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : LinearGroup.IsProductDatum e) (hBlockData3 : ShimuraComponentBounds.IsBoundedContext B₂ d) : countingCurveCriterion (stateAt (MixedShimura2.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // IsControlledPoint d s} => hasBoundedPairWitness e 𝔲 s.1) d (Φ d) := fun n β f e0 hDegLe36 hf ⟨s, hs⟩ _ N F hFSpec hF hc => by
  have hyPolar : MixedShimura2.Special2.depth4 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨hTwoLeft, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l b1 b2 first_index_card_le_two_pow_T using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, hUSpec, hEvalIff2⟩ := h g M lv _ φ d hDegree15 B₂ e s q hBlockData3 hs.1 hs.2 n β N F l f e0 hDegLe36 hFSpec hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, b1 p m, b2 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change blockDiagonalPair e s (x 0) ∈ pairedLocus (l p') (blockDiagonalPair e s p') at u
  refine ⟨x, x1, m, hUSpec, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (b1 p' m')).2 _).1 u
  obtain ⟨neg_one_zpow_mul_self3, hSubLe7⟩ := (L _ _).1 ad
  obtain ⟨v3, hScaleEq22⟩ := inf_compatible_and_locus_inter a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 hyPolar _ (hF _ m).1.mem_hom_iff_intertwines).1).1
  obtain ⟨⟨k₂, hKTwoLower, hKTwoAddTwo, -⟩, k₃, hKThreeLower, hFirstTerm, hMulLe⟩ := And.intro (hTwoLeft s hs.mem_hom_iff_intertwines k _ v) (hTwoLeft s hs.mem_hom_iff_intertwines _ _ v3)
  obtain ⟨v1, v2⟩ := inf_compatible_and_locus_inter a hKTwoLower neg_one_zpow_mul_self3
  refine mono6 (hEvalIff2 k₂ hKTwoLower fun t o => hKTwoAddTwo.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((dim_le_of_slice_subset l1 v1 hKThreeLower ?_).trans hMulLe.le) 1)
  rw [v2, hKTwoAddTwo, hFirstTerm, hScaleEq22, ← target_matches a l1 hyPolar (hF _ m').1.mem_hom_iff_intertwines (first_index_card_le_two_pow_T p' m' _ (hF _ m).1.mem_hom_iff_intertwines ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, hoMem, rfl⟩, hImageMem⟩
  exact ⟨o, ⟨hoMem, first_index_card_le_two_pow_T p' m' o ((((l1 g r B).2 _ _).2 v).2.1 hoMem) ((hSubLe7 _).1 hImageMem)⟩, rfl⟩
include x₀ trace_mul_neg
theorem exists_iterated_lift_of_card_bound (h3 : 3 ∣ M) {c₀ 𝒯} (hg : MixedShimura2.Good g M c₀ 𝒯) (D : MixedShimura2.AsympMonotone g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (normExponent : ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (Θ x) (Θ z) ↔ z ∈ levelOrbit M (pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) x))
    (hDimEq17 : ∀ p ∈ B.X r, dim (B.X r) (coordForm Θ) (toFamily2 M 𝔲 p) + Module.finrank ℚ 𝔲 = hFinMod (specialHull 𝔲 p) p)
    (co : ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, IsZeroLocusCorrespondence (B.X r) (coordForm Θ) fun x z => x ∈ B.X r ∧ z = modularAction γ δ x)
    (ju : ∀ V (Z : MixedShimura2.coefficientSpace g r M 𝔲) (x : ℂ → B.P r), Closed2 (B.X r) (coordForm Θ) V → LocalModelGrowth x → (x 0).1 ∈ Z.CoordPolynomial →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, TorsionMatrixCompatibility l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) →
        HasTranscendenceDegreeAtMost (1 + hFinMod (l ⊓ specialHull 𝔲 (x 0)) (x 0)) fun t => lexKey (x t)) → IsOptimalAt (B.X r) Θ (toFamily2 M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, IsControlledPoint d (modularAction γ δ z)) {Γ : Finset (Siegel2.SubFamily (g + r))}
    (hΓ : ∀ γ, FixesLowVectors γ → ∃ γ' ∈ Γ, FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ MixedShimura2.degree_closure_realization g r M) {T : Finset (IntGL B.D.n)}
    (t2 : ∀ δ ∈ B.D.level2 3, ∃ δ' ∈ T, δ' ∈ B.D.level2 3 ∧ δ'⁻¹ * δ ∈ B.D.level2 M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (MixedShimura2.UpperIndex r → Siegel2.LayeredIndex g M) * C * 3 ≤ ω) {V} (hV : Closed2 (B.X r) (coordForm Θ) V)
    (hPolyExists2 : ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, ∀ Z : MixedShimura2.coefficientSpace g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, CoordDual Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ modularAction γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : countingCurveCriterion η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (yBound5 : 1 ≤ Y) (hNRel : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (coordForm Θ) (toFamily2 M 𝔲 p) = k ∧
      ∀ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p, ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, Q s ((N + 2) ^ (e + 1)) (modularAction γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, IsOptimalAt (B.X r) Θ (toFamily2 M 𝔲) V p := by
  classical
  have hModel := a.b.hMLeB2 g r M c₀ 𝒯 hg
  have tr : ∀ γ, FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, ∀ W, Closed2 (B.X r) (coordForm Θ) W → Closed2 (B.X r) (coordForm Θ) (modularAction γ δ '' W) ∧
      (Subvariety2 (B.X r) (coordForm Θ) W → Subvariety2 (B.X r) (coordForm Θ) (modularAction γ δ '' W)) ∧
        dim (B.X r) (coordForm Θ) (modularAction γ δ '' W) = dim (B.X r) (coordForm Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.hFixedTR _ _ _ _ (co γ i δ d)).2 W hW
    rw [show relImage (fun x z => x ∈ B.X r ∧ z = modularAction γ δ x) W = modularAction γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (subset_of_closed6 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => modular_action_preserves_canonical (γ := γ) (δ := δ) (x := x) (B := B) trace_mul_neg l1 D.symm i d h
  have s2 := (a.b.degBound3 g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ theta_mem_projective_cone y2 using MixedShimura2.C.exists_linear_coordinate_chart (g := g) (M := M) D.symm
  choose Z hDimSplit hDataZ using fun (γ : Γ.filter FixesLowVectors) (o : MixedShimura2.UpperIndex r → Siegel2.LayeredIndex g M) => MixedShimura2.SymmetricOrbitExtensions.exists_transformed_degree_four_mul a.G a.l (MixedShimura2.SymmetricOrbitExtensions.toValueContext2 a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1) hModel (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, hPairSpec⟩, F', u1, hLeMul3, hEvalIff2⟩ := MixedShimura2.N.exists_subset_card_gt_of_cover (β := (Γ.filter FixesLowVectors × T.filter (· ∈ B.D.level2 3)) × (MixedShimura2.UpperIndex r → Siegel2.LayeredIndex g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      NonzeroScalarProportional (Θ p) (Θ q) ∧ hFinMod (specialHull 𝔲 q) q = hFinMod (specialHull 𝔲 p) p ∧ (modularAction i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).CoordPolynomial ∩ (Z i.1.1 i.2).Z ∧
        IsControlledPoint d (modularAction i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (modularAction i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := subset_of_closed6 hV a1
    choose o ho using (hModel.off _ m.1).2
    obtain ⟨first_index_card_le_two_pow_T, -, -, _, -, hNormPowBound2⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, hZMem, hZInZ⟩ : ∃ z ∈ pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.hMatrixInput g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (hNormPowBound2.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => LinearGroup.prob B.e (B.π τ) p.2)
        (by ext i j; simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul])) (PrimeFiltrationFamily.mem_own_lie_domain (paired_point_mem_domain m))⟩, (hNormPowBound2.self_of_nhdsWithin m.1).2⟩
    obtain ⟨hFirst, -, hLast⟩ := vertical_locus_preserves_hull_and_dim a l1 D.symm m hZMem
    obtain ⟨γ, g1, δ, g2, hRed⟩ := red z hFirst
    obtain ⟨⟨γ', hComp, hSizeBound, hGLe⟩, δ', hDoubleG, hDoubleBound, hDeltaSpec⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨hPredsDefinable, -, hScalarsFormula⟩ := mm _ (MixedShimura2.fixes_low_of_mem_level_group a.l hGLe) _ (roundedWeight_le_scaled x₀.lv _ h3 hDeltaSpec) z hFirst
    have hSpec := hDataZ ⟨γ', Finset.mem_filter.2 ⟨hComp, hSizeBound⟩⟩ o _ hGLe _ ⟨first_index_card_le_two_pow_T hZMem.1, hZInZ⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨hComp, hSizeBound⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨hDoubleG, hDoubleBound⟩⟩), o), _, hPredsDefinable, (normExponent p m _ hPredsDefinable).2 ⟨_, hGLe, _, hDeltaSpec, z, hZMem, rfl⟩, hScalarsFormula.trans hLast, ?_⟩
    rw [← actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l hGLe) hSizeBound _ _ hFirst]
    refine ⟨hSpec, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨hRed, a3 z hZMem γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (shifted_power_root_bound n0 yBound5 hNRel) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q hPredsDefinable hScalarsFormula hSpec hPair7 hPMem11 hDepthLe using hLeMul3
  obtain ⟨hGammaMem, hDeltaMem⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have hLift := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := hPolyExists2 _ hGammaMem _ hDeltaMem (Z γ₀ hPairSpec) fun i => (hDimSplit _ _ i).trans (by rw [theta_mem_projective_cone, mul_one])
  obtain ⟨x, v1, v2, v3, hScaleEq22⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => modularAction γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨hPMem11 p m,
      (f2 _ (hPMem11 p m).mem_hom_iff_intertwines).2 ⟨⟨_, mem_closed_of_proportional hV (hLift p m).1 (hPredsDefinable p m) (hScalarsFormula p m), rfl⟩, (hPair7 p m).2⟩,
      by rw [(mm _ hGammaMem _ hDeltaMem _ (hPredsDefinable p m)).2.2, hSpec p m, ← hDimEq17 p (subset_of_closed6 hV (hLift p m).1), (hLift p m).2.1], hDepthLe p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, hB, b1⟩ := hScalarsFormula p hp
        obtain ⟨b', b2, first_index_card_le_two_pow_T⟩ := projectively_equivalent_symm (hScalarsFormula p' hp')
        rw [← action_inv_cancel4 a hGammaMem δ₀.1 (hPredsDefinable p' hp'), ← show _ = modularAction _ _ (q p') from e, action_inv_cancel4 a hGammaMem _ (hPredsDefinable p hp), b1, smul_smul] at first_index_card_le_two_pow_T
        exact ⟨_, mul_ne_zero b2 hB, first_index_card_le_two_pow_T⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ hGammaMem _ hDeltaMem V hV).1
  obtain ⟨W, hWidthBound, hGeodesic, hWeights, hScaleLe, hAddBound⟩ := ju _ (Z γ₀ hPairSpec) x c1 v1 (e0 ▸ (hPair7 p m).1) (fun t o => (f2 _ (mem_X2 v1 t o)).1 (v3 t o)) hScaleEq22
  obtain ⟨-, b1, b2⟩ := tr _ (MixedShimura2.fixes_low_inv a.l hGammaMem) _ (inv_mem hDeltaMem) W hWidthBound.1
  have pm := subset_of_closed6 hV (hLift p m).1
  refine ⟨p, u1 m, _, b1 hWidthBound, mem_closed_of_proportional (b1 hWidthBound).1 ⟨_, hGeodesic, e0 ▸ action_inv_cancel4 a hGammaMem _ (hPredsDefinable p m)⟩ pm (projectively_equivalent_symm (hScalarsFormula p m)),
    Set.image_subset_iff.2 fun z o => (hWeights o).elim fun z' h => ?_, hScaleLe.trans b2.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, action_inv_cancel4 a hGammaMem _ (subset_of_closed6 hV h.1)]
    exact h.1
  · obtain ⟨first_index_card_le_two_pow_T, -, hNormPowBound2⟩ := mm _ (MixedShimura2.fixes_low_inv a.l hGammaMem) _ (inv_mem hDeltaMem) z (subset_of_closed6 hWidthBound.1 o)
    have hMm := (mm _ hGammaMem _ hDeltaMem _ (hPredsDefinable p m)).2.2
    rw [e0] at hMm
    have := And.intro (And.intro (hDimEq17 _ first_index_card_le_two_pow_T) (hDimEq17 z (subset_of_closed6 hWidthBound.1 o))) (And.intro (And.intro (hDimEq17 p pm) (hDimEq17 _ (subset_of_closed6 hWidthBound.1 hGeodesic)))
      (And.intro (hAddBound z o) (hSpec p m)))
    omega
end MixedShimura3.J
