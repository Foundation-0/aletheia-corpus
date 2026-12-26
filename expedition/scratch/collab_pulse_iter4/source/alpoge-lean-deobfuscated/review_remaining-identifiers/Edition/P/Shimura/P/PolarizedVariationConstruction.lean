/- Reading edition
Constructs polarized variation data as direct sums and pullbacks along coordinate maps,
then produces an equivariant polarized variation for product charts with explicit block
forms for the representation and Hodge operator.
-/

import P.Shimura.B.BlockAnalyticity
import P.PureShimura.T.TensorOperationsOnPolarizedVariations
import P.PureShimura.A.AdmissibleDiscsAndLatticeDescent
import P.Siegel.A.AnalyticMatrixCalculus
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.A
open Matrix Complex PureShimura2 Filter Topology Metric
open Siegel2.AnalyticUniformization (archimedeanSum sym upperTriangularCoords matrixAnalyticOn hNoPrimeFactor upperHalf ackermannBound2 imagPartMatrix heightSubmodule)
open MixedShimura2.AnalyticUniformization (frameZeroSet hodgeMatrix)
open PureShimura2.FunctionalTranscendence (ActionDatum PolarizedVariationData)
variable {g : ActionDatum} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def directSum (R : PolarizedVariationData g p) (R' : PolarizedVariationData g q) : PolarizedVariationData g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  hAnalytic2 := ⟨analyticOn_fromBlocks R.hAnalytic2.1 R'.hAnalytic2.1, analyticOn_fromBlocks R.hAnalytic2.2 R'.hAnalytic2.2⟩
  pos v hWitness := ⟨by
    have h1 := (R.pos v hWitness).1
    have h2 := (R'.pos v hWitness).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [deriv_fromBlocks, deriv_fromBlocks, fromBlocks_diag_mul, (R.pos v hWitness).2, (R'.pos v hWitness).2]⟩
  inv γ v hWitness := by
    rw [← R.inv γ v hWitness, ← R'.inv γ v hWitness]
    simp [frameZeroSet, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  tagCoordMap β h h' := by
    obtain ⟨C, c, h1⟩ := R.tagCoordMap β h h'
    obtain ⟨C', c', h2⟩ := R'.tagCoordMap β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := FunctionalTranscendence.rangeSubfield2.one_le_upperHalf_height hu
    have hAckNonneg : (0 : ℝ) ≤ ackermannBound2 u := zero_le_one.trans k
    have hCLe : C * ackermannBound2 u ^ c ≤ (|C| + |C'|) * ackermannBound2 u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have hCPrimeLe : C' * ackermannBound2 u ^ c' ≤ (|C| + |C'|) * ackermannBound2 u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have hZeroLe : |(0 : ℝ)| ≤ (|C| + |C'|) * ackermannBound2 u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((fromBlocks_diag_mul (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans hCLe) (·.trans hCLe), ⟨hZeroLe, hZeroLe⟩, ⟨hZeroLe, hZeroLe⟩, (h2 u hu i l).imp (·.trans hCPrimeLe) (·.trans hCPrimeLe)]

def hWeightPreserved (ρ : FunctionalTranscendence.SubFamily g →* Matrix p p ℤ) (φ : κ → FunctionalTranscendence.archimedeanSum g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (hAnalytic2 : matrixAnalyticOn ℝ K s ∧ matrixAnalyticOn ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, hNoPrimeFactor ℝ H v w = H v * hNoPrimeFactor ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (frameZeroSet (ρ γ))ᵀ * H (FunctionalTranscendence.act5 γ v ∘ φ) * frameZeroSet (ρ γ) = H (v ∘ φ))
    (tagCoordMap : ∀ β, AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ upperHalf, ∀ i j,
      |H (β u) i j| ≤ C * ackermannBound2 u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * ackermannBound2 u ^ c) : PolarizedVariationData g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, matrixAnalyticOn ℝ F s → matrixAnalyticOn ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, hNoPrimeFactor ℝ (fun v => F (v ∘ φ)) v w = hNoPrimeFactor ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v hWitness => AnalyticAt.comp (f := fun y : FunctionalTranscendence.Point3 g => y ∘ φ) (h i j _ (m v hWitness)) (((rhoLinear φ).restrictScalars ℝ).analyticAt v),
      fun v hWitness w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v hWitness)).differentiableAt.hasFDerivAt.comp v ((rhoLinear φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a hAnalytic2.1).1, (a hAnalytic2.2).1⟩, fun v hWitness => ⟨(pos _ (m v hWitness)).1, fun w => by
    rw [(a hAnalytic2.1).2 v hWitness, (a hAnalytic2.2).2 v hWitness, (pos _ (m v hWitness)).2]; rfl⟩, inv,
    fun β h h' => tagCoordMap _ (fun u hu => (analyticAt_comp_right φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem exists_period_representation2 (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) {g r L M : ℕ} {B : MixedDatum g} (G : UniformizingFamily B r L M) :
    ∃ R : PolarizedVariationData G.interp ((Siegel2.SymplecticIndex g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (MixedShimura2.castBlock γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (Siegel2.hcLe2 (MixedShimura2.tau2 (G.point2 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.point2 v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.interp.X, R.K (FunctionalTranscendence.act5 γ v) = frameZeroSet (R.ρ γ) * R.K v * frameZeroSet (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := exists_hom_compatible a j g r L
  obtain ⟨a₂, ρ₂, hWeightCtrl, hAdmSeq, hImageSet, h₁, h₂⟩ := exists_action_data G.c M
  obtain ⟨R₂, r1, r2⟩ := FunctionalTranscendence.AdmissibleDiscs.reduction_main2 Siegel2.AnalyticUniformization.place_extension x.exists_scalar_of_commute B.D G.c M a₂ ρ₂ hWeightCtrl hAdmSeq h₁ h₂ hImageSet
  obtain ⟨R₁, s1, s2, hR1⟩ := (j.hWitness g).1
  let φ : archimedeanSum g → FunctionalTranscendence.archimedeanSum G.interp := fun p => .inl (Siegel2.AnalyticUniformization.stepIndex (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : FunctionalTranscendence.Point3 G.interp, v ∘ φ = upperTriangularCoords (MixedShimura2.tau2 (sym (v ∘ .inl))) := fun v => funext fun p => (Siegel2.AnalyticUniformization.sym_apply_eq_coord (v ∘ .inl) _ _).symm
  have e1 : ∀ v : FunctionalTranscendence.Point3 G.interp, sym (v ∘ φ) = MixedShimura2.tau2 (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq (congrArg MixedShimura2.tau2 (Siegel2.AnalyticUniformization.sym_transpose2 (v ∘ .inl))))
  have m : ∀ v ∈ G.interp.X, v ∘ φ ∈ heightSubmodule g := fun v h => (congrArg (· ∈ Siegel2.siegelProof g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.interp.X, FunctionalTranscendence.act5 γ v ∘ φ = Siegel2.AnalyticUniformization.act5 (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, action_apply G γ h, Siegel2.AnalyticUniformization.act5, Siegel2.AnalyticUniformization.act5, e1]
    exact congrArg upperTriangularCoords ((hπ γ.1).2 _ h.1).2.2
  have hCongr := fun γ v h => (congrArg (· ∘ Sum.inr) (action_apply G γ (v := v) h)).trans
    ((FunctionalTranscendence.act_of_mem (g := ⟨_, _, _, _, a₂, ρ₂, hWeightCtrl, hAdmSeq, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (hImageSet.1 _ _).1).symm
  refine ⟨directSum (directSum (hWeightPreserved (R₁.ρ.comp (π.comp (.fst _ _))) φ imagPartMatrix hodgeMatrix m ⟨(j.hStep53 g).2.1, fun i l =>
    (((Siegel2.AnalyticUniformization.place_extension ℝ _ _).1 _ _ _ _ _ (FunctionalTranscendence.rangeSubfield2.analytic_const_matrix _) (j.hStep53 g).2.1).1 i l).neg⟩
    (fun v h => ⟨hR1 v ▸ R₁.pos v h, fun w => by simpa only [s2, hR1] using R₁.shiftDerivation v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← hR1, ← hR1]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (hWeightPreserved (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.hAnalytic2 R₂.pos
      (fun γ v h => by rw [hCongr γ v h]; exact R₂.inv _ _ h.2) R₂.tagCoordMap)) (FunctionalTranscendence.rangeSubfield2.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.hBound55 g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(imagPartMatrix (β u) * J (Fin g) ℝ)) (by
      rw [hodgeMatrix, neg_mul_neg, mul_assoc, ← mul_assoc (imagPartMatrix _), show imagPartMatrix (β u) * imagPartMatrix (β u) = -1 from (j.hFirstCond g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), hodgeMatrix, ← fromBlocks_toBlocks (imagPartMatrix (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (Siegel2.hcLe2 (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (imagPartMatrix (FunctionalTranscendence.act5 γ v ∘ φ)) 0 0 (R₂.K (FunctionalTranscendence.act5 γ v ∘ .inr))) 0 0 0 = frameZeroSet (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (imagPartMatrix (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * frameZeroSet (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have hAux := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2.2
    rw [e2 γ v h, ((j.hStep53 g).2.2 _).2 _ (m v h), action_apply G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms hAux (G.c.bij.1 _ h.2).1)).2.1, act2, PureShimura2.L.ad_mul_vec_eq_conjugate hAux]
    simp only [frameZeroSet, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, fromBlocks_diag_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem period_constant_pos (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) : FamilyRepresentationBlockForm := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (exists_period_representation2 a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end MixedShimura3.A
