/- Reading edition
Combines frame preservation under row additions, Gaussian truncation bounds, and block
Gram identities to establish geometric estimates for model points.
-/

import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.Auxiliary.G.GaussianEvenMomentBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace RowShearEstimates

variable {p : ℕ} [Fact p.Prime]

theorem is_frame_add_scaled_rows {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : ResidueClosureWittVectors p) {M : Matrix σ 𝒜 (ResidueClosureWittVectors p)}
    (hM : IsFrame2 M) :
    IsFrame2 (inverseBasisMatrix top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame2 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeCoordinates.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inverseBasisMatrix, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem map_rowShear_eq_addScaledRows {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* ResidueClosureWittVectors p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (addRowsWithCoefficients top bot (fun _ => c) w α l)) =
      inverseBasisMatrix top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [addRowsWithCoefficients, inverseBasisMatrix, map_add, map_sum, apply_ite f, map_mul]

end RowShearEstimates

theorem row_shear_reduction : RowShearReduction := by
  intro hInitialInput hSecondInput hThirdInput A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (hInitialInput S).mono ((hInitialInput S).and hrep (hThirdInput S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hWitness⟩, hCont, hunit, hReductionBound⟩
  have hScaledRowsFrame : IsFrame2 (inverseBasisMatrix top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    RowShearEstimates.is_frame_add_scaled_rows hinj _ hfr
  have hTransformedCondition : IsFrameAtPrime P (addRowsWithCoefficients top bot (fun _ => s) w) := by
    unfold IsFrameAtPrime
    rw [RowShearEstimates.map_rowShear_eq_addScaledRows]
    exact hScaledRowsFrame
  refine ⟨hTransformedCondition, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (ResidueClosureWittVectors P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.upper_companion P).M.F := fun v =>
      S.ξ P.1 E (inverseBasisMatrix top bot ((N v : ℤ) : ResidueClosureWittVectors P.1) M) a with hyDef
  set Y := S.ξ P.1 E (inverseBasisMatrix top bot (P.2 s) M) a with hY6
  have hy : ∀ v, S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial)) w) a P E = y v := fun v => by
    simp only [hyDef, IntervalDimensionModel.point2, RowShearEstimates.map_rowShear_eq_addScaledRows, map_intCast, hM]
  have hY : S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) a P E = Y := by
    simp only [hY6, IntervalDimensionModel.point2, RowShearEstimates.map_rowShear_eq_addScaledRows, hM]
  have hScaledImageEq : S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hY6, IntervalDimensionModel.point2, RowShearEstimates.map_rowShear_eq_addScaledRows, hM]
    exact cont.spanningFamily.smul _ _ _ _ hU hScaledRowsFrame
  set r := weightDist S a 0 with hrDef
  have hNormYEq : norm2 Y = r := hY ▸ ((hSecondInput S P _ E hP hTransformedCondition hU).metric a a).2.1
  have hny : ∀ v, norm2 (y v) = r := fun v => hy v ▸ ((hSecondInput S P _ E hP (hWitness v).1 hU).metric a a).2.1
  have hNormXiEq : norm2 (S.ξ P.1 E M a) = r := ((hSecondInput S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.reduceFiltration P (z v)) (y v) ≤ e := fun v => hy v ▸ (hWitness v).2 E hE
  have hMappedNInjective : Function.Injective fun v => residueProjectivePoint (N v : ZMod P.1) :=
      ElementaryShear.residue_point_injective.comp hCont
  have hGluedDistLe := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 hMappedNInjective (fun v => A.reduceFiltration P (z v)) y (wittResiduePoint (P.2 s))).1
  have hGluedNormLe := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 hMappedNInjective y y (wittResiduePoint (P.2 s))).2
  set h := perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) y (wittResiduePoint (P.2 s)) with hh
  have hContEstimate := cont.saturated_of_lift_base E M a top bot k N y (P.2 s) hU hfr hinj hint hCont hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, hNormXiEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hContEstimate
  have hip : k * r ^ 2 - μ ≤ pairing2 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hNormHLe : norm2 h ≤ k * r := hGluedNormLe.trans_eq (by simp [hny])
  have hDistScaledYLe : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, MetricCone.inner_smul_right2, hNormYEq, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (normOf_nonneg h) hNormHLe 2
    nlinarith
  have hsum : ∑ v, dist (A.reduceFiltration P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hScaledImageEq]
  calc dist (A.reduceFiltration P (C.eval2 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.reduceFiltration P (C.eval2 s)) (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.reduceFiltration P (z v))
          (wittResiduePoint (P.2 s))) +
        dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.reduceFiltration P (z v))
            (wittResiduePoint (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.ModelPointGeometry
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E.InfiniteDepthScaling (SeparatedByPoints)

theorem first_moment_eq_zero_of_matched_generated {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} (h : CoordinateModels.IsCenteredGaussian y) : y.firstMoment = 0 := by
  rw [Filtration2.firstMoment, h]
  exact integral_id_gaussianReal

theorem sq_pos_part_abs_sub_le_fourth_div_sq {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem dist_truncate_le_two_mul2 {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} (h : CoordinateModels.IsCenteredGaussian y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.truncate2 A) y ≤ 2 * norm2 y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := Filtration2.dist_truncate_sq A y
  rw [show y.marginalMeasure = _ from h, CoordinateModels.CenteredGaussianCombinations.gaussianReal_eq_map_mul (norm2 y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|norm2 y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      norm2 y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrable_pow_gaussianReal 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := sq_pos_part_abs_sub_le_fourth_div_sq hA' (norm2 y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gaussian_even_moment_eq_doubleFactorial 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ norm2 y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * norm2 y ^ 4 / A ^ 2 := by
      have : 0 ≤ norm2 y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * norm2 y ^ 2 / A) ^ 2 := by ring

theorem linearIndependent_update_add_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hWitness : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hWitness ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hWitness _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hWitness _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem is_frame_update_row_add_smul {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (ResidueClosureWittVectors p)} (h : IsFrame2 M) {α γ : σ} (hNonzero : α ≠ γ) (χ : ResidueClosureWittVectors p) :
    IsFrame2 (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame2 at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependent_update_add_smul h hNonzero _

theorem rowShear_bot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : SeparatedByPoints top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : addRowsWithCoefficients top bot c w (bot b) = w (bot b) := by
  funext l
  simp [addRowsWithCoefficients, hs.2]

theorem rowShear_insert {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : SeparatedByPoints top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    addRowsWithCoefficients top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (addRowsWithCoefficients top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (addRowsWithCoefficients top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [addRowsWithCoefficients, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [addRowsWithCoefficients]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section MatrixSections
variable {A : LocalExpansionData} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem pairing_comm4 (S : IntervalDimensionModel A n) (a b : σ × Fin n → ℝ) : blockMinGramForm S a b = blockMinGramForm S b a := by
  unfold blockMinGramForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : blockMinGram σ n S.κ y x = blockMinGram σ n S.κ x y := by
    unfold blockMinGram
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem pairing_sub_self (S : IntervalDimensionModel A n) (a b : σ × Fin n → ℝ) :
    blockMinGramForm S (fun x => a x - b x) (fun x => a x - b x) = blockMinGramForm S a a + blockMinGramForm S b b - 2 * blockMinGramForm S a b := by
  have h : blockMinGramForm S (fun x => a x - b x) (fun x => a x - b x) =
      blockMinGramForm S a a - blockMinGramForm S a b - blockMinGramForm S b a + blockMinGramForm S b b := by
    simp only [blockMinGramForm, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, pairing_comm4 S b a]
  ring

end MatrixSections

theorem _root_.ArithmeticCore.NumberFields.SlopeEstimates.model_point_geometry : ModelPointGeometryReduction := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).spanningFamily
  have hip : ∀ a b, pairing2 (S.point2 w a P E) (S.point2 w b P E) = blockMinGramForm S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, norm2 (S.point2 w a P E) = weightDist S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [weightDist, h0, ← hip, inner_self, Real.sqrt_sq (normOf_nonneg _)]
  have hnormal : ∀ a, CoordinateModels.IsCenteredGaussian (S.point2 w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, first_moment_eq_zero_of_matched_generated (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [weightDist, pairing_sub_self, ← hip, ← hip, ← hip, inner_self, inner_self, ← dist_sq_eq_norm_sq_sub_inner, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [IntervalDimensionModel.point2, C.hEquivariant E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hEndpointCondition
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hEndpointCondition
    rw [IntervalDimensionModel.point2, IntervalDimensionModel.point2, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, IsFrameAtPrime P (addRowsWithCoefficients top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tailWeight (fun j => a (top β, j)) l ≤
            tailWeight (fun j => a (bot β, j)) l) →
          S.point2 (addRowsWithCoefficients top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.point2 w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : addRowsWithCoefficients top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [addRowsWithCoefficients]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, hFrame⟩ := ih
        set w₀ := addRowsWithCoefficients top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hNonzero : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (addRowsWithCoefficients top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : ResidueClosureWittVectors P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [rowShear_insert hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, rowShear_bot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold IsFrameAtPrime
          rw [mat]
          exact is_frame_update_row_add_smul frame hNonzero _
        · rw [← hFrame a cond, IntervalDimensionModel.point2, IntervalDimensionModel.point2, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.shearMatrix E _ a (top b) (bot b) 0 _ hNonzero hU frame fun m => by simpa using hl m
    have e : addRowsWithCoefficients top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        addRowsWithCoefficients top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact dist_truncate_le_two_mul2 (hnormal a) hx

end ArithmeticCore.NumberFields.SlopeEstimates.ModelPointGeometry

end

end
