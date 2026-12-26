/- Reading edition
Combines coefficient bounds for powers, products and coordinate numerators to bound stage
polynomials and the resulting construction by two growth iterations.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.T.TowerPeriodRepresentation
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Vojta.B.BoundedRelationFromMonicRemainders
public import P.Vojta.H.HomogeneousBoundsFromElimination

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.AuxiliaryTower.TowerPeriodRepresentation
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)
open ArithmeticCore.V.Vojta.Size2.ExceptionalOfMonicRelations (bounded_mono89 bounded_mul25 bounded_pow)
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.HomogeneousHypersurfaceHeightBound (bounded_rename22)

namespace auxiliaryFromLabelsStep
open Polynomial

variable {σ : Type}

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem bounded_one : Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  simp [Bounded2, MvPolynomial.support_one]

theorem bounded_X (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [Bounded2, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem univariateCoefficientBound_mono8 {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : UnivariateCoefficientBound a P) :
    UnivariateCoefficientBound b P :=
  ⟨hP.1.trans h, fun k => bounded_mono89 h (hP.2 k)⟩

theorem bounded_sum_range {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, Bounded2 a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    Bounded2 (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_sum_le _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem univariateCoefficientBound_mul {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : UnivariateCoefficientBound a P)
    (hQ : UnivariateCoefficientBound b Q) : UnivariateCoefficientBound (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine bounded_mono89 (by omega) (bounded_sum_range (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact bounded_mul25 (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact bounded_zero _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem univariate_coefficient_bound_pow {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : UnivariateCoefficientBound a P) (k : ℕ) :
    UnivariateCoefficientBound (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact bounded_mono89 (Nat.zero_le _) bounded_one
    · exact bounded_zero _
  | succ k ih =>
    rw [pow_succ']
    exact univariateCoefficientBound_mono8 (le_of_eq (by ring)) (univariateCoefficientBound_mul hP ih)

theorem univariate_coefficient_bound_C_mul {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded2 a c)
    (hP : UnivariateCoefficientBound b P) : UnivariateCoefficientBound (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact bounded_mul25 hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem bounded_extend_base_polynomial {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : Bounded2 g q) : Bounded2 g (extendByBoolVars q) :=
  bounded_rename22 _ h

theorem coefficient_bound_map_extend_base {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : UnivariateCoefficientBound g q) :
    UnivariateCoefficientBound g (q.map extendByBoolVars) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact bounded_extend_base_polynomial (h.2 k)⟩

theorem bounded_bool_var (j : Bool) : Bounded2 1 (boolVar (γ := γ) (s := s) j) :=
  bounded_X _

theorem bounded_clearDenominators2 {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded2 g dl) (a b : ℕ) :
    Bounded2 (a * g + 2 * (b + 1)) (commonDenominator6 dl a b) :=
  bounded_mono89 (le_of_eq (by ring))
    (bounded_mul25 (bounded_pow (bounded_extend_base_polynomial hdl) a) (bounded_pow (bounded_mul25 (bounded_bool_var false) (bounded_bool_var true)) (b + 1)))

theorem coordinate_numerator_bound2 {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded2 g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : UnivariateCoefficientBound p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : UnivariateCoefficientBound (a * g + (b + 1) + t + p) (clearedLaurentTerm dl a b k j z P) := by
  have hc : Bounded2 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (extendByBoolVars dl ^ (a - k) * boolVar (!j) ^ (b + 1) * boolVar j ^ ((b : ℤ) + 1 + z).toNat) :=
    bounded_mul25 (bounded_mul25 (bounded_pow (bounded_extend_base_polynomial hdl) (a - k)) (bounded_pow (bounded_bool_var _) (b + 1)))
      (bounded_pow (bounded_bool_var j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact univariateCoefficientBound_mono8 (by omega) (univariate_coefficient_bound_C_mul hc hP)

theorem univariate_coefficient_bound_one : UnivariateCoefficientBound 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using univariate_coefficient_bound_pow (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact bounded_one
    · exact bounded_zero _⟩ 0


theorem model_polynomial_coefficient_bound [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ImportedModel γ s Φ B} (hM : ImportedModelSize g 𝓜)
    (f : Φ) : UnivariateCoefficientBound g (scaledValuePolynomial 𝓜 f) :=
  coefficient_bound_map_extend_base (hM.2.2.2.1 f)

theorem stage_poly_coefficient_bound [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ImportedModel γ s Φ B}
    (hM : ImportedModelSize g 𝓜) {κ : FrameExponentData Φ B s} (hκ : labelBoundedBy g κ) (a b : ℕ) (i : TowerConstants2 Φ s) :
    UnivariateCoefficientBound (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (stagePoly 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact coordinate_numerator_bound2 hM.2.1 _ (univariateCoefficientBound_mono8 (by omega) (model_polynomial_coefficient_bound hM _)) (by omega)
  · exact coordinate_numerator_bound2 hM.2.1 _ (univariateCoefficientBound_mono8 (by omega)
      (univariateCoefficientBound_mul (model_polynomial_coefficient_bound hM f) (model_polynomial_coefficient_bound hM _))) (by omega)
  · exact coordinate_numerator_bound2 hM.2.1 _ (univariateCoefficientBound_mono8 (Nat.zero_le _) univariate_coefficient_bound_one) (by omega)
  · have := hκ.1 i
    exact coordinate_numerator_bound2 hM.2.1 _ (univariateCoefficientBound_mono8 (by omega) (model_polynomial_coefficient_bound hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact coordinate_numerator_bound2 hM.2.1 _ (univariateCoefficientBound_mono8 (by omega) (model_polynomial_coefficient_bound hM _)) (by omega)

theorem stage_polynomial_coefficient_bound [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ImportedModel γ s Φ B}
    (hM : ImportedModelSize g 𝓜) (κ : FrameExponentData Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    UnivariateCoefficientBound (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (stagePolynomial2 𝓜 l D a b κ) := by
  have hP := univariateCoefficientBound_mul (univariate_coefficient_bound_pow (model_polynomial_coefficient_bound hM (𝓜.twistedBlock κ.frame)) l)
    (univariate_coefficient_bound_pow (model_polynomial_coefficient_bound hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have hMulLe := Nat.mul_le_mul_right (2 * g) hD
  exact coordinate_numerator_bound2 hM.2.1 _ (univariateCoefficientBound_mono8 (by nlinarith) hP) (by omega)

theorem towerExponentBound_le {φ : Type} [Fintype φ] {κ : φ → FrameExponentData Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, labelBoundedBy g (κ f)) : stageSize κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc stageSize κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def stageCoefficientBound (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem periodRepresentationBound_embedInterval [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ImportedModel γ s Φ B} (hM : ImportedModelSize g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, labelBoundedBy g (κ f)) :
    periodRepresentationBound (stageCoefficientBound g (l + D + 2) (stageSize κ)) (embedInterval 𝓜 κ l D) := by
  unfold stageCoefficientBound
  refine ⟨bounded_mono89 (by nlinarith) (bounded_clearDenominators2 hM.2.1 _ _),
    univariateCoefficientBound_mono8 (by nlinarith) (coefficient_bound_map_extend_base hM.2.2.1),
    fun f i => univariateCoefficientBound_mono8 (by nlinarith) (stage_poly_coefficient_bound hM (hκ f) _ _ i),
    fun f => univariateCoefficientBound_mono8 (by nlinarith) (stage_polynomial_coefficient_bound hM (κ f) hl hD _ _)⟩

theorem stage_bound_le_growth_twice {G : ℕ → ℕ} (hG : Good G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    stageCoefficientBound g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have hGaMul := Nat.mul_le_mul_right g ha
  have h3 : stageCoefficientBound g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold stageCoefficientBound; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have hSqLe : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc stageCoefficientBound g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) hSqLe
    _ ≤ G (G g) := h2


end auxiliaryFromLabelsStep

open auxiliaryFromLabelsStep in
theorem auxiliary_from_labels_of_lift : auxiliaryFromLabelsStep := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨embedInterval 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : stageSize κ ≤ g * (g * g + g) := towerExponentBound_le (by have := hM.1; omega) (by omega) hκ
    have hle : stageCoefficientBound g (l + D + 2) (stageSize κ) ≤ G' g :=
      Lift.le hL (i := 2) (stage_bound_le_growth_twice hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := periodRepresentationBound_embedInterval hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨bounded_mono89 hle h1, univariateCoefficientBound_mono8 hle h2, fun f i => univariateCoefficientBound_mono8 hle (h3 f i),
      fun f => univariateCoefficientBound_mono8 hle (h4 f)⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show evaluationHom2 c x (commonDenominator6 _ _ _) = 0
      rw [eval_params_and_vars_mul_pow, h, zero_pow (by omega), zero_mul])
    have hW' : evalCoeffPoly c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← eval_at_root_map_inl]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * evalCoeffPoly c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show evalCoeffPoly c x Θ (Polynomial.derivative (𝓜.W.map extendByBoolVars)) ≠ 0
    rw [Polynomial.derivative_map, eval_at_root_map_inl]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZSpec hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    have hUnit : IsUnit (evaluationHom2 c' x (embedInterval 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hUnit2 := hUnit
    change IsUnit (evaluationHom2 c' x (commonDenominator6 _ _ _)) at hUnit2
    rw [eval_params_and_vars_mul_pow, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at hUnit2
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hUnit2
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * evalCoeffPoly c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hWitness : ∀ f, evaluationHom2 c' (x ∘ Sum.inl) 𝓜.dl * v f = evalCoeffPoly c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : evalCoeffPoly c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← eval_at_root_map_inl]; exact hW
    have hZ' : Z = (κ f).expTower 𝓜 v u := funext fun i => hUnit.mul_left_cancel ((hZSpec i).trans
      (eval_stage_factor 𝓜 hWitness u hx (κ f) (by omega) (exponent_natAbs_le κ f) i))
    have hβ' : β = (κ f).evalFrameMonomial 𝓜 l D v u := hUnit.mul_left_cancel (hβ.trans
      (eval_stage_polynomial 𝓜 hWitness u hx (κ f) (by omega) (stageIndex_N_le_max κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hWitness
  · intro F _ c t ϑ v u hdl hW hWitness x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl * v f = evalCoeffPoly c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hWitness
    have hD : evaluationHom2 c x (embedInterval 𝓜 κ l D).D ≠ 0 := by
      show evaluationHom2 c x (commonDenominator6 _ _ _) ≠ 0
      rw [eval_params_and_vars_mul_pow, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show evalCoeffPoly c x ϑ (𝓜.W.map extendByBoolVars) = 0
      rw [eval_at_root_map_inl]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact eval_stage_factor 𝓜 hv' u hx (κ f) (by omega) (exponent_natAbs_le κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact eval_stage_polynomial 𝓜 hv' u hx (κ f) (by omega) (stageIndex_N_le_max κ f)

end ArithmeticCore.V.Vojta.TransferCertificate
