/- Reading edition
Constructs a period representation for finitely many towers by adjoining two variables and
clearing a common denominator from all coordinates and scaling factors.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.Core (ImportedModel)

namespace TowerPeriodRepresentation
variable {γ Φ B : Type} {s : ℕ}

abbrev includeBaseVars : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def extendByBoolVars : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (includeBaseVars (γ := γ) (s := s))).toRingHom

def boolVar (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def commonDenominator6 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  extendByBoolVars dl ^ a * (boolVar false * boolVar true) ^ (b + 1)

def clearedLaurentTerm (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (extendByBoolVars dl ^ (a - k) * boolVar (!j) ^ (b + 1) * boolVar j ^ ((b : ℤ) + 1 + z).toNat) * P

def scaledValuePolynomial (𝓜 : ImportedModel γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map extendByBoolVars

def stagePoly (𝓜 : ImportedModel γ s Φ B) (a b : ℕ) (κ : FrameExponentData Φ B s) :
    TowerConstants2 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => clearedLaurentTerm 𝓜.dl a b 1 κ.side 0 (scaledValuePolynomial 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => clearedLaurentTerm 𝓜.dl a b 2 κ.side 0 (scaledValuePolynomial 𝓜 g * scaledValuePolynomial 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => clearedLaurentTerm 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => clearedLaurentTerm 𝓜.dl a b 1 κ.side (-κ.e i) (scaledValuePolynomial 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => clearedLaurentTerm 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (scaledValuePolynomial 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def stagePolynomial2 (𝓜 : ImportedModel γ s Φ B) (l D a b : ℕ) (κ : FrameExponentData Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  clearedLaurentTerm 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (scaledValuePolynomial 𝓜 (𝓜.twistedBlock κ.frame) ^ l * scaledValuePolynomial 𝓜 κ.top ^ D)

def stageSize {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def embedInterval (𝓜 : ImportedModel γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s) (l D : ℕ) :
    PeriodRepresentation γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ where
  D := commonDenominator6 𝓜.dl (l + D + 2) (stageSize κ)
  W := 𝓜.W.map extendByBoolVars
  z f := stagePoly 𝓜 (l + D + 2) (stageSize κ) (κ f)
  β f := stagePolynomial2 𝓜 l D (l + D + 2) (stageSize κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem exponent_natAbs_le {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ stageSize κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ stageSize κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem stageIndex_N_le_max {φ : Type} [Fintype φ] (κ : φ → FrameExponentData Φ B s) (f : φ) : (κ f).N ≤ stageSize κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem eval_extend_base_polynomial2 (q : MvPolynomial (γ ⊕ Fin s) ℤ) : evaluationHom2 c x (extendByBoolVars q) = evaluationHom2 c (x ∘ Sum.inl) q := by
  simp [evaluationHom2, extendByBoolVars, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem eval_side_variable2 (j : Bool) : evaluationHom2 c x (boolVar j) = x (.inr j) := by
  simp [evaluationHom2, boolVar]

theorem eval_params_and_vars_mul_pow (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    evaluationHom2 c x (commonDenominator6 dl a b) = evaluationHom2 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [commonDenominator6, eval_extend_base_polynomial2, eval_side_variable2]

theorem eval_coeff_poly_mul (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    evalCoeffPoly c x Θ (P * P') = evalCoeffPoly c x Θ P * evalCoeffPoly c x Θ P' := by
  simp [evalCoeffPoly]

theorem eval_coeff_poly_pow (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    evalCoeffPoly c x Θ (P ^ n) = evalCoeffPoly c x Θ P ^ n := by
  rw [evalCoeffPoly, evalCoeffPoly, Polynomial.eval₂_pow]

theorem eval_at_root_map_inl (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly c x Θ (P.map extendByBoolVars) = evalCoeffPoly c (x ∘ Sum.inl) Θ P := by
  rw [evalCoeffPoly, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (eval_extend_base_polynomial2 c x)

variable {c x Θ}

theorem eval_coeff_poly_cleared_laurent_term (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : evalCoeffPoly c x Θ P = evaluationHom2 c (x ∘ Sum.inl) dl ^ k * w) :
    evalCoeffPoly c x Θ (clearedLaurentTerm dl a b k j z P) = evaluationHom2 c x (commonDenominator6 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [clearedLaurentTerm, eval_coeff_poly_mul, hP, evalCoeffPoly, Polynomial.eval₂_C, eval_params_and_vars_mul_pow]
  simp only [map_mul, map_pow, eval_extend_base_polynomial2, eval_side_variable2, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : ImportedModel γ s Φ B) {v : Φ → S}
  (hWitness : ∀ f, evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl * v f = evalCoeffPoly c (x ∘ Sum.inl) Θ (𝓜.el f))
include hWitness

theorem eval_extended_element_poly (g : Φ) : evalCoeffPoly c x Θ (scaledValuePolynomial 𝓜 g) = evaluationHom2 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [scaledValuePolynomial, eval_at_root_map_inl, hWitness]

theorem eval_stage_factor (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : FrameExponentData Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstants2 Φ s) :
    evalCoeffPoly c x Θ (stagePoly 𝓜 a b κ i) = evaluationHom2 c x (commonDenominator6 𝓜.dl a b) * κ.expTower 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (eval_coeff_poly_cleared_laurent_term u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eval_extended_element_poly 𝓜 hWitness, pow_one])).trans ?_
    simp [FrameExponentData.expTower]
  · refine (eval_coeff_poly_cleared_laurent_term u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eval_coeff_poly_mul, eval_extended_element_poly 𝓜 hWitness, eval_extended_element_poly 𝓜 hWitness]; ring)).trans ?_
    simp [FrameExponentData.expTower]
  · refine (eval_coeff_poly_cleared_laurent_term u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [evalCoeffPoly])).trans ?_
    simp [FrameExponentData.expTower]
  · have := hb i
    refine (eval_coeff_poly_cleared_laurent_term u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [eval_extended_element_poly 𝓜 hWitness, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (eval_coeff_poly_cleared_laurent_term u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [eval_extended_element_poly 𝓜 hWitness, pow_one])).trans ?_
    rfl

theorem eval_stage_polynomial (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : FrameExponentData Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    evalCoeffPoly c x Θ (stagePolynomial2 𝓜 l D a b κ) = evaluationHom2 c x (commonDenominator6 𝓜.dl a b) * κ.evalFrameMonomial 𝓜 l D v u := by
  refine (eval_coeff_poly_cleared_laurent_term u hx 𝓜.dl κ.side _ (v (𝓜.twistedBlock κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [eval_coeff_poly_mul, eval_coeff_poly_pow, eval_coeff_poly_pow, eval_extended_element_poly 𝓜 hWitness, eval_extended_element_poly 𝓜 hWitness]; ring)).trans ?_
  simp [FrameExponentData.evalFrameMonomial, zpow_neg, inv_pow]

end Eval
end TowerPeriodRepresentation

open TowerPeriodRepresentation in
theorem exists_tower_period_representation : Auxiliary11 := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨embedInterval 𝓜 κ l D, ?_, ?_, ?_⟩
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

end ArithmeticCore.V.AuxiliaryTower
