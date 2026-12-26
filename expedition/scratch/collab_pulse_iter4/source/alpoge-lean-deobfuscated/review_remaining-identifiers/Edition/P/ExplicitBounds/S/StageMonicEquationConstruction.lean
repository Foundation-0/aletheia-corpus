/- Reading edition
Constructs monic equation data for finitely many stages by clearing denominators and
verifies the resulting evaluation formulas for tower coordinates and auxiliary factors.
-/

import P.ExplicitBounds.B.BoundedPeriodStagesAndWittReduction

noncomputable section

namespace ArithBounds.PeriodBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {γ Φ B : Type} {s : ℕ}

namespace ModelBounds

def extendVariables : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def sideVariable2 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def commonDenominator (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  extendVariables dl ^ a * (sideVariable2 false * sideVariable2 true) ^ (b + 1)

def clearDenominators5 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (extendVariables dl ^ (a - k) * sideVariable2 (!j) ^ (b + 1) * sideVariable2 j ^ ((b : ℤ) + 1 + z).toNat) * P

def liftedElement (𝓜 : Construction6.FrameSpecialization γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map extendVariables

def towerNumerator (𝓜 : Construction6.FrameSpecialization γ s Φ B) (a b : ℕ) (κ : TowerIndex Φ B s) :
    TowerConstants2 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => clearDenominators5 𝓜.dl a b 1 κ.side 0 (liftedElement 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => clearDenominators5 𝓜.dl a b 2 κ.side 0 (liftedElement 𝓜 g * liftedElement 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => clearDenominators5 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => clearDenominators5 𝓜.dl a b 1 κ.side (-κ.e i) (liftedElement 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    clearDenominators5 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (liftedElement 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def auxiliaryNumerator (𝓜 : Construction6.FrameSpecialization γ s Φ B) (l D a b : ℕ) (κ : TowerIndex Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  clearDenominators5 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (liftedElement 𝓜 (𝓜.twistedBlock κ.frame) ^ l * liftedElement 𝓜 κ.top ^ D)

def totalExponentBound {φ : Type} [Fintype φ] (κ : φ → TowerIndex Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def embedInterval (𝓜 : Construction6.FrameSpecialization γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → TowerIndex Φ B s)
    (l D : ℕ) : MonicEquationData γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ where
  D := commonDenominator 𝓜.dl (l + D + 2) (totalExponentBound κ)
  W := 𝓜.W.map extendVariables
  z f := towerNumerator 𝓜 (l + D + 2) (totalExponentBound κ) (κ f)
  β f := auxiliaryNumerator 𝓜 l D (l + D + 2) (totalExponentBound κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem stage_exponent_sum_le_total {φ : Type} [Fintype φ] (κ : φ → TowerIndex Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ totalExponentBound κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem nat_abs_exponent_le_total_bound {φ : Type} [Fintype φ] (κ : φ → TowerIndex Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ totalExponentBound κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (stage_exponent_sum_le_total κ f)

theorem order_le_total_bound {φ : Type} [Fintype φ] (κ : φ → TowerIndex Φ B s) (f : φ) :
    (κ f).N ≤ totalExponentBound κ :=
  (Nat.le_add_left _ _).trans (stage_exponent_sum_le_total κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem eval_extend_base_polynomial (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParamsAndVars c x (extendVariables q) = evalParamsAndVars c (x ∘ Sum.inl) q := by
  simp [evalParamsAndVars, extendVariables, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem eval_side_variable (j : Bool) : evalParamsAndVars c x (sideVariable2 j) = x (.inr j) := by
  simp [evalParamsAndVars, sideVariable2]

theorem eval_common_denominator2 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    evalParamsAndVars c x (commonDenominator dl a b) =
      evalParamsAndVars c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [commonDenominator, eval_extend_base_polynomial, eval_side_variable]

private theorem eval_at_root_mul2 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    evalAtRoot c x Θ (P * P') = evalAtRoot c x Θ P * evalAtRoot c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem eval_at_root_pow2 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    evalAtRoot c x Θ (P ^ n) = evalAtRoot c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem eval_map_extend_variables (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalAtRoot c x Θ (P.map extendVariables) = evalAtRoot c (x ∘ Sum.inl) Θ P := by
  rw [evalAtRoot, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (eval_extend_base_polynomial c x))

variable {c x Θ}

private theorem eval_coordinate_numerator (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : evalAtRoot c x Θ P = evalParamsAndVars c (x ∘ Sum.inl) dl ^ k * w) :
    evalAtRoot c x Θ (clearDenominators5 dl a b k j z P) =
      evalParamsAndVars c x (commonDenominator dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [clearDenominators5, eval_at_root_mul2, hP, evalAtRoot, Polynomial.eval₂_C, eval_common_denominator2]
  simp only [map_mul, map_pow, eval_extend_base_polynomial, eval_side_variable, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : Construction6.FrameSpecialization γ s Φ B) {v : Φ → S}
  (hWitness : ∀ f, evalParamsAndVars c (x ∘ Sum.inl) 𝓜.dl * v f =
    evalAtRoot c (x ∘ Sum.inl) Θ (𝓜.el f))
include hWitness

private theorem eval_extended_frame_element (g : Φ) :
    evalAtRoot c x Θ (liftedElement 𝓜 g) = evalParamsAndVars c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [liftedElement, eval_map_extend_variables, hWitness]

theorem eval_tower_numerator (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : TowerIndex Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstants2 Φ s) :
    evalAtRoot c x Θ (towerNumerator 𝓜 a b κ i) =
      evalParamsAndVars c x (commonDenominator 𝓜.dl a b) * κ.expTower 𝓜 v u i := by
  have hl := eval_extended_frame_element 𝓜 hWitness
  rcases i with (_ | g) | (_ | i) | i
  · exact (eval_coordinate_numerator u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [TowerIndex.expTower])
  · exact (eval_coordinate_numerator u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [eval_at_root_mul2, hl, hl]; ring)).trans
      (by simp [TowerIndex.expTower])
  · exact (eval_coordinate_numerator u hx _ _ _ 1 (by omega) (by omega)
      (by simp [evalAtRoot])).trans (by simp [TowerIndex.expTower])
  · exact eval_coordinate_numerator u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact eval_coordinate_numerator u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem eval_auxiliary_numerator (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : TowerIndex Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    evalAtRoot c x Θ (auxiliaryNumerator 𝓜 l D a b κ) =
      evalParamsAndVars c x (commonDenominator 𝓜.dl a b) * κ.evalFrameMonomial 𝓜 l D v u := by
  refine (eval_coordinate_numerator u hx _ _ _ (v (𝓜.twistedBlock κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [TowerIndex.evalFrameMonomial, zpow_neg, inv_pow])
  rw [eval_at_root_mul2, eval_at_root_pow2, eval_at_root_pow2,
    eval_extended_frame_element 𝓜 hWitness, eval_extended_frame_element 𝓜 hWitness]
  ring

end Eval

end ModelBounds

open ModelBounds in
theorem exists_stage_monic_equation_data (γ Φ B : Type) (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → TowerIndex Φ B s) (l D : ℕ) :
    ∃ 𝒜 : MonicEquationData γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ,
      (∀ I, satisfiesFrameIdentities 𝓜 I → 𝒜.hasSimpleRootsOffDenominator I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ) Q R,
        (κ f).CoordDual 𝓜 l D p n c Q R → 𝒜.wittEvaluationIdentity p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        evalParamsAndVars c t 𝓜.dl ≠ 0 → evalAtRoot c t ϑ 𝓜.W = 0 →
        (∀ f, evalParamsAndVars c t 𝓜.dl * v f = evalAtRoot c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        evalParamsAndVars c x 𝒜.D ≠ 0 ∧ evalAtRoot c x ϑ 𝒜.W = 0 ∧
          (∀ f i, evalAtRoot c x ϑ (𝒜.z f i) / evalParamsAndVars c x 𝒜.D =
            (κ f).expTower 𝓜 v u i) ∧
          ∀ f, evalAtRoot c x ϑ (𝒜.β f) / evalParamsAndVars c x 𝒜.D =
            (κ f).evalFrameMonomial 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨embedInterval 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : evalParamsAndVars c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change evalParamsAndVars c x (commonDenominator _ _ _) = 0
      rw [eval_common_denominator2, h, zero_pow (by omega), zero_mul]
    have hW' : evalAtRoot c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← eval_map_extend_variables]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (evalParamsAndVars c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        evalAtRoot c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change evalAtRoot c x Θ (Polynomial.derivative (𝓜.W.map extendVariables)) ≠ 0
    rw [Polynomial.derivative_map, eval_map_extend_variables]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZSpec hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    have hDenUnit : IsUnit (evalParamsAndVars c' x (embedInterval 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hDenUnit2 : IsUnit (evalParamsAndVars c' x (commonDenominator _ _ _)) := hDenUnit
    rw [eval_common_denominator2, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at hDenUnit2
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hDenUnit2
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * evalAtRoot c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hWitness : ∀ f, evalParamsAndVars c' (x ∘ Sum.inl) 𝓜.dl * v f =
        evalAtRoot c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).expTower 𝓜 v u := funext fun i => hDenUnit.mul_left_cancel <| (hZSpec i).trans <|
      eval_tower_numerator 𝓜 hWitness u hx (κ f) (by omega) (nat_abs_exponent_le_total_bound κ f) i
    have hβ' : β = (κ f).evalFrameMonomial 𝓜 l D v u := hDenUnit.mul_left_cancel <| hβ.trans <|
      eval_auxiliary_numerator 𝓜 hWitness u hx (κ f) (by omega) (order_le_total_bound κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← eval_map_extend_variables]) hWitness
  · intro F _ c t ϑ v u hdl hW hWitness x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, evalParamsAndVars c (x ∘ Sum.inl) 𝓜.dl * v f =
        evalAtRoot c (x ∘ Sum.inl) ϑ (𝓜.el f) := hWitness
    have hD : evalParamsAndVars c x (embedInterval 𝓜 κ l D).D ≠ 0 := by
      change evalParamsAndVars c x (commonDenominator _ _ _) ≠ 0
      rw [eval_common_denominator2, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change evalAtRoot c x ϑ (𝓜.W.map extendVariables) = 0
      rw [eval_map_extend_variables]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact eval_tower_numerator 𝓜 hv' u hx (κ f) (by omega) (nat_abs_exponent_le_total_bound κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact eval_auxiliary_numerator 𝓜 hv' u hx (κ f) (by omega) (order_le_total_bound κ f)

end ArithBounds.PeriodBounds

end
