/- Reading edition
Combines a weighted derivation identity, dyadic scale estimates, and an inequality for
real parameters to bound the height of selected coordinates by an iterated slot degree
times basic arithmetic invariants.
-/

import P.SpecialSubvarieties.L.LocalChartTangentLiftsAndHeights
import P.MixedShimura.L.LocalToGlobalJacobianEstimates

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Height
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
open MixedShimura2.Special2 (ComplexSubfield ht logRootDiscriminant2 LaurentPoly)
open MixedShimura2.Special2.ResidueBox
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : ComplexSubfield} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {isGood : ValuationSubring ℂ → Prop} {t : ℝ}

theorem coordWeight_single_eq_pderiv {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    coordWeight z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [coordWeight, Pi.single_apply]

theorem survives (extendModuli : H.LinearFormsHeightBound (slotDegree 20)) (h : HasLocalProductExpansion X Y (Sum.elim κ x)) (hW : LaurentPoly k isGood t) : heightBound12 (relativeTangent (slotDegree 4 X) κ x) x isGood
    (2 * ht (Sum.elim κ x) / Y + slotDegree 20 Y * (logRootDiscriminant2 k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d hDim s y y' ha hρ hd hTranscNeZero hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.exists_compatible_local_charts .inl
  have hSlotDeg := (h.hundred_le_lam.slotDegree 4).mono h.le
  have one : 1 ≤ slotDegree 40 Y := le_trans (by norm_num) (hSlotDeg.slotDegree 40)
  have inj := injective_of_indep c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : relativeTangent (slotDegree 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.model_hom_ext_of_projection v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.model_hom_ext_of_projection (tangent_space_comp (tangent_space_antitone h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, mem_relative_tangent_iff.2 (e.symm ▸ tangent_space_antitone h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (realPeriodCoords z I' P s)
  have hElimComp : ∀ j, Sum.elim (z ∘ I') z ∘ extendIndex .inl (.inr j) = z ∘ extendIndex I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, hBProp, g⟩ := MixedShimura2.Special2.K.local_spec_transfer (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ tangentSpace3 (slotDegree 4 X) z := hz ▸ mem_relative_tangent_iff.1 (hd i)
      refine (tangent_eq_sum_free_coords c1.sep (fun j => m1 _ (rename6 (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * realPeriodCoords z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact hTranscNeZero (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs hWitness => by
      subst hz
      obtain ⟨Q, hBounded, hExistsFormula⟩ := hl v
      obtain ⟨I, hOneLeITwo, hAlphaLe, hOneLeSecond⟩ := exists_minor_log_bound ha v hDim x d s hTranscNeZero hs hWitness (fun j hj e => (hBounded j hj e).1) hExistsFormula
      refine ⟨fun j => .inr (I j), fun j => hDim (I j), hAlphaLe, fun j => hBounded _ (hOneLeITwo j), le_trans (le_of_eq ?_) hOneLeSecond⟩
      refine (sum_option_weighted_eq n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (iSup_pair_eq_max _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (iSup_pair_eq_max _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := extendModuli _ _ (fun j => rename (extendIndex .inl (.inr j)) (P j)) Y hSlotDeg (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.pairSub cd) (.pairSub hc)) h.hundred_le_lam) h.le)
    (fun j => rename6 ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, hElimComp, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (extendIndex .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ extendIndex I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← coordWeight_single_eq_pderiv, derivative_rename_option, hElimComp]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (derivative_rename_option (V s) _ _ _).trans (by
        simp only [hElimComp, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, realPeriodCoords]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (indep_congr (indep_mono2 c1.ind (GrowthBounds.tower_mono_height (by norm_num) Y)) fun _ => rfl) A B A1 hBProp
  have d0 := one_le_field_finrank (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [sum_option_weighted_eq] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, ht_sum_elim, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (ht_comp_injective_le z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact ht_comp_injective_le κ (injective_of_indep c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (logRootDiscriminant2 k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [boundedNormalizedHeight, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem four_mul_tower_mul_tower_le {K X : ℕ} (h : ScaleAtLeast65536 X) : 4 * slotDegree K X * slotDegree 16 X ≤ slotDegree (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .discriminant_estimates_le_bound (.pairSub (GrowthBounds.tower_mono_height (Nat.le_add_right K 16) X)))
    (.pairSub (GrowthBounds.tower_mono_height (Nat.le_add_left 16 K) X)) (h.slotDegree _)).trans_eq ?_
  rw [GrowthBounds.tower_comp]; congr 1; omega
theorem nested_tower_expression_le {K X P c n : ℕ} (h : ScaleAtLeast65536 X) (h2 : X ≤ slotDegree ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * slotDegree K X * (slotDegree 20 (slotDegree (4 + (K + 26)) X) + 2 + X) ≤ slotDegree ((K + 99) * (2 ^ n + 1)) P := by
  have hTowerBound := (GrowthBounds.tower_mono_height (show K ≤ 4 + (K + 26) by omega) X).trans (GrowthBounds.exponent_le_slotDegree 20 _)
  have hTowerTrans := (GrowthBounds.exponent_le_slotDegree K X).trans hTowerBound
  refine (Le.add (j := 3) .discriminant_estimates_le_bound (Le.mul (j := 2) (Le.mul (j := 1) .discriminant_estimates_le_bound (.pairSub hTowerBound)) (Le.add (j := 1)
    (Le.add (j := 0) (.pairSub le_rfl) .discriminant_estimates_le_bound) (.pairSub hTowerTrans))) ((h.slotDegree _).slotDegree 20)).trans ?_
  rw [GrowthBounds.tower_comp, GrowthBounds.tower_comp]
  refine (GrowthBounds.tower_mono_base _ h2).trans ?_
  rw [GrowthBounds.tower_comp, mul_add (K + 99), mul_one, add_comm]
  exact GrowthBounds.tower_mono_height (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem height_le_of_absorption2 {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (hStep16 : 1 ≤ d) (hcNonneg2 : 0 ≤ c) (hhNonneg3 : 0 ≤ h) (hzNonneg5 : 0 ≤ z)
    (hK6 : 0 ≤ k) (x0 : 0 ≤ X) (hYPos8 : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hYPos8 two_pos]
    linarith [mul_le_mul_of_nonneg_left a hK6, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg hcNonneg2 p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 hK6]

theorem height_comp_le_of_tangent_injective (extendModuli : H.LinearFormsHeightBound (slotDegree 20)) (hW : LaurentPoly k isGood t) {indexType4 : Type} [Fintype indexType4] (e : indexType4 → ν) {P n K : ℕ} (hP : ScaleAtLeast65536 P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (hnLeP : n ≤ P) (inj : ∀ v ∈ tangentSpace3 P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → HasLocalProductExpansion X Y (Sum.elim κ x) → heightBound12 (relativeTangent (slotDegree 4 X) κ x) x isGood B →
      ht κ + (logRootDiscriminant2 k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ slotDegree K X * B) :
    ht (x ∘ e) ≤ slotDegree ((K + 99) * (2 ^ n + 1)) P * (ht κ + (logRootDiscriminant2 k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := intStep (Sum.elim κ x) (K + 26) hP (m.trans hnLeP)
  obtain ⟨p1, p2, -⟩ := valuation_bound_nonneg_and_finrank_pos k hW
  have hStep16 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v hWitness => inj v (tangent_space_antitone (h1.trans (GrowthBounds.exponent_le_slotDegree _ _)) hWitness)
  rw [Sum.elim_comp_map, ht_sum_elim (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (four_mul_tower_mul_tower_le (K := K) s.hundred_le_lam)
  have hCastLe := (Nat.cast_le (α := ℝ)).2 (nested_tower_expression_le s.hundred_le_lam h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 hCastLe
  exact (height_le_of_absorption2 p1 p2 hStep16 (hPos12 κ) (hPos12 _) (hPos12 _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.hundred_le_lam.slotDegree _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.hundred_le_lam.slotDegree _).slotDegree 20))) n1 a (h X _ _ h1 s (survives extendModuli s hW))).trans (mul_le_mul_of_nonneg_right hCastLe (by linarith [hPos12 κ]))

end ZilberPink3.matrixTracedHeight
