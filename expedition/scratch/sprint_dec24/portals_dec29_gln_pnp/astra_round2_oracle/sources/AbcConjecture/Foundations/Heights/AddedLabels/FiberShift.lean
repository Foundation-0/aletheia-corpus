module

public import AbcConjecture.Foundations.Heights.AddedLabels.Modulus

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

theorem le_sqrt_mul {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace Setup
variable {R : Regime} (S : Setup R) (q l₁ l₂ : ℕ → ℕ)
def Mod (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev ftS (v : Fin 3) (i : ℕ) : S.A.M.F := ft S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.rho i) v
variable {S q l₁ l₂} {c : ℝ}

theorem Mod.cube (h : S.Mod q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.tt i ^ 3 := by
  filter_upwards [h.2, S.lam_bounds] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem Mod.delta (h : S.Mod q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.rho i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.rho i ≤ 2 + 2 * c := by
  filter_upwards [h.cube, R.rho_bounds] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem Mod.mild (h : S.Mod q l₁ l₂ c) (v : Fin 3) : S.Mild 1 (S.ftS q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, PP.Word (stepsOn LeveledPartitionParty.Plus S.A.F (nm2 (q i) (l₁ i) (l₂ i))) Unit ((S.ftS q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.cube, S.tendsto_lam.eventually_gt_atTop 0, R.tt_ge c, R.tt_ge (2 * S.c₀), R.tt_ge 1] with
    i ⟨q3, _, hl, _⟩ hc l0 tc tc' t1
  obtain ⟨f, hD, w⟩ := roundedClippedLabel_step_finite (ρ := R.rho i) (l := S.lam i) S.hA (by exact_mod_cast l0.ne')
    (dependsOn_flv_names (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← formLabel_eq_label] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact intLab_rc _ _, hD.trans ?_⟩, w⟩
  have nr : HCone.nrm (fl S.A.toLeveledPartitionPartyModel (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.tt i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (nrm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [((norm_sq_and_inner_node_labels _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (mul_pow_le_pow tc t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.tt i ^ 2 + R.tt i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.tt i ^ 2 := by ring
    _ ≤ _ := mul_pow_le_pow tc' t1 (by norm_num)

theorem Mod.threeNodeFiber_pairLabel (h : S.Mod q l₁ l₂ c) : (fun i => dist (threeNodeFiber S.A (S.ftS q l₁ l₂ · i))
    (pairLabel S.A.toLeveledPartitionPartyModel (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendsto_lam.const_div_atTop c
    have h₂ := S.tendsto_lam.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendsto_lam.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨q3, odd, hl, hq⟩ ⟨r, hδ⟩ l0 small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (le_sqrt_mul l0 (by linarith [h.1]) hq (dist_threeNodeFiber_pairLabel S.hA q3 odd hl r hδ)).trans (by gcongr)

theorem Mod.three (h : S.Mod q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.Adm (y v)) {I : ℕ → Finset Name}
    (hI : ∀ i, Disjoint (I i) (nm2 (q i) (l₁ i) (l₂ i)))
    (wy : ∀ i v a, PP.Word (stepsOn LeveledPartitionParty.Plus S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.ResidueFiltrationFamily}
    (hw : ∀ v, S.Near (fun p => S.A.reduceFiltration p.2 (y v p.1)) (w v)) :
    S.Near (fun p => triP S.A p.2 fun v => w v p ⊞₂ fl (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => triP S.A p.2 (w · p) ⊞₂ pairLabel (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => mild_of_adm (hy v)
  have mf := fun v => (h.mild v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), threeNodeFiber S.A (fun v => y v i ⊞₂ S.ftS q l₁ l₂ v i) =
      threeNodeFiber S.A (y · i) ⊞₂ threeNodeFiber S.A (S.ftS q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 mf, eventually_all.2 fun v => (h.mild v).2] with i my mf wf
    exact threeNodeFiber_box (fun v => (my v).2.1) (fun v => (mf v).2.1) (hI i) (wy i) wf
  have h₁ := eventually_all.2 fun v => red_box_near (my v).weak (mf v).weak
  have h₂ := (threeNodeFiber_height_and_reduction le_rfl fun v => (my v).box (mf v)).2
  obtain ⟨ty, h₄⟩ := threeNodeFiber_height_and_reduction one_le_two my
  have tf := (threeNodeFiber_height_and_reduction one_le_two mf).1
  simp only [one_mul] at ty tf
  have h₃ := red_box_near ty tf
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFiltration p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (threeNodeFiber S.A (S.ftS q l₁ l₂ · p.1)) (pairLabel S.A.toLeveledPartitionPartyModel (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.mostP] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.const_littleO _).add (h.threeNodeFiber_pairLabel.comp_tendsto R.tendsto_fst_mostPrimes))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendsto_fst_mostPrimes.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨q3, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← redF_pairLabel]
  simp only [← reduction_formLabel]
  exact (three_chain p.2 add (fun v => (dist_roundedFormLabel_le (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end Setup

end AbcFoundations.Heights
