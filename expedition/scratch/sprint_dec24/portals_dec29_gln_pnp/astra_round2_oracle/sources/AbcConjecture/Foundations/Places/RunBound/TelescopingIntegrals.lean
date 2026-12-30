module

public import AbcConjecture.Foundations.Places.RunBound.ColumnSpans

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace RunBound
open PP PP.Sub

theorem integral_le_of_telescope {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (g0 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => g0 a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def stepSpanAtHeight (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  span (intCastMatrix₂ K v) fun i => (y i).step (a - β i)

theorem joinDegreeIntegrand_eq (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    joinDegreeIntegrand v y β a = FiniteLengthSystem.lg (stepSpanAtHeight v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [joinDegreeIntegrand, colSpan_eq_span, stepSpanAtHeight]

theorem antitone_stepSpanAtHeight (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (stepSpanAtHeight v y β) :=
  fun _ _ h => span_mono _ fun i => (y i).anti (sub_le_sub_right h _)

theorem column_step_le_slab (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).col (fun j => (v j i : K)) ≤ stepSpanAtHeight v y β a :=
  col_le_span (intCastMatrix₂ K v) (fun i => (y i).step (a - β i)) i

theorem share_le [DecidableEq ρ] (hm : M.mass = 1) {v : Matrix ρ κ ℤ} (hv : HasUnits v) {y : κ → M.F}
    {β sh : κ → ℝ} (hsh : ∀ β', jd v y β + ∑ i, sh i * (β' i - β i) ≤ jd v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (g0 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).col (fun j => (v j k : K)) ≤ stepSpanAtHeight v y β a)
    (h₂ : ∀ a, c < a → FiniteLengthSystem.lg (M := M) (stepSpanAtHeight v y β a ⊔ ((y k).step (a - δ - β k)).col fun j => (v j k : K)) -
      FiniteLengthSystem.lg (stepSpanAtHeight v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, stepSpanAtHeight v y β' a ≤ stepSpanAtHeight v y β a ⊔ ((y k).step (a - δ - β k)).col fun j => (v j k : K) :=
    fun a => span_le fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (column_step_le_slab v y β a i).trans le_sup_left
  have hint := integrable_joinDegreeIntegrand hm hv y
  have key := integral_le_of_telescope ((hint β').sub (hint β)) hg g0 hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := hsh β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, jd, jd] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := FiniteLengthSystem.length_mono₂ ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, joinDegreeIntegrand_eq]
    linarith
  · have := FiniteLengthSystem.length_mono₂ (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, joinDegreeIntegrand_eq]
    linarith

structure IsRun [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = span 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ col (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def columnFiltrations (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def heights (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem hasUnits_fromCols [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    HasUnits (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem cast_one_col [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace IsRun
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : IsRun y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hϑ : 0 < ϑ)
include h

theorem le_succ (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.le_succ ⟨k, hk⟩)

theorem col_le (i : Fin n) : col (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_shares (hm : M.mass = 1) :
    ∑ k, Sum.elim (fun j => FiniteLengthSystem.lg ((y j).step (b j)))
      (fun i : Fin n => FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i)),
    Finset.sum_range_sub (fun i => FiniteLengthSystem.lg (S i)), h.zero, h.last, length_span_one, FiniteLengthSystem.length_top_eq, hm]
  ring

include hξ hϑ

theorem le_stepSpanAtHeight {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ stepSpanAtHeight (Matrix.fromCols 1 v) (columnFiltrations n y ξ) (heights n b ξ ϑ) a := by
  have hξ' : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine span_le fun j => le_trans ?_ (column_step_le_slab _ _ _ a (.inl j))
    rw [cast_one_col]
    refine col_mono _ ?_
    simp only [columnFiltrations, heights, Sum.elim_inl, Fil.smul_step hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ hξ']
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (column_step_le_slab _ _ _ a (.inr ⟨k, hk⟩)))
    refine col_mono _ ?_
    simp only [columnFiltrations, heights, Sum.elim_inr, Fil.zero_step]
    rw [ite_eq_left (by linarith)]

variable (hm : M.mass = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hsh : ∀ β', jd (Matrix.fromCols 1 v) (columnFiltrations n y ξ) (heights n b ξ ϑ) + ∑ i, sh i * (β' i - heights n b ξ ϑ i) ≤
    jd (Matrix.fromCols 1 v) (columnFiltrations n y ξ) β')
include hm hsh

theorem share_inr (i : Fin n) : sh (.inr i) ≤ FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i) := by
  have hC : 0 ≤ FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i) := sub_nonneg.2 (FiniteLengthSystem.length_mono₂ (h.le_succ i))
  set C := FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i) with hCdef
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' haa => by
    by_cases h' : a' ≤ c
    · simp [h', haa.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := share_le hm (hasUnits_fromCols v) hsh (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) hϑ (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (col_mono _ le_top).trans ((h.col_le i).trans (h.le_stepSpanAtHeight hξ hϑ i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [columnFiltrations, Sum.elim_inr, Fil.zero_step, show heights n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (length_sup_sub_length_le (h.le_stepSpanAtHeight hξ hϑ i.2.le (by linarith)) _).trans ?_
      rw [hCdef, h.succ i]
      exact le_rfl
    · rw [col, PP.Sub.map_bot, sup_bot_eq, sub_self]

theorem share_inl (j : ρ) : sh (.inl j) ≤ FiniteLengthSystem.lg ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have hξ' : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (columnFiltrations n y ξ (.inl j)).step (a - heights n b ξ ϑ (.inl j)) :=
    fun _ _ haa => (columnFiltrations n y ξ (.inl j)).anti (sub_le_sub_right haa _)
  have key := share_le hm (hasUnits_fromCols v) hsh (.inl j)
    (g := fun a => FiniteLengthSystem.lg ((columnFiltrations n y ξ (.inl j)).step (a - heights n b ξ ϑ (.inl j))))
    (fun _ _ haa => FiniteLengthSystem.length_mono₂ (hanti haa)) (fun _ => FiniteLengthSystem.length_nonneg₃ _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.le_stepSpanAtHeight hξ hϑ le_rfl ha))
    fun a _ => length_sup_column_sub_le _ (hanti (sub_le_self a zero_le_one)) (column_step_le_slab _ _ _ a _)
  simp only [columnFiltrations, heights, Sum.elim_inl, Fil.smul_step hξ] at key
  convert key using 3
  field_simp
  ring
end IsRun

theorem tendsto_length_step (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => FiniteLengthSystem.lg (y.step (b - c / Real.exp t))) atTop (𝓝 (FiniteLengthSystem.lg (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ RkLat.tendsto_val_iInf hanti

end RunBound
end AbcFoundations
