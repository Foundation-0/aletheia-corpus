module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Defs
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.StepIdentities
import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.HalfLevels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.FiltrationInterval
open HCone Fil
variable {L : Type*} [RkLat L] {a : ℝ} {k : ℝ≥0} {y u v : Fil L}

def midLev (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def restLev (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem midLev_mem (t : ℝ) : 0 ≤ midLev a k t ∧ midLev a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem restLev_add_midLev : restLev a k + midLev a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, restLev, midLev, id, min_def, max_def]
  split_ifs <;> linarith

theorem lev_id : Lev id := ⟨monotone_id, 1, fun t => by simp⟩

theorem lev_mid (a : ℝ) (k : ℝ≥0) : Lev (midLev a k) := by
  refine ⟨fun s t h => by unfold midLev; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (midLev_mem t).1]
  exact (midLev_mem t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem lev_rest (a : ℝ) (k : ℝ≥0) : Lev (restLev a k) := by
  refine ⟨fun s t h => by unfold restLev; gcongr, 1 + k, fun t => ?_⟩
  have sum : restLev a k t + midLev a k t = t := congrFun restLev_add_midLev t
  obtain ⟨h₀, h₁⟩ := midLev_mem (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem lipschitz_restLev (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (restLev a k) := by
  have lip := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at lip

def mid (a : ℝ) (k : ℝ≥0) (y : Fil L) : Fil L := comp (midLev a k) (lev_mid a k) y

def rest (a : ℝ) (k : ℝ≥0) (y : Fil L) : Fil L := comp (restLev a k) (lev_rest a k) y

theorem rest_box_mid (a : ℝ) (k : ℝ≥0) (y : Fil L) : rest a k y ⊞₂ mid a k y = y := by
  rw [rest, mid, comp_box_comp _ _ _ _ (restLev_add_midLev ▸ lev_id)]
  simpa only [restLev_add_midLev] using comp_id lev_id y

theorem mid_step (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact FilGeometry.comp_step_of_forall _ _ fun b => h₀.trans (midLev_mem b).1
  · refine FilGeometry.comp_step_of_iff _ _ fun b => ?_
    simp only [midLev, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact FilGeometry.comp_step_of_forall_lt _ _ fun b => (midLev_mem b).2.trans_lt (not_le.1 h₁)

theorem rest_step (c : ℝ) : (rest a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine FilGeometry.comp_step_of_iff _ _ fun b => ?_
    simp only [restLev, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine FilGeometry.comp_step_of_iff _ _ fun b => ?_
    simp only [restLev, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem smul_ind_step (T : L) (c : ℝ) : (k • ind T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [HCone.zero_smul, zero_step]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [smul_step hk, ind_step, div_le_iff₀ pos, zero_mul, one_mul]

theorem within_mid : (mid a k y).Within k where
  low c hc := by rw [mid_step, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [mid_step, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem within_rest {r : ℝ} (h : y.Within r) : (rest a k y).Within (r + k) where
  low c hc := by
    rw [rest_step]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [rest_step]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem within_addConst {r c s : ℝ} (h : y.Within r) (hc : |c| ≤ s) : (y.addConst c).Within (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem dist_rest_le (u v : Fil L) : dist (rest a k u) (rest a k v) ≤ dist u v := by
  simpa only [rest, NNReal.coe_one, one_mul] using
    (comp_lip (lev_rest a k) (lipschitz_restLev a k)).dist_le_mul u v

theorem dist_mid_sq {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • ind (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have lev : Lev fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump : k • ind (y.step j) = comp _ lev y := by
    ext c
    rw [smul_ind_step]
    split_ifs with c₀ c₁
    · exact (FilGeometry.comp_step_of_forall _ _ fun b => by split_ifs <;> linarith).symm
    · exact (FilGeometry.comp_step_of_iff _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (FilGeometry.comp_step_of_forall_lt _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump, mid, dist_comp_sq, ← JetTheory.TensorTripod.law_Ico y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := midLev_mem (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [midLev, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [midLev, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def OnChain (y u : Fil L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem onChain_mid : OnChain y (mid a k y) := fun c => by
  rw [mid_step]
  split_ifs <;> simp

theorem onChain_rest : OnChain y (rest a k y) := fun c => by
  rw [rest_step]
  split_ifs <;> simp

theorem OnChain.addConst (h : OnChain y u) (c : ℝ) : OnChain y (u.addConst c) := fun _ => h _

theorem OnChain.comono (h : OnChain y u) (h' : OnChain y v) : Comonotone u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem dist_clip_le {r : ℝ≥0} (h : v.Within r) (u : Fil L) : dist u (u.clip r) ≤ 2 * dist u v := by
  have short := (lipschitzWith_one_clip r).dist_le_mul u v
  rw [h.clip_eq_self, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.clip r) v]

end AbcFoundations.Heights.FiltrationInterval
