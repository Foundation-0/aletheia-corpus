module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.Join
import AbcConjecture.Foundations.Preliminaries.Real.Increments

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.Purity
open Closed
variable {T : Closed} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def terms (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.pw (-a) (T.o.pow ι)) ((fun b => T.pw (-b) (A b)) '' Set.Iic c)

theorem mem_upperBounds_terms {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (terms A a c) ↔ T.pw (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.pw (-b) (A b) ≤ U := by
  simp only [terms, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem piPow_o_mem_upperBounds_terms (hA : ∀ b, T.Pure (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.pw (-d) (T.o.pow ι) ∈ upperBounds (terms A a c) :=
  mem_upperBounds_terms.2 ⟨uniformizerPow_anti (neg_le_neg ha) o_mem_C, fun b hb =>
    ((uniformizerPow_le_uniformizerPow_iff _ (hA b).1 o_mem_C).2 (hA b).2.1).trans (uniformizerPow_anti (neg_le_neg (hb.trans hc)) o_mem_C)⟩

theorem exists_isLUB_terms (hA : ∀ b, T.Pure (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (terms A a c) N := by
  refine exists_isLUB ?_ (Set.mem_insert _ _) (uniformizerPow_mem_L _ (T.o_mem ι))
    (piPow_o_mem_upperBounds_terms hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [piPow_o_mem_closed _, T.power_mem_aux _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem join_mono (hN : ∀ c, IsLUB (terms A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem le_rel_join (hA : ∀ b, T.Pure (A b)) (hN : ∀ c, IsLUB (terms A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.rk (A y)) ≤ T.rel (N y) (N x) := by
  rw [← rel_uniformizerPow_of_pure (hA y) (sub_nonneg.2 h), ← rel_uniformizerPow_integers_of_pure (hA y) (sub_nonneg.2 h),
    ← rel_uniformizerPow_eq_rel (-y) (hA y).1 (piPow_o_mem_closed _), uniformizerPow_uniformizerPow_integers, show -y + (y - x) = -x by ring]
  exact (T.rel_mono_left ((mem_upperBounds_terms.1 (hN y).1).2 y le_rfl) _).trans
    (T.rel_anti_right _ ((hN x).2 (piPow_o_mem_upperBounds_terms hA hx le_rfl)))

theorem rel_join_le (hA : ∀ b, T.Pure (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (terms A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.rk (A x)) := by
  obtain ⟨h₁, h₂⟩ := mem_upperBounds_terms.1 (hN x).1
  have le : N y ≤ N x ⊔ T.pw (-y) (A x) := by
    refine (hN y).2 (mem_upperBounds_terms.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((uniformizerPow_le_uniformizerPow_iff _ (hA b).1 (hA x).1).2 (anti hbx)).trans (uniformizerPow_anti (neg_le_neg hb) (hA x).1))
  rw [← rel_uniformizerPow_of_pure (hA x) (sub_nonneg.2 h), ← rel_uniformizerPow_eq_rel (-y) (hA x).1 (T.power_mem_aux _ _ (hA x).1),
    ← uniformizerPow_add _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.rel_mono_left le _).trans ((T.rel_sup_left' _ _).trans_le (T.rel_anti_right _ (h₂ x le_rfl)))

theorem antitone_rk (hA : ∀ b, T.Pure (A b)) (anti : Antitone A) : Antitone fun b => T.rk (A b) :=
  fun x _ h => ell_mono (hA x).2.1 (anti h) zero_le_one

theorem vol_join (hA : ∀ b, T.Pure (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (terms A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toNormSys.vol (N c) = a * Fintype.card ι + ∫ b in a..c, T.rk (A b) := by
  have start : N a = T.pw (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (piPow_o_mem_upperBounds_terms hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := sub_eq_integral_of_increments (V := fun c => T.toNormSys.vol (N c)) (antitone_rk hA anti) hc
    fun x y hx h => by
      have h₁ := le_rel_join hA hN hx h
      have h₂ := rel_join_le hA anti hN h
      rw [rel_eq_ofReal_vol (hL y) (hL x) (join_mono hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (vol_mono (hL y) (hL x) (join_mono hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, vol_uniformizerPow _ (T.o_mem ι), NormSys.vol_o] at main
  linarith
end Window

theorem integral_step {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem exists_isLUB_halfLine (hA : ∀ b, T.Pure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rk (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.pw (-a) (T.o.pow ι)) (Set.range fun b => T.pw (-b) (A b))) M ∧
      T.toNormSys.vol M = ∫ b in Set.Ioi a, (T.rk (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_isLUB_terms hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, vol⟩ := exists_isLUB_of_tendsto (a := fun j : ℕ => N j) (fun j => hL j)
    ((join_mono hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [vol_join hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitone_rk hA anti).intervalIntegrable step.intervalIntegrable, integral_step ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, vol⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((mem_upperBounds_terms.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem exists_chainJoin (hA : ∀ b, T.Pure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.rk (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.IsCSup (Set.range fun b => T.pw (-b) (A b)) n ∧
      T.toNormSys.vol n = ∫ b, (T.rk (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM vol using fun k : ℕ => exists_isLUB_halfLine hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.pw (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have fall : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(uniformizerPow_anti (Nat.cast_le.2 h) o_mem_C).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, glb, vol'⟩ := exists_isGLB_of_tendsto hL fall (lim.congr fun k => (vol k).symm)
  refine ⟨n, hn, ⟨T.L_le ι hn, Set.forall_mem_range.2 fun b => glb.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => le_of_le_window (T.L_le ι hn) hB fun k => (glb.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, vol'⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end AbcFoundations.Purity
