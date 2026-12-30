module

public import AbcConjecture.Foundations.Places.TruncationLimits.Basic

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.WindowLimits
open Closed
variable {T : Closed} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_tendsto_rel (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toPreLen.rel_mono_left (hX n) Y).trans (T.toPreLen.rel_anti_right _ (hY n))

theorem tendsto_rel_sup (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toPreLen.rel_sup_le _ _ _

theorem exists_lim_down (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem exists_lim_up (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem rel_window_ne_top (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.win φ S) (T.pw φ (T.o.pow ι)) ≠ ∞ :=
  NormSys.rel_ne_top (N := T.toNormSys) ⟨_, window_mem₂ φ hS⟩ ⟨_, pow_o_pow_mem_L φ⟩

theorem window_succ_sup_pow (n : ℕ) (S : T.Sub ι) : T.win (n + 1 : ℕ) S ⊔ T.pw n (T.o.pow ι) = T.win n S :=
  window_window₃ (Nat.cast_le.2 n.le_succ) S

theorem exists_window_limit_of_antitone (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.win n S ≤ T.win n (A k)) ∧ Tendsto (fun k => T.rel (T.win n (A k)) (T.win n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => exists_lim_down (A := fun k => T.win n (A k))
    (fun k => window_mem₂ n (hA k)) (fun k k' h => window_mono₂ n (anti h)) (rel_window_ne_top n (hA 0))
    fun k => T.toPreLen.rel_anti_right _ (pow_o_pow_le_window n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_tendsto_rel (tendsto_rel_sup (lim (n + 1)) _) (fun k => (le n k).trans (window_succ_sup_pow n _).ge) fun _ => le_rfl)
    (le_of_tendsto_rel (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (window_succ_sup_pow n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.win n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem exists_window_limit_of_monotone (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.win n (A k) ≤ T.win n S) ∧ Tendsto (fun k => T.rel (T.win n S) (T.win n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => exists_lim_up (A := fun k => T.win n (A k))
    (fun k => window_mem₂ n (hA k)) (fun k k' h => window_mono₂ n (mono h)) (rel_window_ne_top n hU)
    fun k => (T.toPreLen.rel_mono_left (window_mono₂ n (hAU k)) _).trans
      (T.toPreLen.rel_anti_right _ (pow_o_pow_le_window n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_tendsto_rel (lim n) (fun _ => le_rfl)
      fun k => (window_succ_sup_pow n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (le_of_tendsto_rel (tendsto_rel_sup (lim (n + 1)) _) (fun _ => le_rfl) fun k => (window_succ_sup_pow n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.win n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem cinf_eq_of_isCInf {s : Set (T.Sub ι)} (h : T.IsCInf s S) : T.closedInf s = S := by
  have ex : ∃ S, T.IsCInf s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [closedInf, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem closedSup_eq {s : Set (T.Sub ι)} (h : T.IsCSup s S) : T.csup s = S := by
  have ex : ∃ S, T.IsCSup s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [csup, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem exists_isCInf {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.IsCInf (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.win φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := exists_window_limit_of_antitone (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_forall_le_window hS (hA t) fun n => ?_,
    fun B hB le => le_of_forall_le_window hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (self_le_window n S).trans (((h n).1 ⌈t⌉₊).trans (window_mono₂ n (anti (Nat.le_ceil t))))
  · exact le_of_tendsto_rel (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (self_le_window n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toPreLen.rel_mono_left ((anti (Nat.floor_le ht)).trans (self_le_window _ _)) _).trans
      (T.toPreLen.rel_anti_right _ (window_anti₂ (Nat.le_ceil φ) S))

theorem exists_isCSup {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.IsCSup (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.win φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := exists_window_limit_of_monotone (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_forall_le_window (hA t) hS fun n => ?_,
    fun B hB le => le_of_forall_le_window hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (self_le_window n _)).trans ((h n).1 ⌈t⌉₊)
  · exact le_of_tendsto_rel (h n).2 (fun _ => self_le_window n S) fun k => window_mono₂ n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toPreLen.rel_mono_left (self_le_window _ S) _).trans (T.toPreLen.rel_anti_right _
      ((window_anti₂ (Nat.le_ceil φ) _).trans (window_mono₂ φ (mono (Nat.floor_le zero_le)))))

theorem rel_o_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (window_mem₂ 0 hS)).1 (T.toPreLen.rel_mono_left (self_le_window 0 S) _)

theorem mem_L_of_rel (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := exists_lim_down (A := fun n => T.win n S) (fun n => window_mem₂ n hS)
    (fun n n' hn => window_anti₂ (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (window_mem₂ (0 : ℕ) hS)).1, h⟩)
    fun n => (T.rel_triangle _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toPreLen.rel_anti_right _ (self_le_window n S)) _)
  rwa [le_antisymm (le_of_tendsto_rel lim (fun n => self_le_window n S) fun _ => le_rfl) (le_of_forall_le_window (T.L_le ι hB) hS le)]

end AbcFoundations.WindowLimits
