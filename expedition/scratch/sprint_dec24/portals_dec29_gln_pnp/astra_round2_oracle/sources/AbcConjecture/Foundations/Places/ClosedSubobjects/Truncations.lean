module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Defs
import AbcConjecture.Foundations.Places.TruncationLimits.InfimaAndSuprema

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem o_mem_C : T.o.pow ι ∈ T.C ι := T.L_le ι (T.o_mem ι)
theorem le_of_le_window (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.win φ S') : S ≤ S' :=
  WindowLimits.le_of_forall_le_window hS hS' h
theorem uniformizerPow_zero (hS : S ∈ T.C ι) : T.pw 0 S = S :=
  WindowLimits.eq_of_window (T.power_mem_aux 0 S hS) hS fun φ => by
    rw [WindowLimits.window_piPow_eq 0 φ hS, WindowLimits.pow_zero_of_mem_L (WindowLimits.window_mem₂ _ hS), sub_zero]
theorem uniformizerPow_add (s t : ℝ) (hS : S ∈ T.C ι) : T.pw (s + t) S = T.pw s (T.pw t S) :=
  WindowLimits.eq_of_window (T.power_mem_aux _ S hS) (T.power_mem_aux s _ (T.power_mem_aux t S hS)) fun φ => by
    rw [WindowLimits.window_piPow_eq _ φ hS, WindowLimits.window_piPow_eq s φ (T.power_mem_aux t S hS), WindowLimits.window_piPow_eq t _ hS,
      WindowLimits.pow_add_of_mem_L s t (WindowLimits.window_mem₂ _ hS), sub_sub]
private theorem uniformizerPow_neg_uniformizerPow (t : ℝ) (hS : S ∈ T.C ι) : T.pw (-t) (T.pw t S) = S := by
  rw [← uniformizerPow_add _ _ hS, neg_add_cancel, uniformizerPow_zero hS]
private theorem piPow_piPow_neg (t : ℝ) (hS : S ∈ T.C ι) : T.pw t (T.pw (-t) S) = S := by
  rw [← uniformizerPow_add _ _ hS, add_neg_cancel, uniformizerPow_zero hS]
private theorem uniformizerPow_le_uniformizerPow (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.pw t S ≤ T.pw t S' :=
  le_of_le_window (T.power_mem_aux t S hS) (T.power_mem_aux t S' hS') fun n => (WindowLimits.self_le_window n _).trans <| by
    rw [WindowLimits.window_piPow_eq t _ hS, WindowLimits.window_piPow_eq t _ hS']
    exact WindowLimits.pow_mono_of_mem_L t (WindowLimits.window_mem₂ _ hS) (WindowLimits.window_mem₂ _ hS') (WindowLimits.window_mono₂ _ h)
theorem uniformizerPow_le_uniformizerPow_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.pw t S ≤ T.pw t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, uniformizerPow_le_uniformizerPow t hS hS'⟩
  simpa only [uniformizerPow_neg_uniformizerPow t hS, uniformizerPow_neg_uniformizerPow t hS'] using uniformizerPow_le_uniformizerPow (-t) (T.power_mem_aux t S hS) (T.power_mem_aux t S' hS') h
private theorem piPow_le_iff_le_piPow_neg (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.pw t S ≤ S' ↔ S ≤ T.pw (-t) S' := by
  rw [← uniformizerPow_le_uniformizerPow_iff t hS (T.power_mem_aux _ S' hS'), piPow_piPow_neg t hS']
private theorem le_uniformizerPow_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.pw t S' ↔ T.pw (-t) S ≤ S' := by
  rw [← uniformizerPow_le_uniformizerPow_iff t (T.power_mem_aux _ S hS) hS', piPow_piPow_neg t hS]
theorem uniformizerPow_anti {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.pw t S ≤ T.pw s S := by
  rw [← sub_add_cancel t s, uniformizerPow_add _ _ hS]
  exact T.powUniformizerLe _ (sub_nonneg.2 h) _ (T.power_mem_aux s S hS)
theorem uniformizerPow_bot (t : ℝ) : T.pw t (⊥ : T.Sub ι) = ⊥ :=
  WindowLimits.eq_of_window (T.power_mem_aux t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [WindowLimits.window_piPow_eq t φ (T.bot_mem' ι), win, win, bot_sup_eq, bot_sup_eq, WindowLimits.piPow_piPow_o]
theorem uniformizerPow_sup (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.pw t (S ⊔ S') = T.pw t S ⊔ T.pw t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.power_mem_aux t S hS) (T.power_mem_aux t S' hS')
  exact le_antisymm
    ((piPow_le_iff_le_piPow_neg t hs ht).2 (sup_le ((piPow_le_iff_le_piPow_neg t hS ht).1 le_sup_left) ((piPow_le_iff_le_piPow_neg t hS' ht).1 le_sup_right)))
    (sup_le (uniformizerPow_le_uniformizerPow t hS hs le_sup_left) (uniformizerPow_le_uniformizerPow t hS' hs le_sup_right))
theorem uniformizerPow_inf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.pw t (S ⊓ S') = T.pw t S ⊓ T.pw t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.power_mem_aux t S hS) (T.power_mem_aux t S' hS')
  exact le_antisymm (le_inf (uniformizerPow_le_uniformizerPow t hs hS inf_le_left) (uniformizerPow_le_uniformizerPow t hs hS' inf_le_right))
    ((le_uniformizerPow_iff t ht hs).2 (le_inf ((le_uniformizerPow_iff t ht hS).1 inf_le_left) ((le_uniformizerPow_iff t ht hS').1 inf_le_right)))
theorem uniformizerPow_map (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.pw t (S.map g) = (T.pw t S).map g := by
  have hg := T.map_mem'' g S hS
  refine WindowLimits.eq_of_window (T.power_mem_aux t _ hg) (T.map_mem'' g _ (T.power_mem_aux t S hS)) fun φ => ?_
  rw [WindowLimits.window_piPow_eq t φ hg, WindowLimits.window_map₃, WindowLimits.pow_map_sup_of_mem_L t g (WindowLimits.window_mem₂ _ hS) (WindowLimits.pow_o_pow_mem_L _), WindowLimits.piPow_piPow_o,
    WindowLimits.window_map₃, WindowLimits.window_piPow_eq t φ hS]
theorem piPow_inf_comap (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.pw t (S ⊓ B.comap g) = T.pw t S ⊓ (T.pw t B).comap g := by
  have hs := T.inf_comap g S hS B hB
  have ht := T.inf_comap g _ (T.power_mem_aux t S hS) _ (T.power_mem_aux t B hB)
  refine le_antisymm (le_inf (uniformizerPow_le_uniformizerPow t hs hS inf_le_left) (PP.Sub.map_le_iff.1 ?_))
    ((le_uniformizerPow_iff t ht hs).2 (le_inf ((le_uniformizerPow_iff t ht hS).1 inf_le_left) (PP.Sub.map_le_iff.1 ?_)))
  · rw [← uniformizerPow_map t g hs]
    exact uniformizerPow_le_uniformizerPow t (T.map_mem'' g _ hs) hB (PP.Sub.map_le_iff.2 inf_le_right)
  · rw [← uniformizerPow_map _ g ht]
    exact (le_uniformizerPow_iff t (T.map_mem'' g _ ht) hB).1 (PP.Sub.map_le_iff.2 inf_le_right)
theorem piPow_oplus (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.pw t (S.oplus B) = (T.pw t S).oplus (T.pw t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.oplus Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← PP.Sub.map_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, PP.Sub.map_one]
  rw [e, e, uniformizerPow_sup t (T.map_mem'' _ S hS) (T.map_mem'' _ B hB), uniformizerPow_map t _ hS, uniformizerPow_map t _ hB]
private theorem finsetSup_mem {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem piPow_finsetSup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.pw t (s.sup A) = s.sup fun j => T.pw t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact uniformizerPow_bot t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, uniformizerPow_sup t (h j) (finsetSup_mem s h), ih]
private theorem pow_eq_sup (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (selectionMatrix₂ ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => PP.Sub.mem_comap_selectionMatrix.2 (PP.Sub.mem_pow.1 hx j))
    (PP.Sub.inf_comap_le _ _ (sum_selectionMatrix_unit ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (selectionMatrix₂ ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [PP.Sub.pow_unit] using PP.Sub.map_pow_le (selectionMatrix₂ ℤ fun _ : Unit => j).transpose n
theorem pow_mem {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [pow_eq_sup]
  exact finsetSup_mem _ fun _ => T.map_mem'' _ n h
theorem pow_mem_L {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := NormSys.pow_mem h
theorem uniformizerPow_pow (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.pw t (n.pow ι) = (T.pw t n).pow ι := by
  rw [pow_eq_sup, pow_eq_sup, piPow_finsetSup t _ fun _ => T.map_mem'' _ n h]
  simp only [uniformizerPow_map t _ h]
theorem pow_unit (n : T.Sub Unit) : n.pow Unit = n := PP.Sub.pow_unit n
theorem span_mem_C (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    PP.Sub.span v V ∈ T.C ι := finsetSup_mem _ fun i => T.map_mem'' _ _ (h i)
theorem piPow_span (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.pw t (PP.Sub.span v V) = PP.Sub.span v fun i => T.pw t (V i) :=
  (piPow_finsetSup t _ fun i => T.map_mem'' _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => uniformizerPow_map t _ (h i))
theorem uniformizerPow_mem_L (t : ℝ) (hS : S ∈ T.L ι) : T.pw t S ∈ T.L ι := WindowLimits.piPow_mem_finiteVolume t hS
private theorem tendsto_rel_window_window (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.win φ S) (T.win φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := WindowLimits.monotone_rel_window S S'
  rw [WindowLimits.rel_eq_iSup hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem rel_uniformizerPow_eq_rel (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.pw t S) (T.pw t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_rel_window_window (T.power_mem_aux t S hS) (T.power_mem_aux t S' hS'))
    (((tendsto_rel_window_window hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [WindowLimits.window_piPow_eq t φ hS, WindowLimits.window_piPow_eq t φ hS', WindowLimits.rel_piPow_of_finiteVolume t (WindowLimits.window_mem₂ _ hS) (WindowLimits.window_mem₂ _ hS'), sub_eq_add_neg]
  rfl
theorem vol_uniformizerPow (t : ℝ) (hS : S ∈ T.L ι) :
    T.toNormSys.vol (T.pw t S) = T.toNormSys.vol S - t * Fintype.card ι := by
  rw [WindowLimits.pow_eq_shift_neg t hS, NormSys.vol_shift, neg_mul, sub_eq_add_neg]
theorem mem_L_iff (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, WindowLimits.mem_L_of_rel hS⟩
theorem rel_o_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := WindowLimits.rel_o_ne_top hS
theorem tendsto_vol_window (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toNormSys.vol (T.win φ S)) atTop (𝓝 (T.toNormSys.vol S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.pw φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toNormSys.vol S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := NormSys.vol_sub_vol (N := T.toNormSys) ⟨_, WindowLimits.window_mem₂ φ (T.L_le ι hS)⟩ ⟨S, hS⟩
  rw [T.rel_of_le (WindowLimits.self_le_window φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toPreLen.rel_sup_left' _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_rel_window_of_closed (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.win φ S) (T.win φ S')) atTop (𝓝 (T.rel S S')) := tendsto_rel_window_window hS hS'
theorem idx_eq_vol (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.idx S S' = T.toNormSys.vol S - T.toNormSys.vol S' :=
  (NormSys.vol_sub_vol (N := T.toNormSys) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem idx_eq_of_le {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (fin' : T.rel S' D ≠ ∞) :
    T.idx S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at fin'
  rw [idx, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add fin'.1 fin'.2, inf_comm S' S]
  ring
theorem idx_add (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.idx S U = T.idx S S' + T.idx S' U := by
  have fin' : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.rel_triangle _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf]
    · rw [T.rel_inf]
      exact T.toPreLen.rel_mono_left inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, fin'⟩) (T.rel_triangle _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [idx_eq_of_le l₁ inf_le_right (fin S h₁) (fin U h₄), idx_eq_of_le l₁ l₂ (fin S h₁) fin',
    idx_eq_of_le l₂ inf_le_right fin' (fin U h₄)]
  ring
theorem exists_closed_inf_tendsto_rel_window {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.IsCInf (Set.range A) (T.closedInf (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.win φ (T.closedInf (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := WindowLimits.exists_isCInf hA anti
  rw [WindowLimits.cinf_eq_of_isCInf hS]
  exact ⟨hS, lim⟩
theorem exists_closedSup {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.IsCSup (Set.range A) (T.csup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.csup (Set.range A)) (T.win φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := WindowLimits.exists_isCSup hA mono hU le
  rw [WindowLimits.closedSup_eq hS]
  exact ⟨hS, lim⟩
end Closed

end AbcFoundations
