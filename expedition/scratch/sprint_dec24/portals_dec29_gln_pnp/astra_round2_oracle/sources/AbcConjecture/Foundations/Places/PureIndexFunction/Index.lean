module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.BSub
open PP PP.Sub Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toPP.Sub ι} {n : T.toPP.Sub Unit}

theorem idx_self (X : T.toPP.Sub ι) : T.idx X X = 0 := sub_self _

theorem idx_of_le (h : X ≤ Y) : T.idx X Y = -(T.rel Y X).toReal := by
  rw [idx, T.rel_of_le h, ENNReal.toReal_zero, zero_sub]

theorem idx_of_ge (h : Y ≤ X) : T.idx X Y = (T.rel X Y).toReal := by
  rw [idx, T.rel_of_le h, ENNReal.toReal_zero, sub_zero]

theorem idx_mono (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.idx X S ≤ T.idx Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_mono_left h S)) (ENNReal.toReal_mono hX (T.rel_anti_right S h))

theorem rel_ne_top_trans {Z : T.toPP.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle X Y Z)

theorem rel_ne_top (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  rel_ne_top_trans (rel_o_ne_top hX) (T.fin Y hY).2

theorem o_mem_L : T.o ∈ T.L Unit := PP.Sub.pow_unit T.o ▸ T.o_mem Unit

theorem rk_nonneg (S : T.toPP.Sub ι) : 0 ≤ T.rk S := ENNReal.toReal_nonneg

theorem rk_mono (hS' : T.Pure S') (h : S ≤ S') : T.rk S ≤ T.rk S' :=
  ENNReal.toReal_mono (rel_ne_top hS'.1 (uniformizerPow_mem_L 1 (T.o_mem ι))) (T.rel_mono_left h _)

theorem sat_eq (hS : T.Pure S) : T.sat S = S :=
  le_antisymm (sat_le hS.1 hS le_rfl) (pure_sat hS.1 hS.2.1).2.1

theorem uniformizerPow_inf_uniformizerPow_integers (hS : T.Pure S) {r s : ℝ} (h : r ≤ s) : T.pw r S ⊓ T.pw s (T.o.pow ι) = T.pw s S := by
  have e : s = r + (s - r) := by ring
  rw [e, uniformizerPow_add _ _ hS.1, uniformizerPow_add _ _ o_mem_C, ← uniformizerPow_inf r hS.1 (T.power_mem_aux _ _ o_mem_C), hS.2.2 _ (sub_nonneg.2 h)]

theorem rel_uniformizerPow_uniformizerPow (hS : T.Pure S) (r s : ℝ) :
    T.rel (T.pw r S) (T.pw s S) = ENNReal.ofReal ((s - r) * T.rk S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.rel_uniformizerPow_eq_mul_rank (sub_nonneg.2 h), ← rel_uniformizerPow_eq_rel r hS.1 (T.power_mem_aux _ _ hS.1), ← uniformizerPow_add _ _ hS.1, ← e]
  · rw [T.rel_of_le (uniformizerPow_anti h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (rk_nonneg S))]

theorem rel_uniformizerPow_left (hS : T.Pure S) (r : ℝ) : T.rel (T.pw r S) S = ENNReal.ofReal (-r * T.rk S) := by
  simpa only [uniformizerPow_zero hS.1, zero_sub] using rel_uniformizerPow_uniformizerPow hS r 0

theorem rel_uniformizerPow_right (hS : T.Pure S) (r : ℝ) : T.rel S (T.pw r S) = ENNReal.ofReal (r * T.rk S) := by
  simpa only [uniformizerPow_zero hS.1, sub_zero] using rel_uniformizerPow_uniformizerPow hS 0 r

theorem index_uniformizerPow (hS : T.Pure S) (φ : ℝ) : T.idx (T.pw (-φ) S) S = φ * T.rk S := by
  rw [idx, rel_uniformizerPow_left, rel_uniformizerPow_right, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem rk_add_le {S'' : T.toPP.Sub ι} (hS : T.Pure S) (hS' : T.Pure S') (hS'' : T.Pure S'') (h : S ⊔ S' ≤ S'') :
    T.rk S + T.rk S' ≤ T.rk S'' + T.rk (S ⊓ S') := by
  have e := rk_sat_sup hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [sat_eq hS, sat_eq hS', sat_eq (hS.inf hS')] at e
  linarith [rk_mono hS'' (sat_le ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem rk_le_ker_add (t : Matrix κ ι ℤ) {B : T.toPP.Sub κ} (hS : T.Pure S) (hK : T.Pure (S ⊓ comap t ⊥))
    (hB : T.Pure B) (h : S.map t ≤ B) : T.rk S ≤ T.rk (S ⊓ comap t ⊥) + T.rk B := by
  have e := rk_sat_map t hS.1 hS.2.1
  rw [sat_eq hS, sat_eq hK] at e
  linarith [rk_mono hB (sat_le (T.map_mem'' t S hS.1) hB h)]

theorem rel_uniformizerPow_pow_ne_top (hS : T.Pure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.pw φ S) (n.pow ι) ≠ ∞ :=
  rel_ne_top (T.power_mem_aux φ S hS.1) (pow_mem_L hn)

theorem rel_cut_ne_top (hS : T.Pure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.pw φ S) (n.pow ι ⊓ T.pw φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf]
  exact rel_uniformizerPow_pow_ne_top hS hn φ

theorem rel_ne_top_of_le_uniformizerPow (hS : T.Pure S) {φ : ℝ} (h : X ≤ T.pw φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left h S).trans (rel_uniformizerPow_left hS φ).le)

theorem rel_self_cut_ne_top (hS : T.Pure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.pw φ S) ≠ ∞ :=
  rel_ne_top_trans ((rel_uniformizerPow_right hS φ).trans_ne ENNReal.ofReal_ne_top) (rel_cut_ne_top hS hn φ)

theorem idx_cut (hS : T.Pure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.idx (n.pow ι ⊓ T.pw (-φ) S) S =
    φ * T.rk S - (T.rel (T.pw (-φ) S) (n.pow ι)).toReal := by
  rw [idx_add (S' := T.pw (-φ) S) ((T.rel_of_le inf_le_right).trans_ne ENNReal.zero_ne_top)
    (rel_cut_ne_top hS hn _) (rel_ne_top_of_le_uniformizerPow hS le_rfl)
    ((rel_uniformizerPow_right hS _).trans_ne ENNReal.ofReal_ne_top), index_uniformizerPow hS, idx_of_le inf_le_right, inf_comm, T.rel_inf]
  ring

theorem idx_cut_le (hS : T.Pure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.idx (n.pow ι ⊓ T.pw (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (pow_mem_L hn)).1 ?_)
  have e := uniformizerPow_inf_uniformizerPow_integers hS (neg_nonpos.2 h)
  rw [uniformizerPow_zero o_mem_C, uniformizerPow_zero hS.1] at e
  calc T.rel (n.pow ι ⊓ T.pw (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.pw (-φ) S) (n.pow ι ⊓ T.pw (-φ) S ⊓ T.o.pow ι) :=
        T.rel_anti_right _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf _ _).trans_le (T.rel_mono_left inf_le_left _)

theorem cut_eq (hS : T.Pure S) {φ ψ : ℝ} (h : n ≤ T.pw (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.pw (-ψ) S = n.pow ι ⊓ T.pw (-φ) S := by
  have hn : n.pow ι ≤ T.pw (-φ) (T.o.pow ι) := by
    rw [uniformizerPow_pow _ (T.L_le _ o_mem_L)]
    exact pow_le_pow h
  rw [← uniformizerPow_inf_uniformizerPow_integers hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem nonneg_of_uniformizerPow_le {φ : ℝ} (h : T.pw φ T.o ≤ T.pw (-φ) T.o) : 0 ≤ φ := by
  have := (T.toNormSys.vol_strictMono Unit).monotone
    (show (⟨_, uniformizerPow_mem_L φ o_mem_L⟩ : T.L Unit) ≤ ⟨_, uniformizerPow_mem_L (-φ) o_mem_L⟩ from h)
  simp only [vol_uniformizerPow _ o_mem_L, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem rel_uniformizerPow_le_add (hS : T.Pure S) (hS' : T.Pure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.pw φ T.o ≤ n) : T.rel (T.pw (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.rk S' - T.rk S)) + T.rel (T.pw (-φ) S) (n.pow ι) := by
  have ho : T.pw φ (T.o.pow ι) ≤ n.pow ι := by
    rw [uniformizerPow_pow _ (T.L_le _ o_mem_L)]
    exact pow_le_pow hn
  refine (T.rel_triangle _ (T.pw (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.rel_sup_left _ _).le)
  have hw := hS'.rel_window_le_rank hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, win, ← rel_uniformizerPow_eq_rel (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.power_mem_aux _ _ o_mem_C)),
    uniformizerPow_sup _ hS.1 (T.power_mem_aux _ _ o_mem_C), ← uniformizerPow_add _ _ o_mem_C, show -φ + 2 * φ = φ by ring] at hw
  exact (T.rel_anti_right _ (sup_le_sup_left ho _)).trans hw

end AbcFoundations.BSub
