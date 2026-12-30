module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Defs
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.WindowLimits
open Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem pow_eq_shift_neg (t : ℝ) (hS : S ∈ T.L ι) : T.pw t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.power_eq_shift t ⟨S, hS⟩

theorem piPow_mem_finiteVolume (t : ℝ) (hS : S ∈ T.L ι) : T.pw t S ∈ T.L ι := by
  rw [pow_eq_shift_neg t hS]
  exact Subtype.prop _

theorem pow_add_of_mem_L (s t : ℝ) (hS : S ∈ T.L ι) : T.pw (s + t) S = T.pw s (T.pw t S) := by
  rw [pow_eq_shift_neg _ hS, pow_eq_shift_neg t hS, T.power_eq_shift, neg_add, T.shift_add]

theorem pow_zero_of_mem_L (hS : S ∈ T.L ι) : T.pw 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [pow_eq_shift_neg _ hS, neg_zero, h]

theorem pow_mono_of_mem_L (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.pw t S ≤ T.pw t S' := by
  rw [pow_eq_shift_neg t hS, pow_eq_shift_neg t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem rel_piPow_of_finiteVolume (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.pw t S) (T.pw t S') = T.rel S S' := by
  rw [pow_eq_shift_neg t hS, pow_eq_shift_neg t hS', T.shift_rel]

theorem pow_map_sup_of_mem_L (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.pw t (S.map g ⊔ B) = (T.pw t S).map g ⊔ T.pw t B := by
  rw [pow_eq_shift_neg t (T.map_sup_mem g S hS B hB), pow_eq_shift_neg t hS, pow_eq_shift_neg t hB]
  exact T.shift_map (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem pow_o_pow_mem_L (φ : ℝ) : T.pw φ (T.o.pow ι) ∈ T.L ι := piPow_mem_finiteVolume φ (T.o_mem ι)

theorem piPow_piPow_o (t φ : ℝ) : T.pw t (T.pw (φ - t) (T.o.pow ι)) = T.pw φ (T.o.pow ι) := by
  rw [← pow_add_of_mem_L _ _ (T.o_mem ι), add_sub_cancel]

theorem pow_o_pow_anti {φ φ' : ℝ} (h : φ ≤ φ') : T.pw φ' (T.o.pow ι) ≤ T.pw φ (T.o.pow ι) := by
  rw [← piPow_piPow_o (φ' - φ) φ', sub_sub_cancel]
  exact T.powUniformizerLe _ (sub_nonneg.2 h) _ (T.L_le ι (pow_o_pow_mem_L φ))

theorem map_piPow_o_le (φ : ℝ) (g : Matrix κ ι ℤ) : (T.pw φ (T.o.pow ι)).map g ≤ T.pw φ (T.o.pow κ) := by
  have h := pow_map_sup_of_mem_L φ g (T.o_mem ι) (T.o_mem κ)
  rw [sup_eq_right.2 (PP.Sub.map_pow_le g T.o)] at h
  exact le_sup_left.trans h.ge

theorem window_mem₂ (φ : ℝ) (hS : S ∈ T.C ι) : T.win φ S ∈ T.L ι := T.window_mem φ S hS

theorem self_le_window (φ : ℝ) (S : T.Sub ι) : S ≤ T.win φ S := le_sup_left

theorem pow_o_pow_le_window (φ : ℝ) (S : T.Sub ι) : T.pw φ (T.o.pow ι) ≤ T.win φ S := le_sup_right

theorem window_mono₂ (φ : ℝ) (h : S ≤ S') : T.win φ S ≤ T.win φ S' := sup_le_sup_right h _

theorem window_anti₂ {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.win φ' S ≤ T.win φ S := sup_le_sup_left (pow_o_pow_anti h) _

theorem window_window₃ {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.win φ (T.win φ' S) = T.win φ S := by
  rw [win, win, win, sup_assoc, sup_eq_right.2 (pow_o_pow_anti h)]

theorem window_piPow_eq (t φ : ℝ) (hS : S ∈ T.C ι) : T.win φ (T.pw t S) = T.pw t (T.win (φ - t) S) := T.power_sup_power t φ S hS

theorem window_map₃ (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.win φ (S.map g) = (T.win φ S).map g ⊔ T.pw φ (T.o.pow κ) := by
  rw [win, win, PP.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_piPow_o_le φ g)]

theorem rel_eq_iSup (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.win n S) (T.win n S') := by
  rw [T.rel_window S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toPreLen.rel_sup_left (T.win n S), win, win, ← sup_sup_distrib_right]

theorem monotone_rel_window (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.win φ S) (T.win φ S') := fun φ φ' h => by
  have := T.toPreLen.rel_sup_le (T.win φ' S) (T.win φ' S') (T.pw φ (T.o.pow ι))
  change T.rel (T.win φ (T.win φ' S)) (T.win φ (T.win φ' S')) ≤ _ at this
  rwa [window_window₃ h, window_window₃ h] at this

theorem le_of_forall_le_window (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.win n S') : S ≤ S' := by
  refine T.strict ?_
  rw [rel_eq_iSup hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.rel_of_le (sup_le (h n) (pow_o_pow_le_window _ _))

theorem eq_of_window (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.win φ S = T.win φ S') : S = S' :=
  le_antisymm (le_of_forall_le_window hS hS' fun n => (self_le_window _ S).trans (h n).le)
    (le_of_forall_le_window hS' hS fun n => (self_le_window _ S').trans (h n).ge)

end AbcFoundations.WindowLimits
