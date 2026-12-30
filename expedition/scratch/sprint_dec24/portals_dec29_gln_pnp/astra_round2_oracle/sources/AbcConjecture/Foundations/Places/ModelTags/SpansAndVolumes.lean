module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem col_unit (q : R) (U : M.Sub Unit) : U.col (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [col]
  congr 1
  ext
  simp
theorem col_one (U : M.Sub Unit) : U.col (fun _ : Unit => 1) = U := by rw [col_unit, one_smul, map_one]
theorem span_bool (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    span v U = (U false).col (fun j => v j false) ⊔ (U true).col fun j => v j true := by
  simp [span, sup_comm]
theorem span_unit (U : M.Sub Unit) : span (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [span] using col_one U
theorem span_fromCols (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    span (fromCols v v') (Sum.elim U U') = span v U ⊔ span v' U' := by
  simp only [span, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem span_one [DecidableEq ρ] (U : M.Sub Unit) : span (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (map_mono _ (pow_unit U).ge).trans (map_pow_le _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => col (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine mem_col.2 ⟨x i, mem_pow.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end PP.Sub

theorem FormalExpr.exists_subst {R : Type} [CommRing R] {A B : Type} {M : PP.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : FormalExpr R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : FormalExpr R A ι) :
    ∃ e' : FormalExpr R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | oplus _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.oplus b, by simp only [FormalExpr.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [FormalExpr.eval, ha]⟩
  | infComap t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.infComap t b, by simp only [FormalExpr.eval, ha, hb]⟩

theorem FormalExpr.exists_sup {R : Type} [CommRing R] {A : Type} {M : PP.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : FormalExpr R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((FormalExpr.gen a).oplus (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [FormalExpr.eval, PP.Sub.map_fromCols, PP.Sub.map_one]

namespace Closed
variable {T : Closed} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_L_ne_top (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle S _ S')

theorem toReal_rel (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toNormSys.vol (S ⊔ S') - T.toNormSys.vol S' := by
  rw [← idx_eq_vol ((T.L ι).sup_mem hS hS') hS', idx, T.rel_sup_left, T.rel_of_le le_sup_right]
  simp

theorem eq_of_vol_le (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toNormSys.vol S' ≤ T.toNormSys.vol S) : S = S' := by
  by_contra hne
  exact (T.toNormSys.vol_strictMono ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne hne)).not_ge h

theorem window_mem_finiteVolume (φ : ℝ) (hS : S ∈ T.C ι) : T.win φ S ∈ T.L ι := T.window_mem φ S hS
theorem window_mem_closed (φ : ℝ) (hS : S ∈ T.C ι) : T.win φ S ∈ T.C ι := T.L_le ι (window_mem_finiteVolume φ hS)
theorem le_window₂ (φ : ℝ) (S : T.Sub ι) : S ≤ T.win φ S := le_sup_left
theorem window_antitone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.win φ' S ≤ T.win φ S :=
  sup_le_sup_left (uniformizerPow_anti h o_mem_C) S

theorem mem_L_of_le_vol_window (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toNormSys.vol (T.win φ S)) : S ∈ T.L ι := by
  rw [mem_L_iff hS, T.rel_window _ o_mem_C S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toNormSys.vol (T.win 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.win φ S ≤ T.win 0 S := window_antitone φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.pw φ (T.o.pow ι) ≤ T.win 0 S :=
    sup_le (sup_le (le_sup_of_le_right (uniformizerPow_zero o_mem_C).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.rel_mono_left e _).trans ?_
  have h₀ := window_mem_finiteVolume 0 hS
  have h₁ := window_mem_finiteVolume φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (rel_L_ne_top h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (toReal_rel h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end Closed

end AbcFoundations
