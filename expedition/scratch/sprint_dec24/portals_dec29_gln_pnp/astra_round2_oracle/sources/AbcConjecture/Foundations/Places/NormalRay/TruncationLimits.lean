module

public import AbcConjecture.Foundations.Places.ModelTags.SpansAndVolumes
public import AbcConjecture.Foundations.Places.Tags.Norms.Expressions

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FormalExpr
variable {R : Type} [CommRing R] {A : Type}

theorem exists_span_sup {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → FormalExpr R A Unit)
    (B : FormalExpr R A ρ) : ∃ E : FormalExpr R A ρ, ∀ (M : PP.{u} R) (U : A → M.Sub Unit),
      E.eval U = PP.Sub.span v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold PP.Sub.span
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).oplus E).map (fromCols (of fun j _ => v j i) 1) (onto_fromCols_one _), fun M U => ?_⟩
    simp only [FormalExpr.eval]
    rw [PP.Sub.map_fromCols, PP.Sub.map_one, hE, Finset.sup_insert, sup_assoc]
    rfl
end FormalExpr

namespace Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem IsCInf.unique {s : Set (T.Sub ι)} (h : T.IsCInf s S) (h' : T.IsCInf s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_piPow_o_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.pw φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_left]
  exact rel_L_ne_top (window_mem_finiteVolume φ hS) (uniformizerPow_mem_L φ (T.o_mem ι))

theorem tendsto_ell {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toPreLen.Near l A fun _ => T.win φ S) : Tendsto (fun t => T.ell (A t) φ) l (𝓝 (T.ell S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_piPow_o_ne_top hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.pw φ (T.o.pow ι))) h) (fun t => T.rel_mono_left (le t) _)
    fun t => (T.rel_triangle _ (T.win φ S) _).trans_eq ?_
  rw [win, T.rel_sup_left]

theorem near_span {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toPreLen.Near l (A i) fun _ => T.win φ (B i)) :
    T.toPreLen.Near l (fun t => PP.Sub.span v fun i => A i t) fun _ => T.win φ (PP.Sub.span v B) := by
  refine PreLen.Near.finsetSup_le fun i hi => .of_rel_le (h i) (.of_forall fun t => ?_)
  refine le_trans (T.rel_anti_right _ ?_) (T.rel_map_le (of fun j _ => v j i) _ _)
  rw [win, PP.Sub.map_sup, ← uniformizerPow_map φ _ o_mem_C]
  exact sup_le_sup (Finset.le_sup (f := fun i => PP.Sub.col (fun j => v j i) (B i)) hi)
    ((uniformizerPow_le_uniformizerPow_iff φ (T.map_mem'' _ _ o_mem_C) o_mem_C).2 (PP.Sub.map_pow_le _ _))

theorem ell_o_inf (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.ell (T.o.pow ι ⊓ S) φ = (T.rel S (T.pw φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.pw φ (T.o.pow ι) ≤ T.o.pow ι := T.powUniformizerLe φ hφ _ o_mem_C
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.pw φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.pw φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel_congr (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_inf, T.rel_inf, e'] at e
  rw [e, ENNReal.toReal_add (rel_o_ne_top hS) (rel_piPow_o_ne_top ((T.C ι).inf_mem o_mem_C hS) φ), add_sub_cancel_left,
    ell]
end Closed

end AbcFoundations
