import Comparison.Mitchell

/-! Compare the tail formulation with the usual nonprincipal,
κ-complete, diagonally closed convention on a cardinal. Every
intersection here is indexed by a graph in D. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


def CompleteBelow (D I V : Z) :=
  ∀ J ∈ I, ∀ F ∈ D, IsFunc J V F →
    ∃ S ∈ V, ∀ j ∈ J, ∀ A, pair j A ∈ F → S ⊆ A

theorem OrdNormal.nonprincipal (v : OrdNormal D I V) (h : x ∈ I) : ({x} : Z) ∉ V := by
  intro a
  obtain ⟨i,_,e,k⟩ := v.toIsMeasure.somewhere a (v.tails _ h)
  exact mem_irrefl x (mem_singleton.mp e ▸ (mem_sep.mp k).2)

theorem OrdNormal.complete_below (v : OrdNormal D I V) (m : ModelsZF D) (o : I.IsOrdinal) :
    CompleteBelow D I V := by
  intro J hj F hf fn
  have a := (v.toIsMeasure.parts v.unit).1
  have f := pad_mem m a v.internal hf v.unit
  have g := pad_func (I := I) (isFunc_iff.mp fn).2.1 v.unit
  refine ⟨_,v.inter _ (v.tails J hj) _ (v.diagonal _ f g),?_⟩
  intro j h A k i t
  obtain ⟨b,c⟩ := mem_inter.mp t
  have ji := o.mem_trans h hj
  have t' := mem_sep.mp b
  obtain ⟨B,_,e,p⟩ := (mem_sep.mp c).2 j ((o.mem t'.1).mem_trans h t'.2)
  have q := pad_keeps (a := I) ji (pair_mem_prod.mp (fn.1 k)).2 k
  exact (g.2 _ ji).unique e q ▸ p

theorem complete_tails (m : ModelsZF D) (o : I.IsOrdinal) (v : IsMeasure D I V)
    (non : ∀ x ∈ I, ({x} : Z) ∉ V) (full : CompleteBelow D I V) :
    ∀ x ∈ I, I.sep (fun i => x ∈ i) ∈ V := by
  intro x h
  have hi := (v.parts v.unit).1
  have hd := m.trans _ hi h
  have yes (j : Z) (hj : j ∈ I) : I \ ({j} : Z) ∈ V :=
    (v.decides _ (mem_powers.mpr ⟨m.sing (m.trans _ hi hj),
      fun _ k => (mem_singleton.mp k).symm ▸ hj⟩)).resolve_left (non j hj)
  let F := filterPairs (prod x V) fun j A => ∀ i ∈ I, i ∈ A ↔ i ≠ j
  have p : Definable (α := Fin 1) (fun _ v j A => ∀ i ∈ v 0, i ∈ A ↔ i ≠ j) := by
    intro β g j A; firstOrder
  have hf : F ∈ D := internal_pairs m (m.product hd v.internal) (@p) (v := ![I])
    (by intro i; fin_cases i; exact hi)
  have atj (j : Z) (e : j ∈ x) : pair j (I \ ({j} : Z)) ∈ F :=
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,yes j (o.mem_trans e h)⟩,fun i a => by
      rw [mem_sdiff,and_iff_right a,mem_singleton]⟩
  have fn : IsFunc x V F := by
    refine ⟨by unfold F filterPairs; exact sep_subset,?_⟩
    intro j a
    refine ⟨_,atj _ a,?_⟩
    intro A e
    unfold F at e
    obtain ⟨k,l⟩ := pair_filterPairs.mp e
    have s := (v.parts (pair_mem_prod.mp k).2).2
    ext i
    rw [mem_sdiff,mem_singleton]
    exact ⟨fun b => ⟨s b,(l i (s b)).mp b⟩,fun b => (l _ b.1).mpr b.2⟩
  obtain ⟨S,t,b⟩ := full x h F hf fn
  have code : Expressible (fun _ (r : Option (Fin 1) → Z) => r (some 0) ∈ r none) := by firstOrder
  apply v.upward _ (v.inter _ t _ (yes _ h)) _
    (mem_powers.mpr ⟨code.sep m hi ![x] (by intro i; fin_cases i; exact hd),sep_subset⟩)
  intro i e
  obtain ⟨u,k⟩ := mem_inter.mp e
  obtain ⟨a,n⟩ := mem_sdiff.mp k
  refine mem_sep.mpr ⟨a,?_⟩
  rcases (o.mem a).mem_trichotomous (o.mem h) with l|l|l
  · exact ((mem_sdiff.mp (b i l _ (atj _ l) u)).2 (mem_singleton.mpr rfl)).elim
  · exact (n (mem_singleton.mpr l)).elim
  exact l

theorem normal_iff (m : ModelsZF D) (o : I.IsOrdinal) :
    OrdNormal D I V ↔ IsMeasure D I V ∧ (∀ x ∈ I, ({x} : Z) ∉ V) ∧ CompleteBelow D I V ∧
      ∀ F ∈ D, IsFunc I V F → ordDiagonal I V F ∈ V :=
  ⟨fun v => ⟨v.toIsMeasure,fun _ h => v.nonprincipal h,v.complete_below m o,v.diagonal⟩,
    fun h => ⟨h.1,complete_tails m o h.1 h.2.1 h.2.2.1,h.2.2.2⟩⟩

end
end UniversalDet.TA
