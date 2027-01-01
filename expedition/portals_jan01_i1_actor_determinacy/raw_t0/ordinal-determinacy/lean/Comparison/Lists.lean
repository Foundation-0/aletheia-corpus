import Comparison.Hull

/-! Partial internal enumerations. The missing entries are filled
with one given element. In particular, filling a list of large sets
uses the whole space, even when none of the original entries qualify. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Iteration Limit.Packing

theorem lists_of_count (h : s ∈ CountableIn D X) (m : ModelsZF D) :
    Lists D omegaZ s := by
  rcases (mem_sep.mp h).2 with k|⟨g,hg,fn,t⟩
  · exact ⟨_,m.empty,fun _ _ _ e => (notMem_empty _ e).elim,
      fun z hz => (k ⟨z,hz,rfl⟩).elim⟩
  · exact ⟨g,hg,(isFunc_iff.mp fn).2.1,t⟩

def pad (I X f a : Z) : Z :=
  (prod I X).sep fun p => p ∈ f ∨
    ∃ i ∈ I, p = pair i a ∧ ¬ ∃ x ∈ X, pair i x ∈ f

theorem pad_mem (m : ModelsZF D) (hi : I ∈ D) (hx : X ∈ D) (hf : f ∈ D) (ha : a ∈ X) :
    pad I X f a ∈ D := by
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      v none ∈ v (some 2) ∨ ∃ i ∈ v (some 0), v none = pair i (v (some 3)) ∧
        ¬ ∃ x ∈ v (some 1), pair i x ∈ v (some 2)) := by firstOrder
  exact p.sep m (m.product hi hx) ![I,X,f,a]
    (by intro j; fin_cases j; exact hi; exact hx; exact hf; exact m.trans _ hx ha)

theorem pad_keeps (hi : i ∈ I) (hx : b ∈ X) (e : pair i b ∈ f) :
    pair i b ∈ pad I X f a :=
  mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,.inl e⟩

theorem pad_func (u : UniqueValues f) (ha : a ∈ X) : IsFunc I X (pad I X f a) := by
  refine ⟨sep_subset,?_⟩
  intro i hi
  by_cases ok : ∃ x ∈ X, pair i x ∈ f
  · obtain ⟨x,hx,k⟩ := ok
    refine ⟨x,pad_keeps hi hx k,?_⟩
    intro y hy
    rcases (mem_sep.mp hy).2 with r|⟨j,_,e,no⟩
    · exact u r k
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact (no ⟨x,hx,k⟩).elim
  · refine ⟨a,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,ha⟩,.inr ⟨_,hi,rfl,ok⟩⟩,?_⟩
    intro y hy
    obtain ⟨t,k⟩ := mem_sep.mp hy
    obtain ⟨_,_,e,_⟩ := k.resolve_left (fun r => ok ⟨_,(pair_mem_prod.mp t).2,r⟩)
    exact (pair_inj.mp e).2

theorem count_of_lists (m : ModelsZF D) (ha : A ∈ D) (s : A ⊆ X) (l : Lists D omegaZ A) :
    A ∈ CountableIn D X := by
  refine mem_sep.mpr ⟨mem_powers.mpr ⟨ha,s⟩,?_⟩
  by_cases ne : A.Nonempty
  · obtain ⟨a,k⟩ := ne
    obtain ⟨f,hf,u,c⟩ := l
    refine .inr ⟨_,pad_mem m m.omega_mem ha hf k,pad_func u k,?_⟩
    intro x hx
    obtain ⟨i,hi,e⟩ := c x hx
    exact ⟨_,hi,pad_keeps hi hx e⟩
  · exact .inl (fun ⟨x,hx,_⟩ => ne ⟨_,hx⟩)

theorem subset_count (m : ModelsZF D) (h : s ∈ CountableIn D X) (ha : A ∈ D)
    (sub : A ⊆ s) (t : A ⊆ Y) : A ∈ CountableIn D Y :=
  count_of_lists m ha t ((lists_of_count h m).adjust (fun _ k => k) sub)

theorem IsMeasure.meet_partial (u : IsMeasure D I U) (m : ModelsZF D)
    (hf : f ∈ D) (un : UniqueValues f) :
    ∃ S ∈ U, ∀ A ∈ U, (∃ i ∈ omegaZ, pair i A ∈ f) → S ⊆ A := by
  have h := pad_mem m m.omega_mem u.internal hf u.unit
  obtain ⟨p,eq⟩ := isFunc_iff_play.mp (pad_func (I := omegaZ) un u.unit)
  have old : playZ p ∈ D := eq.symm ▸ h
  refine ⟨_,u.complete (fun n => (p n).val) old (fun n => (p n).property),?_⟩
  rintro A hA ⟨i,hi,e⟩ z hz
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  have k : pair (natZ n) A ∈ playZ p := eq.symm ▸ pad_keeps hi hA e
  have same : (p n).val = A := (seqZ_apply (fun j => (p j).val) n A).mp k
  exact same ▸ (mem_sep.mp hz).2 n

theorem IsMeasure.common (u : IsMeasure D I U) (m : ModelsZF D)
    (h : s ∈ CountableIn D X) : ∃ S ∈ U, ∀ A ∈ s, A ∈ U → S ⊆ A := by
  obtain ⟨f,hf,un,c⟩ := lists_of_count h m
  obtain ⟨S,hS,k⟩ := u.meet_partial m hf un
  exact ⟨S,hS,fun A ha hA => k A hA (c A ha)⟩

end
end UniversalDet.TA
