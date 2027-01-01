import Foundations.TowerLos

/-! Fineness and normality for the trace of a full common sample.
Only the ground filters and their coherence are used. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

theorem Run.fine (u : Run M κ g) (hx : X ∈ rankIn M κ) (t : x ∈ X) :
    Event M κ g (fun a => x ∈ a ∩ X) := by
  let B := (CountableIn M X).sep fun a => x ∈ a
  have m := u.model.1
  have c : ClosedUnbounded M X B := by
    have k : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) := by firstOrder
    refine ⟨k.sep m (countable_in m (low hx)) (fun _ => x) (fun _ => m.trans _ (low hx) t),
      by unfold B; exact sep_subset,?_,?_⟩
    · intro a ha
      exact ⟨_,mem_sep.mpr ⟨adjoin_countable m (low hx) ha t,mem_insert _ _⟩,
        fun _ e => mem_insert_of_mem _ e⟩
    intro f hf w _
    exact mem_sep.mpr ⟨count_chain u.model (low hx) f hf (fun n => (mem_sep.mp (w n)).1),
      chain_iff.mpr ⟨0,(mem_sep.mp (w 0)).2⟩⟩
  exact ⟨_,_,u.club hx c,fun _ _ h => (mem_sep.mp h).2⟩

def evaluations (M D X F : Z) := filterPairs (prod D X) fun a i => Reads M F a i

theorem evaluations_mem (m : ModelsZF M) (hd : D ∈ M) (hx : X ∈ M) (hf : F ∈ M) :
    evaluations M D X F ∈ M := by
  apply table_mem m (m.product hd hx) (fun _ : Fin 1 => F) (fun _ => hf) _
    (fun W v => Reads W (v (some (some (some 0)))) (v (some none)) (v none))
  · exact reads_code _ _ _
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Run.regressive (u : Run M κ g) (hx : X ∈ rankIn M κ) (f : Rep M κ)
    (e : Event M κ g (fun a => f.get a ∈ a ∩ X)) :
    ∃ x ∈ X, Event M κ g (fun a => f.get a = x) := by
  obtain ⟨Y,B,h,k⟩ := e
  have m := u.model.1
  have d := Magidor.cut m u.card
  obtain ⟨hy,b⟩ := u.parts h
  let U := Y ∪ f.X
  have hu : U ∈ rankIn M κ := d.un hy f.small
  have y : Y ⊆ U := fun _ t => mem_union.mpr (.inl t)
  have l : f.X ⊆ U := fun _ t => mem_union.mpr (.inr t)
  have w := (u.coherent hy hu y b.member b.domain).mpr h
  have q := (u.parts w).2
  have t := evaluations_mem m q.member (low hx) (f.code_mem m)
  obtain ⟨i,_,s⟩ := u.normal w t (by
    intro a ha
    have r := q.domain ha
    have z := k _ (count_mono r (inside m u.card hu)) ((pull_iff r).mp ha)
    exact ⟨_,(mem_inter.mp z).1,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ha,(mem_inter.mp z).2⟩,
      (f.reads m r).mpr rfl⟩⟩)
  obtain ⟨a,ha⟩ := (u.parts s).2.exists u.model (low hu)
  have hi := (pair_mem_prod.mp (pair_filterPairs.mp (mem_sep.mp ha).2).1).2
  refine ⟨_,hi,_,_,s,?_⟩
  intro a _ v
  obtain ⟨z,p⟩ := mem_sep.mp v
  have eq := (f.reads m (q.domain z)).mp (pair_filterPairs.mp p).2
  rwa [f.restrict l] at eq

end
end UniversalDet.Foundations.Tower
