import Cutoffs.Functions

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

namespace Normalize
def block (D I U F : Z) := (maps D I).sep fun G => AE U fun i => ev G i = ev F i
def classes (D I U : Z) := im (maps D I) (block D I U)
def prior (U A B : Z) := ∃ F ∈ A, ∃ G ∈ B, AE U fun i => ev F i ∈ ev G i

theorem block_eq (u : IsMeasure D I U) (f : F ∈ maps D I) :
    block D I U F = block D I U G ↔ AE U fun i => ev F i = ev G i := by
  constructor
  · intro h
    have k : F ∈ block D I U F := mem_sep.mpr ⟨f,AE.of_all u fun _ _ => rfl⟩
    rw [h] at k
    exact (mem_sep.mp k).2
  intro h
  ext H
  simp only [block,mem_sep]
  exact and_congr_right fun _ => AE.by_agreement u (h.mono u fun _ _ e => by rw [e])

theorem prior_iff (u : IsMeasure D I U) (f : F ∈ maps D I) (g : G ∈ maps D I) :
    prior U (block D I U F) (block D I U G) ↔ AE U fun i => ev F i ∈ ev G i := by
  constructor
  · rintro ⟨X,a,Y,b,r⟩
    exact ((r.and u (mem_sep.mp a).2).and u (mem_sep.mp b).2).mono u fun i _ v =>
      by rw [← v.1.2,← v.2]; exact v.1.1
  exact fun k => ⟨_,mem_sep.mpr ⟨f,AE.of_all u fun _ _ => rfl⟩,
    _,mem_sep.mpr ⟨g,AE.of_all u fun _ _ => rfl⟩,k⟩

theorem cases (m : ModelsZF D) (u : IsMeasure D I U) (o : I.IsOrdinal)
    (f : F ∈ maps D I) (g : G ∈ maps D I) :
    (AE U fun i => ev F i = ev G i) ∨ (AE U fun i => ev F i ∈ ev G i) ∨
      (AE U fun i => ev G i ∈ ev F i) := by
  obtain ⟨hf,a⟩ := mapping.mp f
  obtain ⟨hg,b⟩ := mapping.mp g
  by_cases eq : AE U fun i => ev F i = ev G i
  · exact .inl eq
  right
  by_cases lt : AE U fun i => ev F i ∈ ev G i
  · exact .inl lt
  right
  apply ((AE.other eq m u (by model)).and u (AE.other lt m u (by model))).mono u
  intro i t h
  exact (((o.mem (value a t)).mem_trichotomous (o.mem (value b t))).resolve_left
    h.2).resolve_left h.1

theorem wellorder (m : ModelsZF D) (dc : DC D) (u : IsMeasure D I U) (o : I.IsOrdinal) :
    classes D I U ∈ D ∧ ∃ E ∈ D, (∀ A ∈ classes D I U, ∀ B ∈ classes D I U,
      pair A B ∈ E ↔ prior U A B) ∧ WellOrdered (fun A => A ∈ classes D I U) (prior U) := by
  have hs := maps_mem m (dom u)
  have hu := u.internal
  let Q := classes D I U
  have hq : Q ∈ D := im_mem m hs (f := block D I U) (by unfold block; model)
  let E := (prod Q Q).sep fun p => ∃ A ∈ Q, ∃ B ∈ Q, p = pair A B ∧ prior U A B
  have he : E ∈ D := Rel.sep m (m.product hq hq) (by unfold prior; model)
  refine ⟨hq,E,he,?_,⟨?_,?_,?_⟩,?_⟩
  · intro A a B b
    constructor
    · intro r
      obtain ⟨X,_,Y,_,k,t⟩ := (mem_sep.mp r).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp k
      exact t
    exact fun r => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,_,a,_,b,rfl,r⟩
  · intro A a h
    obtain ⟨F,f,rfl⟩ := im_iff.mp a
    obtain ⟨_,_,l⟩ := ((prior_iff u f f).mp h).get u
    exact mem_irrefl _ l
  · intro A B C a b c r s
    obtain ⟨F,f,rfl⟩ := im_iff.mp a
    obtain ⟨G,g,rfl⟩ := im_iff.mp b
    obtain ⟨H,h,rfl⟩ := im_iff.mp c
    exact (prior_iff u f h).mpr ((((prior_iff u f g).mp r).and u
      ((prior_iff u g h).mp s)).mono u fun _ k e =>
        (o.mem (value (mapping.mp h).2 k)).mem_trans e.1 e.2)
  · intro A B a b ne
    obtain ⟨F,f,rfl⟩ := im_iff.mp a
    obtain ⟨G,g,rfl⟩ := im_iff.mp b
    exact ((cases m u o f g).resolve_left fun h => ne ((block_eq u f).mpr h)).imp
      (prior_iff u f g).mpr (prior_iff u g f).mpr
  intro S sub ne
  obtain ⟨A,a⟩ := ne
  obtain ⟨F,f,rfl⟩ := im_iff.mp (sub _ a)
  obtain ⟨G,g,b,k⟩ := minimal m dc u (fun p => S (block D I U p)) ⟨_,f,a⟩
  refine ⟨_,b,fun B c => ?_⟩
  obtain ⟨H,h,rfl⟩ := im_iff.mp (sub _ c)
  rcases cases m u o h g with e|e|e
  · exact .inl ((block_eq u h).mpr e)
  · exact (k _ h c e).elim
  exact .inr ((prior_iff u g h).mpr e)

end Normalize

end
end UniversalDet.Cutoffs
