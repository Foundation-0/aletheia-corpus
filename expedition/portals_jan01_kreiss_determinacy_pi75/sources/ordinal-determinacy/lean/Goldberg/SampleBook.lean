import Goldberg.BookSample

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

theorem FullBook.sample (o : FullBook D φ dd key z R M G) (m : ModelsZF D) (dc : DC D)
    (a : A ∈ CountableIn D (Cantor D)) :
    ∃ I H, A ⊆ I ∧ Sampled D dd key z M G I H := by
  obtain ⟨Y,_,_,_,_,_,⟨B,b,k,h⟩,p⟩ := Language.elementary_stage m dc m.empty
    (o.sample_prepare m dc a)
  obtain ⟨v,u,j,l,t,s,r,w,c,g,d⟩ := p _ b k h
  have i : B ∩ Cantor D ∈ D := by
    have f := (countable_parts b).1
    have e := m.power _ m.omega_mem
    exact (show Fn D (fun x => x ∩ Cantor D) by unfold Cantor; model).val f
  have y : B ∩ Cantor D ⊆ Cantor D := fun _ e => (mem_inter.mp e).2
  have y' : B ∩ Cantor D ⊆ B := fun _ e => (mem_inter.mp e).1
  have q (x) (e : x ∈ Cantor D) : x ∈ M :=
    o.read.first.trans _ o.read.first.seed (o.seed.symm ▸ e)
  refine ⟨B ∩ Cantor D,B ∩ M,fun _ e => mem_inter.mpr ⟨u e,(countable_parts a).2 e⟩,
    subset_count m b i y' y,v,?_,o.simple _ y (hull_closed_names m h c w),?_⟩
  · refine ⟨mem_inter.mpr ⟨s,o.read.seed⟩,mem_inter.mpr ⟨t,o.read.high⟩,
      mem_inter.mpr ⟨l,o.read.domain⟩,mem_inter.mpr ⟨j,o.read.history⟩,
      mem_inter.mpr ⟨r,q _ o.input⟩,mem_inter.mpr ⟨w,o.read.first.trans _ o.read.first.seed
        o.read.numbers⟩,?_,?_⟩
    · intro x e
      exact mem_inter.mpr ⟨hull_eval h d (y' e) (y e),q _ (o.param (y e))⟩
    intro x e e'
    exact hull_preimage h d (mem_inter.mp e).1 (o.read.onto _ e')
  intro x
  refine ⟨fun e => hull_preimage h g (mem_inter.mp e).1 (o.allValues _ (mem_inter.mp e).2),?_⟩
  rintro ⟨_,e,rfl⟩
  exact mem_inter.mpr ⟨hull_eval h g (y' e) (y e),o.val (y e)⟩

theorem FullBook.restrict (o : FullBook D φ dd key z R M G) (m : ModelsZF D)
    (s : Sampled D dd key z M G (roster N) H)
    (r : S ∈ D) (q : agreesOn N S R) :
    Account D φ dd key z N S := by
  obtain ⟨i,k⟩ := countable_parts s.count
  have t (x) (a : x ∈ roster N) (y) (b : y ∈ roster N) :
      pair x y ∈ S ↔ ev G y ∈ ev G x :=
    (q _ a _ b).trans (o.data _ (k a) _ (k b))
  have v := collapse_of_bottom m i r
    (bottom_of_rank (f := ev G) (fun _ a _ b => (t _ a _ b).mp))
  have w : Gloss D (roster N) S H M G := ⟨v,s.hull,s.values,t⟩
  exact w.account m i o.graph o.read k s.incl o.table s.keys q

end
end VerificationMaster.Goldberg
