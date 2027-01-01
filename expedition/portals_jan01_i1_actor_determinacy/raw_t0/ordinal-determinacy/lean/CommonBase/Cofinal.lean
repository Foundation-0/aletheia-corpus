import CommonBase.First

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback
open UniversalDet.Limit.Packing Search.Code.Listing

def typeRead (D I H R : Z) := ⋃₀ (H.sep fun A => Target D I R A)

theorem type_fn (m : ModelsZF D) (i : I ∈ D) (h : H ∈ D) :
    Fn D (typeRead D I H) := by
  unfold typeRead Target OrdinalTest Records Approx.Surjects
  zf

theorem decodes (e : A ∈ H) (a : Target D I R A) : typeRead D I H R = A :=
  singleton_union e fun _ _ => ⟨fun b => target_unique b a, by rintro rfl; exact a⟩

theorem hart_below (m : ModelsZF D) (ad : AD D) (t : Theta D T) (i : I ∈ T)
    (o : omegaZ ∈ I) (h : H ∈ D) (a : Hart D I H) : H ∈ T := by
  have j := m.trans _ t.1 i
  apply CutRanks.image_lt m t a.1
  intro n
  apply ImageOf.comp m (cantor_mem m) (box m t ad i i o)
  apply image_fn m (m.power _ (m.product j j)) (type_fn m j h)
  · intro R _
    by_cases y : ∃ A ∈ H, Target D I R A
    · obtain ⟨A,e,d⟩ := y
      rwa [decodes e d]
    have q : typeRead D I H R = ∅ := by
      apply (eq_empty _).mpr
      intro x v
      obtain ⟨A,b,_⟩ := mem_sUnion.mp v
      exact y ⟨A,mem_sep.mp b⟩
    rw [q]
    obtain ⟨x,e⟩ := n
    rcases (isOrdinal_empty.subset_iff_eq_or_mem (a.1.mem e)).mp (empty_subset x) with q|q
    · rwa [q]
    exact a.1.mem_trans q e
  intro A e
  have b := m.trans _ h e
  by_cases u : A.Nonempty
  · obtain ⟨F,f,v,p⟩ := Reduction.image_emb m b j u (a.2.2 _ e)
    obtain ⟨R,r,d⟩ := record m j b (a.1.mem e) f ⟨v,fun x c => by
      obtain ⟨y,g,q⟩ := p x c
      exact ⟨_,g,q ▸ entry v g⟩⟩
    exact ⟨_,r,decodes e d⟩
  have eq : A = ∅ := (eq_empty _).mpr fun x y => u ⟨x,y⟩
  subst A
  refine ⟨prod I I,mem_powers.mpr ⟨m.product j j,fun _ a => a⟩,?_⟩
  apply (eq_empty _).mpr
  intro x y
  obtain ⟨B,e,_⟩ := mem_sUnion.mp y
  obtain ⟨_,_,F,_,q⟩ := mem_sep.mp e
  obtain ⟨r,f,_⟩ := q.1.1.2 _ o
  have z := (pair_mem_prod.mp (q.1.1.1 f)).2
  exact mem_irrefl _ ((q.2 _ o _ o _ z _ z f f).mp (pair_mem_prod.mpr ⟨o,o⟩))

theorem arbitrarily_large (m : ModelsZF D) (ad : AD D) (t : Theta D T) (b : B ∈ T) :
    ∃ K ∈ T, Initial D K ∧ B ∈ K := by
  have o := t.2.1
  obtain ⟨I,i,a,d⟩ : ∃ I ∈ T, omegaZ ∈ I ∧ B ⊆ I := by
    by_cases x : omegaZ ∈ B
    · exact ⟨_,b,x,fun _ e => e⟩
    obtain ⟨y,l,h⟩ := later m t (Coding.initial m t).1
    have q := (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).notMem_iff_subset (o.mem b)
    exact ⟨_,l,h,fun _ e => (o.mem l).mem_trans (q.mp x e) h⟩
  have j := m.trans _ t.1 i
  obtain ⟨K,h,c⟩ := hart_exists m j
  have v : I ∈ K := by
    by_contra z
    have u := ((o.mem i).notMem_iff_subset c.1).mp z
    exact c.2.1 (emb_of_fn m h (q := fun x => x) (by model) (fun _ e => u e)
      fun _ _ _ _ t => t)
  refine ⟨K,hart_below m ad t i a h c,⟨c.1.mem_trans a v,?_⟩,?_⟩
  · rintro x e ⟨f,u,g,r⟩
    obtain ⟨q,y,z,l⟩ := c.2.2 _ e
    apply c.2.1
    exact emb_of_fn m h (q := fun x => ev q (ev f x)) (by model)
      (fun _ j => z _ (g _ j)) fun _ w _ v b => r _ w _ v (l _ (g _ w) _ (g _ v) b)
  rcases ((o.mem b).subset_iff_eq_or_mem (o.mem i)).mp d with e|e
  · rwa [e]
  exact c.1.mem_trans e v

theorem exists_first (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D T) :
    ∃! K, K ∈ T ∧ First D K := by
  obtain ⟨B,b,h⟩ := Sample.large lr ad t
  obtain ⟨K,k,c,x⟩ := arbitrarily_large lr.1.1 ad t b
  obtain ⟨I,⟨i,u⟩,n⟩ := ZFSet.mem_wf.has_min
    {a : Z | a ∈ T ∧ ¬ CutTree.Available D a}
    ⟨K,k,failure w lr ad t k c (h K k c x)⟩
  have v : First D I := ⟨fun _ e => by_contra fun r =>
    n _ ⟨t.2.1.mem_trans e i,r⟩ e,u⟩
  exact ⟨I,⟨i,v⟩,fun _ a => unique (t.2.1.mem a.1) (t.2.1.mem i) a.2 v⟩

end
end VerificationMaster.CommonBase
