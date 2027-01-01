import Foundations.TowerCoordinates

/-! A sample in the smaller ambient set is closed under pairing and
every sampled partial function on K. Enlarging the high sample by the
new K-coordinates then adds exactly those coordinates below K. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def Ready (K c : Z) :=
  (∅ : Z) ∈ c ∧ prod (c ∩ K) (c ∩ K) ⊆ c ∩ K ∧
    ∀ f ∈ c, UniqueValues f → ∀ x ∈ c, ∀ y ∈ K, pair x y ∈ f → y ∈ c

theorem ready_club (m : ModelsZFC M) (hk : K ∈ M) (d : ModelsZF K)
    (hu : U ∈ M) (s : K ⊆ U) : HoldsClub M U (Ready K) := by
  let P : Rule3 (Fin 1) := fun _ v x y z => x ∈ v 0 → y ∈ v 0 → z = pair x y
  have p : Described3 P := by
    intro β v x y z
    unfold P
    firstOrder
  have hv : InModel M (fun _ : Fin 1 => K) := fun _ => hk
  have l := answer_club m hu p hv (by
    intro x hx y _
    by_cases e : x ∈ K ∧ y ∈ K
    · exact ⟨_,s (d.ordered e.1 e.2),fun _ _ => rfl⟩
    exact ⟨_,hx,fun a b => (e ⟨a,b⟩).elim⟩)
  let T : Rule3 (Fin 1) := fun _ v f x z =>
    (∃ y ∈ v 0, pair x y ∈ f) → pair x z ∈ f
  have t : Described3 T := by
    intro β v x y z
    unfold T
    firstOrder
  have r := answer_club m hu t hv (by
    intro f _ x hx
    by_cases e : ∃ y ∈ K, pair x y ∈ f
    · obtain ⟨y,hy,w⟩ := e
      exact ⟨_,s hy,fun _ => w⟩
    exact ⟨_,hx,fun a => (e a).elim⟩)
  refine ((contains_on m hu (s d.empty)).and m hu (l.and m hu r)).mono ?_
  rintro c _ ⟨i,j,k⟩
  refine ⟨i,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨u,v⟩ := mem_inter.mp hy
    obtain ⟨t,ht,e⟩ := j _ a _ u
    exact mem_inter.mpr ⟨e b v ▸ ht,d.ordered b v⟩
  intro f hf u x hx y hy g
  obtain ⟨z,hz,w⟩ := k _ hf _ hx
  exact u (w ⟨_,hy,g⟩) g ▸ hz

theorem exact_hull (s : Stage M K W) (ha : a ∈ CountableIn M W) (p : Prepared M K W a)
    (r : Ready K c) (k : ∀ x ∈ a, x ∈ ambient M K → x ∈ c) :
    a ⊆ hull M K W a (c ∩ K) ∧ hull M K W a (c ∩ K) ∩ K = c ∩ K := by
  constructor
  · intro y hy
    obtain ⟨f,hf,j,t⟩ := p.2.1 _ hy
    exact mem_sep.mpr ⟨(countable_parts ha).2 hy,_,hf,j,_,
      mem_inter.mpr ⟨r.1,s.small.empty⟩,t _ s.small.empty⟩
  ext y
  constructor
  · intro h
    obtain ⟨l,b⟩ := mem_inter.mp h
    obtain ⟨_,f,hf,j,x,hx,t⟩ := mem_sep.mp l
    obtain ⟨xc,xk⟩ := mem_inter.mp hx
    have f' := p.2.2 _ hf j
    have a' : f ∩ prod K K ∈ ambient M K := mem_inter.mpr
      ⟨mem_powerset.mpr (fun _ v => s.pairs (mem_inter.mp v).2),
        s.model.1.intersection (book_iff.mp j).1 (s.model.1.product (s.old s.cut) (s.old s.cut))⟩
    have u : UniqueValues (f ∩ prod K K) := fun {_ _ _} h k =>
      isFunc_unique (book_iff.mp j).2 (mem_inter.mp h).1 (mem_inter.mp k).1
    exact mem_inter.mpr ⟨r.2.2 _ (k _ f' a') u _ xc _ b
      (mem_inter.mpr ⟨t,pair_mem_prod.mpr ⟨xk,b⟩⟩),b⟩
  intro h
  have b := (mem_inter.mp h).2
  exact mem_inter.mpr ⟨mem_sep.mpr ⟨s.sub b,_,p.1,s.identity,_,h,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,b⟩,rfl⟩⟩,b⟩

end
end UniversalDet.Foundations.Tower
