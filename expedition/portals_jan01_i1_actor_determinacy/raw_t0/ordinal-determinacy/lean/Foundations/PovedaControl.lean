import Foundations.TowerOmega

/-! A closure criterion for the Poveda forcing in Berkeley §2.4.
Only a countable family of levels and partial function evaluation are
needed to ensure membership in any given ground club. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

structure Levels (M U : Z) : Prop where
  member : U ∈ M
  empty : (∅ : Z) ∈ U
  pairing : prod U U ⊆ U
  fragments : ∃ J ∈ CountableIn M U,
    (∀ x ∈ U, ∀ y ∈ U, ∃ t ∈ J, x ∈ t ∧ y ∈ t) ∧
    ∀ t ∈ J, ∀ f ∈ M, f ∩ prod t t ∈ U

def Basic (U c : Z) :=
  (∅ : Z) ∈ c ∧ (∀ x ∈ c, ∀ y ∈ c, pair x y ∈ c) ∧
    ∀ f ∈ c, ∀ x ∈ c, ∀ y ∈ U, pair x y ∈ f → (∀ z ∈ U, pair x z ∈ f → z = y) → y ∈ c

theorem restricts (s : Stage M K W) :
    Sustains M K W (fun a => ∀ f ∈ a, ∀ t ∈ a, f ∩ prod t t ∈ a) := by
  let F : Rule3 (Fin 1) := fun _ _ f t z =>
    (∀ p ∈ z, p ∈ f ∧ ∃ x ∈ t, ∃ y ∈ t, p = pair x y) ∧
      ∀ x ∈ t, ∀ y ∈ t, pair x y ∈ f → pair x y ∈ z
  have e : Described3 F := by
    intro β v f t z
    unfold F
    firstOrder
  have r := s.answers e (v := fun _ => W) (fun _ => s.member) (by
    intro f hf t ht
    refine ⟨_,s.large.intersection hf (s.large.product ht ht),?_,?_⟩
    · exact fun _ k => ⟨(mem_inter.mp k).1,mem_prod.mp (mem_inter.mp k).2⟩
    exact fun _ x _ y l => mem_inter.mpr ⟨l,pair_mem_prod.mpr ⟨x,y⟩⟩)
  apply r.mono
  intro a _ k f hf t ht
  obtain ⟨z,hz,l,j⟩ := k _ hf _ ht
  have eq : f ∩ prod t t = z := by
    ext p
    constructor
    · intro h
      obtain ⟨u,b⟩ := mem_inter.mp h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp b
      exact j _ hx _ hy u
    exact fun h => mem_inter.mpr ⟨(l _ h).1,mem_prod.mpr (l _ h).2⟩
  rwa [eq]

theorem Basic.trace (s : Stage M K W) (u : U ⊆ K) (hc : c ∈ CountableIn M U)
    (h : Basic U c) (ha : a ∈ CountableIn M W) (p : Prepared M K W a)
    (d : a ∩ U ⊆ c) (r : ∀ f ∈ a, ∀ t ∈ a, f ∩ prod t t ∈ a)
    (j : J ⊆ a) (e : ∀ x ∈ U, ∀ y ∈ U, ∃ t ∈ J, x ∈ t ∧ y ∈ t)
    (l : ∀ t ∈ J, ∀ f ∈ M, f ∩ prod t t ∈ U) :
    hull M K W a c ∩ U = c := by
  have sub := (countable_parts hc).2
  ext y
  constructor
  · intro k
    obtain ⟨w,hy⟩ := mem_inter.mp k
    obtain ⟨_,f,hf,q,x,hx,b⟩ := mem_sep.mp w
    obtain ⟨t,ht,i,o⟩ := e _ (sub hx) _ hy
    have z := d (mem_inter.mpr ⟨r _ hf _ (j ht),l _ ht _ (s.old ((countable_parts ha).2 hf))⟩)
    exact h.2.2 _ z _ hx _ hy (mem_inter.mpr ⟨b,pair_mem_prod.mpr ⟨i,o⟩⟩)
      (fun _ _ v => isFunc_unique (book_iff.mp q).2 (mem_inter.mp v).1 b)
  intro k
  have m := u (sub k)
  exact mem_inter.mpr ⟨mem_sep.mpr ⟨s.sub m,_,p.1,s.identity,_,k,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨m,m⟩,rfl⟩⟩,sub k⟩


theorem control (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (u : Levels M U) (t : ClosedUnbounded M U T) :
    ∃ D ∈ CountableIn M U, ∀ c ∈ CountableIn M U, Basic U c → D ⊆ c → c ∈ T := by
  obtain ⟨δ,l,sk⟩ := unb _ (m.1.rankOrdinal u.member)
  let K := rankIn M δ
  have uk := rankIn_iff.mpr ⟨u.member,l⟩
  have b : U ⊆ K := inside m.1 sk uk
  obtain ⟨W,s,uw⟩ := stage_exists m unb (m.1.rank_mem sk.2.1.1) (Magidor.cut m.1 sk) u.member
  obtain ⟨J,hj,e,q⟩ := u.fragments
  have jw := count_mono hj (show U ⊆ W from fun _ k => s.sub (b k))
  obtain ⟨A,z,w⟩ := ((s.prepare.and s (restricts s)).and s (s.contains jw)).and s (s.maintain uw t)
  obtain ⟨a,ha,_⟩ := z.cofinal _ (Fixed.empty_count m.1)
  obtain ⟨⟨⟨p,r⟩,j⟩,_⟩ := w _ ha
  refine ⟨_,trace_count m.1 (z.domain ha) u.member,?_⟩
  intro c hc h d
  have pair : prod c c ⊆ c := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    exact h.2.1 _ hx _ hy
  have v : a ⊆ hull M K W a c := by
    intro y hy
    obtain ⟨f,hf,k,g⟩ := p.2.1 _ hy
    exact mem_sep.mpr ⟨(countable_parts (z.domain ha)).2 hy,_,hf,k,_,h.1,g _ s.small.empty⟩
  have y := z.stays _ ha _ (count_mono hc b) pair v
  have k := (w _ y).2
  rwa [h.trace s b hc (z.domain ha) p d r j e q] at k

end
end UniversalDet.Foundations.Poveda
