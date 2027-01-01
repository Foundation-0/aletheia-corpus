import Foundations.TowerReflect

/-! Single-step capture with a prescribed terminal club. The ambient
set U may be larger than the tower. A new sample end extends the old
one on each old small support. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}

theorem closed_on (m : ModelsZFC M) (hu : U ∈ M) (hp : p ∈ U)
    (hf : F ∈ M) (u : UniqueValues F) :
    ∃ C, ClosedUnbounded M U C ∧ ∀ b ∈ C, p ∈ b ∧
      ∀ x ∈ b, ∀ y ∈ U, pair x y ∈ F → y ∈ b := by
  let V := CountableIn M U
  let S := filterPairs (prod (prod U U) V) fun q c =>
    ∃ x ∈ U, ∃ z ∈ U, q = pair x z ∧ ∀ y ∈ U, pair x y ∈ F → y ∈ c
  have hs : S ∈ M := by
    let i := fun j : Fin 2 => some (some (some j))
    have k : InModel M ![U,F] := by intro j; fin_cases j; exact hu; exact hf
    apply table_mem m.1 (m.1.product (m.1.product hu hu) (countable_in m.1 hu)) _ k _
      (fun _ v => ∃ x ∈ v (i 0), ∃ z ∈ v (i 0), v (some none) = pair x z ∧
        ∀ y ∈ v (i 0), pair x y ∈ v (i 1) → y ∈ v none)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have ep := adjoin_countable m.1 hu (Fixed.empty_count m.1) hp
  obtain ⟨C,h,k⟩ := witnesses m hu ep hs (by
    intro x hx z hz
    have q : ∃ c ∈ V, ∀ y ∈ U, pair x y ∈ F → y ∈ c := by
      by_cases w : ∃ y ∈ U, pair x y ∈ F
      · obtain ⟨y,hy,e⟩ := w
        exact ⟨_,adjoin_countable m.1 hu (Fixed.empty_count m.1) hy,
          fun _ _ t => mem_insert_iff.mpr (.inl (u t e))⟩
      exact ⟨_,ep,fun _ l t => (w ⟨_,l,t⟩).elim⟩
    obtain ⟨c,hc,w⟩ := q
    exact ⟨_,hc,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hx,hz⟩,hc⟩,
      _,hx,_,hz,rfl,w⟩⟩)
  refine ⟨_,h.toClosedUnbounded,?_⟩
  intro b hb
  obtain ⟨t,w⟩ := k _ hb
  refine ⟨t (mem_insert _ _),?_⟩
  intro x hx y hy l
  obtain ⟨c,_,e,s⟩ := w x hx x hx
  obtain ⟨_,_,_,_,_,r,g⟩ := pair_filterPairs.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  exact s (g _ hy l)

def Captures (M b p : Z) :=
  p ∈ b ∧ ∃ X ∈ M, ∃ A ∈ M, p = pair X A ∧ ∃ t ∈ A, Restricts X b t

def EndExtends (K a b : Z) :=
  (∀ x ∈ a, x ∈ b) ∧ ∀ X ∈ a, X ∈ K → ∀ x ∈ b, x ∈ X → x ∈ a

def Good (M K D C a : Z) :=
  ∃ b ∈ C, EndExtends K a b ∧ ∃ p ∈ D, Captures M b p

theorem good_code (k d c a : ι) :
    Expressible (fun W v => Good W (v k) (v d) (v c) (v a)) := by
  unfold Good EndExtends Captures Restricts
  firstOrder

def DenseSet (M : Z) (κ : Ord) (D : Z) :=
  ∀ p ∈ space M κ, ∃ q ∈ D, relates (order M κ) q p

theorem hit_good (m : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hu : U ∈ M) (s : rankIn M κ ⊆ U) (d : DenseSet M κ D)
    (c : ClosedUnbounded M U C) (t : Positive M U A) :
    ∃ a ∈ A, Good M (rankIn M κ) D C a := by
  obtain ⟨X,B,j,w⟩ := mirror m.1 sk unb hu s t
  have h := w.positive.condition m.1 sk w.small
  obtain ⟨p,hp,r⟩ := d _ h
  have k := (base m.1 sk.2.1.1).left r
  have pi : p ∈ U := s (mem_sep.mp k).1
  obtain ⟨Y,hy,E,rfl,e⟩ := unpack m.1 k
  obtain ⟨l,z⟩ := (below m.1 k h).mp r
  have sy : Y ⊆ U := fun _ a => s (inside m.1 sk hy a)
  obtain ⟨T,v,o⟩ := closed_on m hu pi w.graph (isFunc_unique w.maps)
  obtain ⟨b,hb,g⟩ := ((e.lift m (low hy) hu sy).thin m hu v).meets _ c
  obtain ⟨f,pb⟩ := o _ (mem_inter.mp g).2
  have be := (pull_iff (c.domain hb)).mp (mem_inter.mp g).1
  have bx : b ∩ X ∈ B := trace_trace l ▸ z _ be
  refine ⟨_,w.direct _ bx,_,hb,⟨?_,?_⟩,_,hp,f,_,low hy,_,e.member,rfl,_,be,trace⟩
  · intro y a
    obtain ⟨i,rfl⟩ := mem_range.mp a
    obtain ⟨ib,ix⟩ := mem_inter.mp i.property
    have r := pair_graphOn.mpr (And.intro ix (show j i.val = j i.val from rfl))
    exact pb _ ib _ (pair_mem_prod.mp (w.maps.1 r)).2 r
  intro Y a y x b' q
  obtain ⟨i,rfl⟩ := mem_range.mp a
  obtain ⟨ix,r⟩ := w.reflects _ (mem_inter.mp i.property).2 y _ q
  exact mem_range.mpr ⟨⟨_,mem_inter.mpr ⟨b',ix⟩⟩,r⟩

theorem capture (m : ModelsZFC M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hu : U ∈ M) (s : rankIn M κ ⊆ U) (hd : D ∈ M) (d : DenseSet M κ D)
    (c : ClosedUnbounded M U C) :
    ∃ T, ClosedUnbounded M U T ∧ ∀ a ∈ T,
      ∃ b ∈ C, EndExtends (rankIn M κ) a b ∧ ∃ p ∈ D, Captures M b p := by
  let K := rankIn M κ
  let A := (CountableIn M U).sep fun a => ¬ Good M K D C a
  have h : A ∈ M := (good_code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).neg.sep
    m.1 (countable_in m.1 hu) ![K,D,C] (by
      intro i; fin_cases i; exact m.1.rank_mem sk.2.1.1; exact hd; exact c.member)
  obtain ⟨T,t,k⟩ := miss h (show A ⊆ CountableIn M U from sep_subset) (by
    intro r
    obtain ⟨a,ha,l⟩ := hit_good m sk unb hu s d c r
    exact (mem_sep.mp ha).2 l)
  refine ⟨_,t,?_⟩
  intro a ha
  by_contra l
  exact k _ ha (mem_sep.mpr ⟨t.domain ha,l⟩)

end
end UniversalDet.Foundations.Tower
