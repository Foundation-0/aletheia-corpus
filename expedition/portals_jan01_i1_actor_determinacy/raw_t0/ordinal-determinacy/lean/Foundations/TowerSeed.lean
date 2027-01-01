import Foundations.TowerUltra

/-! Normality in the generic and the all-generics characterization
of the ground club filter. This is the seed calculation before taking
a well-founded collapse. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

def choices (M X A F : Z) :=
  (prod ({X} : Z) ((CountableIn M X).powerset ∩ M)).sep fun p =>
    ∃ i ∈ X, ∃ b ∈ M, p = pair X b ∧ IsFiber A F i b

theorem choices_mem (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M) (hf : F ∈ M) :
    choices M X A F ∈ M := by
  have t : Expressible (fun W (v : Option (Fin 3) → Z) =>
    ∃ i ∈ v (some 0), ∃ b ∈ W, v none = pair (v (some 0)) b ∧
      IsFiber (v (some 1)) (v (some 2)) i b) := by
    unfold IsFiber
    firstOrder
  exact t.sep m (m.product (single m hx) (m.power _ (countable_in m hx))) ![X,A,F]
    (by intro i; fin_cases i; exact hx; exact ha; exact hf)

def lifted (X A F D : Z) := filterPairs (prod D X) fun a i =>
  ∃ b ∈ A, Restricts X a b ∧ pair b i ∈ F

theorem lifted_mem (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M) (hf : F ∈ M)
    (hd : D ∈ M) : lifted X A F D ∈ M := by
  let j := fun i : Fin 3 => some (some (some i))
  have h : InModel M ![X,A,F] := by intro i; fin_cases i; exact hx; exact ha; exact hf
  apply table_mem m (m.product hd hx) _ h _
    (fun _ v => ∃ b ∈ v (j 1), Restricts (v (j 0)) (v (some none)) b ∧ pair b (v none) ∈ v (j 2))
  · unfold Restricts
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Run.normal (u : Run M κ g) (h : pair X A ∈ g) (hf : F ∈ M)
    (k : ∀ a ∈ A, ∃ i ∈ a, pair a i ∈ F) : ∃ i ∈ X, pair X (fiber A F i) ∈ g := by
  have m := u.model.1
  obtain ⟨hx,t⟩ := u.parts h
  obtain ⟨p,hp,r⟩ := u.hit (choices_mem m (low hx) t.member hf) h (by
    intro q hq e
    obtain ⟨Y,hy,D,rfl,d⟩ := unpack m hq
    obtain ⟨s,w⟩ := (below m hq (u.gen.cond _ h)).mp e
    have l := lifted_mem m (low hx) t.member hf d.member
    obtain ⟨i,_,v⟩ := d.press u.model (low hy) l (by
      intro a ha
      obtain ⟨i,hi,z⟩ := k _ (w _ ha)
      exact ⟨_,(mem_inter.mp hi).1,pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨ha,(mem_inter.mp hi).2⟩,_,w _ ha,trace,z⟩⟩)
    obtain ⟨a,ha⟩ := v.exists u.model (low hy)
    have hi := (pair_mem_prod.mp (pair_filterPairs.mp (mem_sep.mp ha).2).1).2
    have hb := fiber_in m t.member hf (m.trans _ (low hx) hi)
    have side : fiber A F i ⊆ CountableIn M X := fun _ z => t.domain (mem_sep.mp z).1
    have proj : ∀ b ∈ fiber D (lifted X A F D) i, b ∩ X ∈ fiber A F i := by
      intro b hb
      obtain ⟨_,c,hc,g,r⟩ := pair_filterPairs.mp (mem_sep.mp hb).2
      rw [trace.unique g]
      exact mem_sep.mpr ⟨hc,r⟩
    have a' := v.condition m u.card hy
    have b' := (v.down u.model (low hx) (low hy) s hb side proj).condition m u.card hx
    have j : pair X (fiber A F i) ∈ choices M X A F :=
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
        mem_inter.mpr ⟨mem_powerset.mpr side,hb⟩⟩,_,hi,_,hb,rfl,isFiber_iff.mpr rfl⟩
    exact ⟨_,a',thin_below m a' hq (fun _ r => (mem_sep.mp r).1),
      _,j,(below m a' b').mpr ⟨s,proj⟩⟩)
  obtain ⟨i,hi,b,_,rfl,f⟩ := (mem_sep.mp hp).2
  exact ⟨_,hi,by rwa [← isFiber_iff.mp f]⟩

theorem criterion (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (sk : SupercompactIn M κ)
    (hx : X ∈ rankIn M κ) (ha : A ∈ M) (d : A ⊆ CountableIn M X) :
    (∀ g, Generic M (space M κ) (order M κ) g → pair X A ∈ g) ↔ OnClub M X A := by
  constructor
  · intro h
    have w := m.1.difference (countable_in m.1 (low hx)) ha
    have n : ¬ Positive M X (CountableIn M X \ A) := by
      intro e
      obtain ⟨g,gen,p⟩ := (base m.1 sk.2.1.1).through cnt (e.condition m.1 sk hx)
      have u : Run M κ g := ⟨m,sk,gen⟩
      exact (u.decides hx ha d).mp p (h _ gen)
    obtain ⟨C,c,l⟩ := miss w (fun _ e => (mem_sdiff.mp e).1) n
    refine ⟨_,c,?_⟩
    intro a k
    by_contra r
    exact l _ k (mem_sdiff.mpr ⟨c.domain k,r⟩)
  rintro ⟨C,c,s⟩ g gen
  have u : Run M κ g := ⟨m,sk,gen⟩
  exact u.larger (u.club hx c) ha d s

end
end UniversalDet.Foundations.Tower
