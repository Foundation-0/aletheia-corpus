import V3Transfer.Press
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

def graphBad (J i F : Z) :=
  (∀ x ∈ J, ∃ y ∈ i, pair x y ∈ F) ∧
  (∀ x ∈ J, ∀ y ∈ i, ∀ z ∈ i, pair x y ∈ F → pair x z ∈ F → y = z) ∧
  (∀ z ∈ i, ∃ x ∈ J, ∃ y ∈ i, pair x y ∈ F ∧ ∀ t ∈ z, t ∈ y)

def valueAt (D E i x y : Z) := ∃ F ∈ D, pair i F ∈ E ∧ pair x y ∈ F ∧ y ∈ i

theorem no_bad (m : ModelsZFC M) (h : I ∈ M) (ord : I.IsOrdinal) (u : OrdNormal M I U)
    (a : A ∈ U) (d : D ∈ M) (j : J ∈ I)
    (e : ∀ i ∈ A, ∃ F ∈ D, graphBad J i F) : False := by
  have m₀ := m.1
  have k := u.internal
  have p := m₀.trans _ h j
  have x := (u.toIsMeasure.parts a).1
  obtain ⟨E,t,q,r⟩ := choose m x d (f := fun i F => graphBad J i F)
    (by unfold Pred₂ graphBad; zf) e
  have unq (i y z w) (l : w ∈ J) (v : valueAt D E i w y) (g : valueAt D E i w z) : y = z := by
    obtain ⟨F,_,n,b,c⟩ := v
    obtain ⟨H,_,n',b',c'⟩ := g
    obtain rfl := isFunc_unique q n n'
    exact (r _ _ n).2.1 _ l _ c _ c' b b'
  let φ := fun (x i : Z) => x ∈ J → ∃ y ∈ I, valueAt D E i x y ∧
    ∃ S ∈ U, ∀ w ∈ S, valueAt D E w x y
  have w (x) (_l : x ∈ I) : ∃ S ∈ U, ∀ i ∈ S, φ x i := by
    by_cases y : x ∈ J
    · have c (i) (v : i ∈ A) : ∃ z ∈ i, valueAt D E i x z := by
        obtain ⟨F,n,_⟩ := q.2 _ v
        obtain ⟨z,b,k⟩ := (r _ _ n).1 _ y
        exact ⟨_,b,_,(pair_mem_prod.mp (q.1 n)).2,n,k,b⟩
      obtain ⟨z,i,S,b,g⟩ := press m h u (φ := fun z i => valueAt D E i x z)
        (by unfold Pred₂ valueAt; have l := m₀.trans _ p y; zf) a c
      exact ⟨_,b,fun _ n _ => ⟨_,i,g _ n,_,b,g⟩⟩
    exact ⟨_,a,fun _ _ z => (y z).elim⟩
  obtain ⟨S,s,v⟩ := simultaneous m h u (φ := φ) (by unfold Pred₂ φ valueAt; zf) w
  have b := u.inter _ (u.inter _ a _ s) _ (u.tails _ j)
  obtain ⟨i,z⟩ := u.toIsMeasure.nonempty b
  obtain ⟨n,c,y⟩ := two u b (u.tails _ ((u.toIsMeasure.parts b).2 z))
  have g := (mem_inter.mp (mem_inter.mp c).1).1
  obtain ⟨F,l,_⟩ := q.2 _ g
  obtain ⟨x,x₀,Y,b₀,f₀,e₀⟩ := (r _ _ l).2.2 _ (mem_sep.mp y).2
  have get (i) (z : i ∈ (A ∩ S) ∩ I.sep (fun n => J ∈ n)) : φ x i :=
    v _ (mem_inter.mp (mem_inter.mp z).1).2 _ ((ord.mem ((u.toIsMeasure.parts b).2 z)).mem_trans
      x₀ (mem_sep.mp (mem_inter.mp z).2).2)
  obtain ⟨X,_,v₁,D₁,d₁,r₁⟩ := get _ z x₀
  obtain ⟨Z₁,_,v₂,D₂,d₂,r₂⟩ := get _ c x₀
  obtain ⟨i',l₁,l₂⟩ := two u d₁ d₂
  obtain rfl := unq _ _ _ _ x₀ (r₁ _ l₁) (r₂ _ l₂)
  obtain rfl := unq _ X Y _ x₀ v₂ ⟨_,(pair_mem_prod.mp (q.1 l)).2,l,f₀,b₀⟩
  obtain ⟨_,_,_,_,j⟩ := v₁
  exact mem_irrefl X (e₀ _ j)

theorem regular_set (m : ModelsZFC M) (b : Omega.Big M κ) (u : OrdNormal M Λ U) :
    ∃ S ∈ U, ∀ α < κ, α.toZFSet ∈ S → CardinalIn M α ∧ RegularBound M α := by
  have m₀ := m.1
  have h := b.card.1
  have ord := isOrdinal_toZFSet κ
  let D := powers M (prod Λ Λ)
  have d : D ∈ M := m₀.power _ (m₀.product h h)
  let φ := fun (J i : Z) => ∃ F ∈ D, graphBad J i F
  let A := (Λ).sep (fun i => ∃ J ∈ i, φ J i)
  have a : A ∈ M := Rel.sep m₀ h (by unfold φ graphBad; zf)
  have bad : A ∉ U := by
    intro t
    obtain ⟨J,j,S,s,e⟩ := press m h u (φ := φ) (by unfold Pred₂ φ graphBad; zf)
      t (fun _ k => (mem_sep.mp k).2)
    exact no_bad m h ord u s d j e
  refine ⟨_,(u.decides _ (mem_powers.mpr ⟨a,fun _ p => (mem_sep.mp p).1⟩)).resolve_left bad,?_⟩
  intro α i k
  have x := Ordinal.toZFSet_mem_toZFSet_iff.mpr i
  have good (β) (j : β < α) (F) (f : F ∈ M) (q : IsFunc β.toZFSet α.toZFSet F)
      (y : ∀ z ∈ α.toZFSet, ∃ p ∈ β.toZFSet, ∃ t ∈ α.toZFSet, pair p t ∈ F ∧ ∀ w ∈ z, w ∈ t) :
      False := by
    have e : F ∈ D := by
      refine mem_powers.mpr ⟨f,?_⟩
      intro c l
      obtain ⟨_,n,_,r,rfl⟩ := mem_prod.mp (q.1 l)
      exact pair_mem_prod.mpr ⟨sub (j.trans i).le n,sub i.le r⟩
    exact (mem_sdiff.mp k).2 (mem_sep.mpr ⟨x,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr j,_,e,
      (isFunc_iff.mp q).2.2, fun _ _ _ _ _ _ l r => isFunc_unique q l r,y⟩)
  refine ⟨⟨b.low m₀ i,?_⟩,?_⟩
  · rintro β j ⟨F,f,q,c⟩
    apply good β j F f q
    intro z t
    obtain ⟨p,y,w⟩ := c _ t
    exact ⟨_,y,_,t,w,fun _ p => p⟩
  intro β j F f q
  by_contra! g
  apply good β j F f q
  intro z t
  obtain ⟨γ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  obtain ⟨p,y,n,r,d⟩ := g γ l
  have e := (pair_mem_prod.mp (q.1 r)).2
  obtain ⟨δ,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp e
  exact ⟨_,y,_,e,r,fun _ k => sub (le_of_not_ge (fun l => d (sub l))) k⟩

def smallPower (I D E j i : Z) :=
  ∃ a ∈ i, ∃ F ∈ E,
    (∀ p ∈ F, ∃ y ∈ a, ∃ x ∈ D, p = pair y x ∧ ∀ z ∈ x, z ∈ j) ∧
    (∀ y ∈ a, ∀ x ∈ D, ∀ w ∈ D, pair y x ∈ F → pair y w ∈ F → x = w) ∧
    (∀ x ∈ D, (∀ z ∈ x, z ∈ j) → ∃ y ∈ a, pair y x ∈ F) ∧ j ∈ I

theorem power_set (m : ModelsZFC M) (b : Omega.Big M κ) (u : OrdNormal M Λ U) :
    ∃ S ∈ U, ∀ α < κ, α.toZFSet ∈ S → PowerBound M α := by
  have t := limit_power m b u
  have h := b.card.1
  have m₀ := m.1
  let D := powers M Λ
  let E := powers M (prod Λ D)
  have d : D ∈ M := m₀.power _ h
  have e : E ∈ M := m₀.power _ (m₀.product h d)
  have w (j) (l : j ∈ Λ) : ∃ S ∈ U, ∀ i ∈ S, smallPower Λ D E j i := by
    obtain ⟨β,g,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
    obtain ⟨α,k,F,f,q,r⟩ := t β g
    have y : powers M β.toZFSet ⊆ D := by
      intro X c
      exact mem_powers.mpr ⟨(mem_powers.mp c).1,fun _ p => sub g.le ((mem_powers.mp c).2 p)⟩
    have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr k
    have n : F ∈ E := by
      refine mem_powers.mpr ⟨f,?_⟩
      intro p z
      obtain ⟨_,o,_,x,rfl⟩ := mem_prod.mp (q.1 z)
      exact pair_mem_prod.mpr ⟨sub k.le o,y x⟩
    refine ⟨_,u.tails _ a,fun _ c => ⟨_,(mem_sep.mp c).2,_,n,?_,
      fun _ _ _ _ _ _ x y => isFunc_unique q x y,?_,l⟩⟩
    · intro p z
      obtain ⟨_,o,_,x,rfl⟩ := mem_prod.mp (q.1 z)
      exact ⟨_,o,_,y x,rfl,fun _ i => (mem_powers.mp x).2 i⟩
    exact fun _ x q => r _ (mem_powers.mpr ⟨(mem_powers.mp x).1,fun _ k => q _ k⟩)
  obtain ⟨S,s,z⟩ := simultaneous m h u (φ := smallPower Λ D E)
    (by unfold Pred₂ smallPower; zf) w
  refine ⟨_,s,?_⟩
  intro α l k β j
  obtain ⟨a,p,F,f,o,q,r,_⟩ := z _ k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr j)
  obtain ⟨γ,i,rfl⟩ := Ordinal.mem_toZFSet_iff.mp p
  have y : powers M β.toZFSet ⊆ D := by
    intro X c
    exact mem_powers.mpr ⟨(mem_powers.mp c).1,fun _ t => sub (j.trans l).le ((mem_powers.mp c).2 t)⟩
  have v : F ⊆ prod γ.toZFSet (powers M β.toZFSet) := by
    intro x n
    obtain ⟨_,g,_,l,rfl,t⟩ := o x n
    exact pair_mem_prod.mpr ⟨g,mem_powers.mpr ⟨(mem_powers.mp l).1,fun _ n => t _ n⟩⟩
  refine ⟨_,i,Columns.total m₀ (b.low m₀ (i.trans l)) (m₀.power _ (b.low m₀ (j.trans l)))
    ⟨_,empty_space m₀ _⟩ (m₀.trans _ e f) ?_ ?_⟩
  · intro a x z p t
    obtain ⟨a',x'⟩ := pair_mem_prod.mp (v p)
    exact q _ a' _ (y x') _ (y (pair_mem_prod.mp (v t)).2) p t
  exact fun _ c => r _ (y c) (fun _ n => (mem_powers.mp c).2 n)

def Inacc (M : Z) (κ : UniversalDet.Ord) := Omega.Big M κ ∧ PowerBound M κ

theorem many_inacc (m : ModelsZFC M) (h : Cutoffs.Measurable M κ) (l : α < κ) :
    ∃ γ, α < γ ∧ γ < κ ∧ Inacc M γ := by
  have b := (measurable_large m h).1
  obtain ⟨U,u⟩ := Expanded.Normalize.normal m h
  obtain ⟨S,s,p⟩ := regular_set m b u
  obtain ⟨T,t,q⟩ := power_set m b u
  obtain ⟨i,k,r⟩ := two u (u.inter _ s _ t)
    (u.inter _ (u.tails _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) _
      (u.tails _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr b.uncountable)))
  obtain ⟨a,d⟩ := mem_inter.mp k
  obtain ⟨γ,j,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((u.toIsMeasure.parts s).2 a)
  obtain ⟨x,y⟩ := mem_inter.mp r
  obtain ⟨c,e⟩ := p _ j a
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mp (mem_sep.mp x).2,j,
    ⟨c,Ordinal.toZFSet_mem_toZFSet_iff.mp (mem_sep.mp y).2,e⟩,q _ j d⟩

end
end V3Transfer
