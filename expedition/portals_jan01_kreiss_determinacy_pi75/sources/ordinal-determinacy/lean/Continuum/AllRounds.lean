import Continuum.AllCovers
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap

def rounds (V I S D X : Z) :=
  filterPairs (prod (histories V I D) D) fun F Y => ∀ E ∈ S, Step I E D X F Y

theorem rounds_mem (v : ModelsZF V) (l : I ∈ V) (a' : S ∈ V) (b' : D ∈ V) (u : X ∈ V) :
    rounds V I S D X ∈ V := by
  let w := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 4))) → Z) =>
    ∀ E ∈ r (w 1), Step (r (w 0)) E (r (w 2)) (r (w 3)) (r (some none)) (r none)) := by
    unfold Gap.Step; firstOrder
  have m : InModel V ![I,S,D,X] := by intro n; fin_cases n; exact l; exact a'; exact b'; exact u
  have t' := v.product (histories_mem v l b') b'
  obtain ⟨φ,c⟩ := e
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

theorem System.iterate (c : System V Λ K D S) (v : ModelsZFC V) (l : Λ ∈ V)
    (x' : X ∈ D) : ∃ F ∈ V, IsFunc Λ D F ∧ ∀ E ∈ S, Chain K Λ E D X F := by
  have h := rounds_mem v.1 l c.index c.members (v.1.trans _ c.members x')
  have co (i) (i' : i ∈ Λ) (F) (m : F ∈ V) (f' : IsFunc i D F) :
      ∃ Y ∈ D, pair F Y ∈ rounds V Λ S D X := by
    have r := in_histories ((isOrdinal_toZFSet κ).isTransitive _ i') m f'
    by_cases a : ∃ j ∈ Λ, ∃ Z ∈ D, pair j Z ∈ F
    · obtain ⟨Y,b',p⟩ := c.reach v l (c.joined _ m (isFunc_unique f'))
      refine ⟨Y,b',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,b'⟩,?_⟩⟩
      intro E e
      obtain ⟨Z,q,u,w⟩ := p _ e
      refine ⟨Z,q,w,?_,fun n => (n a).elim⟩
      exact fun j t W y g _ z => u _ (mem_sep.mpr
        ⟨(in_space.mp (c.bound y)).1 z,j,t,W,y,g,z⟩)
    obtain ⟨Y,b',p⟩ := c.reach v l x'
    refine ⟨Y,b',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,b'⟩,?_⟩⟩
    intro E e
    obtain ⟨Z,q,u,w⟩ := p _ e
    exact ⟨Z,q,w,fun j t W y g => (a ⟨j,t,W,y,g⟩).elim,fun _ => u⟩
  obtain ⟨F,m,f',q⟩ := history v l _ c.members _ h co
  exact ⟨F,m,f',fun _ e => ⟨f',fun _ j _ y => (pair_filterPairs.mp (q _ j _ y)).2 _ e⟩⟩

def Reflects (V I E H : Z) :=
  ∀ A ∈ V, (∃ i ∈ I, ∃ f ∈ V, Approx.Surjects i A f) →
    ∃ Z ∈ E, H ∩ A = Z ∩ A

theorem System.approximate (c : System V Λ K D S) (v : ModelsZFC V) (l : Omega.Big V κ)
    (k : K ∈ V) (x' : X ∈ D) :
    ∃ H ∈ D, X ⊆ H ∧ ∀ E ∈ S, Reflects V Λ E H := by
  obtain ⟨F,m,f',p⟩ := c.iterate v l.card.1 x'
  obtain ⟨E,e⟩ := c.active
  refine ⟨_,c.joined _ m (isFunc_unique f'),(p _ e).seed l (in_space.mp (c.bound x')).1,?_⟩
  intro U u A a' s'
  obtain ⟨i,q,g,r,b⟩ := s'
  obtain ⟨α,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp q
  obtain ⟨j,h,w⟩ := bounded_trace v l k c.members m a' (show Short V κ A from ⟨α,t,g,r,b⟩)
  obtain ⟨Y,d,y⟩ := (isFunc_iff.mp f').2.2 _ h
  obtain ⟨Z,z,r',s,_⟩ := (p _ u).step _ h _ y
  refine ⟨Z,z,?_⟩
  ext x
  rw [mem_inter,mem_inter]
  constructor
  · rintro ⟨hx,ax⟩
    obtain ⟨i,l',B,n,t',q⟩ := w _ ax hx
    exact ⟨s _ ((isOrdinal_toZFSet κ).isTransitive _ h l') B n (take_pair.mpr ⟨t',l'⟩) _ q,ax⟩
  exact fun a => ⟨mem_sep.mpr ⟨(in_space.mp (c.bound d)).1 (r' _ a.1),j,h,Y,d,y,r' _ a.1⟩,a.2⟩
end
end CanonicalContinuum.Width
