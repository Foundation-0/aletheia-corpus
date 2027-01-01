import Continuum.FiniteClosure
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

def IsUnion (A B : Z) :=
  (∀ x ∈ B, ∃ y ∈ A, x ∈ y) ∧ ∀ y ∈ A, ∀ x ∈ y, x ∈ B

theorem union_iff : IsUnion A B ↔ B = ⋃₀ A := by
  constructor
  · intro w
    ext x
    rw [mem_sUnion]
    exact ⟨w.1 _,fun ⟨y,i,j⟩ => w.2 _ i _ j⟩
  rintro rfl
  exact ⟨fun _ i => mem_sUnion.mp i,fun _ i _ j => mem_sUnion.mpr ⟨_,i,j⟩⟩

def FiniteTest (M : Z) :=
  (∃ x ∈ M, ∀ y ∈ x, ¬ y = y) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∃ t ∈ M, x ∈ t ∧ y ∈ t ∧ ∀ z ∈ t, z = x ∨ z = y) ∧
  (∀ A ∈ M, ∃ B ∈ M, IsUnion A B) ∧
  (∀ A ∈ M, ∃ B ∈ M, ∀ x ∈ M, x ∈ B ↔ ∀ y ∈ x, y ∈ A) ∧
  (∃ x ∈ M, Seed.Omega x) ∧
  (∀ A ∈ M, ∀ B ∈ M, ∃ C ∈ M, (∀ z ∈ C, ∃ i ∈ A, ∃ j ∈ B, z = pair i j) ∧
    ∀ i ∈ A, ∀ j ∈ B, pair i j ∈ C) ∧
  (∀ A ∈ M, (∀ x ∈ A, ∃ y ∈ x, y = y) →
    ∃ B ∈ M, IsUnion A B ∧ ∃ f ∈ M, IsFunc A B f ∧
      ∀ x ∈ A, ∀ y ∈ B, pair x y ∈ f → y ∈ x) ∧ Operations M

theorem finite_code : Expressible (fun M (_ : ι → Z) => FiniteTest M) := by
  unfold FiniteTest IsUnion Seed.Omega Listing.OrdinalTest Limit.NoLast
  refine Expressible.conj ?_ (Expressible.conj ?_ (Expressible.conj ?_ (Expressible.conj ?_
    (Expressible.conj ?_ (Expressible.conj ?_ (Expressible.conj ?_ operations_code))))))
  all_goals firstOrder

structure Basic (M : Z) : Prop where
  trans : M.IsTransitive
  empty : (∅ : Z) ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x,y} : Z) ∈ M
  union : ∀ A ∈ M, ⋃₀ A ∈ M
  power : ∀ A ∈ M, space M A ∈ M
  infinity : ZFSet.omega ∈ M
  product : ∀ {A B : Z}, A ∈ M → B ∈ M → prod A B ∈ M
  ac : ChoiceIn M
  ops : Operations M

theorem finite_of_zfc (m : ModelsZFC M) : FiniteTest M := by
  refine ⟨⟨_,m.1.empty,fun _ i => (notMem_empty _ i).elim⟩,?_,
    fun _ a => ⟨_,m.1.union _ a,union_iff.mpr rfl⟩,?_,
    ⟨_,m.1.omega_mem,Seed.omega_iff.mpr rfl⟩,?_,?_,operations m.1⟩
  · intro x a y b
    exact ⟨_,m.1.pair _ a _ b,mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),
      fun _ h => mem_pair.mp h⟩
  · intro A a
    exact ⟨_,m.1.power _ a,fun _ i =>
      ⟨fun j _ k => (in_space.mp j).1 k,fun j => in_space.mpr ⟨fun _ k => j _ k,i⟩⟩⟩
  · intro A a B b
    exact ⟨_,m.1.product a b,fun _ i => mem_prod.mp i,fun _ i _ j => pair_mem_prod.mpr ⟨i,j⟩⟩
  intro A a ne
  obtain ⟨f,h,g,v⟩ := m.2 _ a (fun x i => by obtain ⟨y,j,_⟩ := ne _ i; exact ⟨y,j⟩)
  exact ⟨_,m.1.union _ a,union_iff.mpr rfl,f,h,g,fun _ i _ _ => v _ i _⟩

theorem basic (t' : M.IsTransitive) (w : FiniteTest M) : Basic M := by
  obtain ⟨⟨x,h,e⟩,p,u,v,⟨i,j,k'⟩,b',c,z'⟩ := w
  refine ⟨t',?_,?_,?_,?_,?_,?_,?_,z'⟩
  · have eq : x = ∅ := ZFSet.ext fun _ =>
      ⟨fun i => (e _ i rfl).elim,fun i => (notMem_empty _ i).elim⟩
    exact eq ▸ h
  · intro a i' b j'
    obtain ⟨D,l,r',s',m⟩ := p _ i' _ j'
    have eq : D = ({a,b} : Z) := ZFSet.ext fun _ =>
      ⟨fun i => mem_pair.mpr (m _ i),fun i => (mem_pair.mp i).elim
        (fun q => q.symm ▸ r') (fun q => q.symm ▸ s')⟩
    exact eq ▸ l
  · intro A a
    obtain ⟨B,l,r⟩ := u A a
    exact union_iff.mp r ▸ l
  · intro A a
    obtain ⟨B,l,r⟩ := v A a
    have eq : B = space M A := by
      ext y
      rw [in_space]
      exact ⟨fun i => ⟨fun _ q => (r _ (t' _ l i)).mp i _ q,t' _ l i⟩,
        fun i => (r _ i.2).mpr (fun _ q => i.1 q)⟩
    exact eq ▸ l
  · exact omegaZ_eq ▸ Seed.omega_iff.mp k' ▸ j
  · intro A B a b
    obtain ⟨D,l,r,s⟩ := b' _ a _ b
    have eq : D = prod A B := by
      ext y
      refine ⟨fun i => mem_prod.mpr (r _ i),?_⟩
      intro i
      obtain ⟨_,q,_,t,rfl⟩ := mem_prod.mp i
      exact s _ q _ t
    exact eq ▸ l
  intro A a ne
  obtain ⟨B,_,l,F,o,f',m⟩ := c A a (fun x i => by obtain ⟨y,k⟩ := ne _ i; exact ⟨y,k,rfl⟩)
  obtain rfl := union_iff.mp l
  exact ⟨F,o,f',fun _ i _ q => m _ i _ (pair_mem_prod.mp (f'.1 q)).2 q⟩
end
end CanonicalContinuum.Validation
