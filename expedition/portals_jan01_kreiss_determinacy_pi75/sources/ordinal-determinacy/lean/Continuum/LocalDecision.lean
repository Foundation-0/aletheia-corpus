import Continuum.LocalIndex
namespace CanonicalContinuum.Gap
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

def Consumes (I J D R F G E : Z) :=
  ∀ i ∈ I, ∀ j ∈ J, pair i j ∈ R ↔
    ∃ x ∈ D, ∃ y ∈ D, pair x y ∈ E ∧ pair i x ∈ F ∧ pair j y ∈ G

def Test (V K L D U R : Z) := ∃ C ∈ V, Stable V K L C ∧
  ∀ I ∈ C, ∀ J ∈ C, ∀ F ∈ V, ∀ G ∈ V, Sorted I D F → Sorted J D G →
    ∃ E ∈ U, Consumes I J D R F G E

theorem accepts (i₁ : Index M M I D f₁) (i₂ : Index M M J D f₂) (R : Z) :
    Consumes I J D R (graphOn I f₁) (graphOn J f₂)
      (forward D I J (graphOn I f₁) (graphOn J f₂) R) := by
  intro i u j v
  have a := i₁.into i u
  have b := i₂.into j v
  have f' : pair i (f₁ i) ∈ graphOn I f₁ := pair_graphOn.mpr ⟨u,rfl⟩
  have g' : pair j (f₂ j) ∈ graphOn J f₂ := pair_graphOn.mpr ⟨v,rfl⟩
  constructor
  · intro p
    exact ⟨_,a,_,b,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨a,b⟩,i,u,j,v,p,f',g'⟩,f',g'⟩
  rintro ⟨x,_,y,_,r',t',p⟩
  obtain ⟨_,a,w,b,c,l,s',q⟩ := pair_filterPairs.mp r'
  have f := i₁.inj a w i u ((pair_graphOn.mp s').2.symm.trans (pair_graphOn.mp t').2)
  have g := i₂.inj b c j v ((pair_graphOn.mp q).2.symm.trans (pair_graphOn.mp p).2)
  exact f ▸ g ▸ l

theorem Consumes.restrict (c : Consumes I J D R F G E)
    (m : ModelsZF M) (d : D ∈ M) (a' : I ∈ M) (b' : J ∈ M)
    (f' : F ∈ M) (g' : G ∈ M) (h : E ∈ M) : R ∩ prod I J ∈ M := by
  have eq : R ∩ prod I J = backward D I J F G E := by
    ext z
    constructor
    · intro k'
      obtain ⟨p,q⟩ := mem_inter.mp k'
      obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp q
      exact pair_filterPairs.mpr ⟨q,(c i u j v).mp p⟩
    intro k'
    have s : z ∈ prod I J := by
      unfold backward filterPairs at k'
      exact (mem_sep.mp k').1
    obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp s
    exact mem_inter.mpr ⟨(c i u j v).mpr (pair_filterPairs.mp k').2,s⟩
  rw [eq]
  exact backward_mem m d a' b' f' g' h

local notation "Z₁" => space M (prod δ.toZFSet δ.toZFSet)

theorem actual_index (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (a' : I ∈ actual M V α.toZFSet Λ) :
    ∃ f, Index M M I δ.toZFSet f ∧ Sorted I δ.toZFSet (graphOn I f) := by
  obtain ⟨p,q⟩ := mem_inter.mp a'
  have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
  exact sorted_index v.1 l.card.1 r m.base m.sub (in_space.mp p).2 (in_space.mp p).1
    ((listed_iff v.1 l.card.1 n).mp q).2.2

theorem check (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (d : δ.toZFSet ∈ M) (a' : α.toZFSet ∈ M)
    (h : R ∈ M) : Test V α.toZFSet Λ δ.toZFSet Z₁ R := by
  have t' := actual_stable v l m a'
  refine ⟨_,t'.1.1,t',?_⟩
  intro I i' J j' F _ G _ u₁ u₂
  obtain ⟨f,i₁,v₁⟩ := actual_index v l r m i'
  obtain ⟨g,i₂,v₂⟩ := actual_index v l r m j'
  rw [sorted_unique (isOrdinal_toZFSet δ) u₁ v₁,sorted_unique (isOrdinal_toZFSet δ) u₂ v₂]
  have k := (in_space.mp (mem_inter.mp i').1).2
  have p := (in_space.mp (mem_inter.mp j').1).2
  exact ⟨_,in_space.mpr ⟨by unfold forward filterPairs; exact sep_subset,
    forward_mem m.base.1 d k p i₁.source i₂.source h⟩,accepts i₁ i₂ R⟩
end
end CanonicalContinuum.Gap
