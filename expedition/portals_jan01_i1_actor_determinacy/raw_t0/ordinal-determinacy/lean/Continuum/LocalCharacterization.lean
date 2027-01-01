import Continuum.LocalDecision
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

local notation "Z₁" => space M (prod δ.toZFSet δ.toZFSet)

theorem rectangle_of_test (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (d : δ.toZFSet ∈ M) (a' : α.toZFSet ∈ M)
    (t' : Test V α.toZFSet Λ δ.toZFSet Z₁ R)
    (x' : X ∈ listed V α.toZFSet Λ) (y' : Y ∈ listed V α.toZFSet Λ) :
    ∃ I J, X ⊆ I ∧ Y ⊆ J ∧ R ∩ prod I J ∈ M := by
  obtain ⟨C,_,c,test⟩ := t'
  have w := actual_stable v l m a'
  obtain ⟨I,i',a,u⟩ := intersect v l (m.sub a') w c x'
  obtain ⟨J,j',b,z'⟩ := intersect v l (m.sub a') w c y'
  obtain ⟨f,i₁,v₁⟩ := actual_index v l r m i'
  obtain ⟨g,i₂,v₂⟩ := actual_index v l r m j'
  obtain ⟨E,e,p⟩ := test _ a _ b _ (m.sub i₁.source) _ (m.sub i₂.source) v₁ v₂
  exact ⟨I,J,u,z',p.restrict m.base.1 d (in_space.mp (mem_inter.mp i').1).2
    (in_space.mp (mem_inter.mp j').1).2 i₁.source i₂.source (in_space.mp e).2⟩

/-- A local recognition test for each relation on any ground ordinal.
No quantified inner models appear in the test. -/
theorem characterize (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (d : δ.toZFSet ∈ M) (a' : α.toZFSet ∈ M)
    (h : R ∈ V) (s' : R ⊆ prod α.toZFSet α.toZFSet) :
    R ∈ M ↔ Test V α.toZFSet Λ δ.toZFSet Z₁ R := by
  refine ⟨check v l r m d a',?_⟩
  intro t'
  have k' := m.base.1.product a' a'
  apply m.approx _ h (fun _ i' => m.base.1.trans _ k' (s' i'))
  intro A i' w
  let B := A ∩ prod α.toZFSet α.toZFSet
  by_cases ne : B.Nonempty
  · have y' := m.base.1.intersection i' k'
    have y := small_up m.sub (narrow m.base.1 i' k' w)
    obtain ⟨X,j',Y,p',a,b,e,u,z'⟩ := coordinates v.1 (m.sub a') (m.sub y')
      (fun _ i => (mem_inter.mp i).2) (smaller_list y) l.card.1
    obtain ⟨q,k⟩ := ne
    obtain ⟨x,hx,y₀,hy,_⟩ := mem_prod.mp (e k)
    have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
    obtain ⟨I,J,r₁,r₂,cut⟩ := rectangle_of_test v l r m d a' t'
      ((listed_iff v.1 l.card.1 n).mpr ⟨⟨a,j'⟩,⟨x,hx⟩,u⟩)
      ((listed_iff v.1 l.card.1 n).mpr ⟨⟨b,p'⟩,⟨y₀,hy⟩,z'⟩)
    have sub' : A ∩ prod α.toZFSet α.toZFSet ⊆ prod I J := by
      intro z t
      obtain ⟨a,k,b,p,rfl⟩ := mem_prod.mp (e t)
      exact pair_mem_prod.mpr ⟨r₁ k,r₂ p⟩
    rw [inter_cut s' sub']
    exact m.base.1.intersection cut i'
  have eq : R ∩ A = ∅ := ZFSet.ext fun _ =>
    ⟨fun i => (ne ⟨_,mem_inter.mpr ⟨(mem_inter.mp i).2,s' (mem_inter.mp i).1⟩⟩).elim,
      fun i => (notMem_empty _ i).elim⟩
  rw [eq]
  exact m.base.1.empty
end
end CanonicalContinuum.Gap
