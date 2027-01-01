import Continuum.LowSuccessor
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


def Act (J I S u v : Z) :=
  ∃ b ∈ J, ∃ i ∈ I, ∃ j ∈ I, u = pair b i ∧ v = pair b j ∧ pair i j ∈ S

def liftS (J I S : Z) := filterPairs (prod (prod J I) (prod J I)) (Act J I S)

theorem act_code (e d s u v : ι) :
    Expressible (fun _ f => Act (f e) (f d) (f s) (f u) (f v)) := by firstOrder

theorem lift_mem :
    pair u v ∈ liftS J I S ↔ Act J I S u v := by
  refine ⟨fun h => (pair_filterPairs.mp h).2,?_⟩
  rintro ⟨b,t,i,a,j,l,rfl,rfl,k⟩
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨t,a⟩,pair_mem_prod.mpr ⟨t,l⟩⟩,_,t,_,a,_,l,rfl,rfl,k⟩

theorem lift_exchange (m : ModelsZF M) (d : J ∈ M) (e : I ∈ M)
    (s : Collapse.Exchange M I S) : Collapse.Exchange M (prod J I) (liftS J I S) := by
  have t := m.product d e
  refine ⟨Long.filter_in m (m.product t t)
    (act_code (some (some (some 0))) (some (some (some 1)))
      (some (some (some 2))) (some none) none)
    (i := ![J,I,S]) (by intro i; fin_cases i; exact d; exact e; exact s.internal)
    (fun _ _ _ => Iff.rfl),⟨by unfold liftS filterPairs; exact sep_subset,?_⟩,?_⟩
  · intro u p
    obtain ⟨b,h,i,k,rfl⟩ := mem_prod.mp p
    obtain ⟨j,a,g⟩ := (isFunc_iff.mp s.acts).2.2 _ k
    refine ⟨_,lift_mem.mpr ⟨_,h,_,k,_,a,rfl,rfl,g⟩,?_⟩
    intro v r
    obtain ⟨_,_,_,_,_,_,q,rfl,z⟩ := lift_mem.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact pair_inj.mpr ⟨rfl,isFunc_unique s.acts z g⟩
  intro u v p
  obtain ⟨_,h,_,k,_,a,rfl,rfl,g⟩ := lift_mem.mp p
  exact lift_mem.mpr ⟨_,h,_,a,_,k,rfl,rfl,s.symm _ _ g⟩

theorem size_shift (m : ModelsZF M) (d : J ∈ M) (e : I ∈ M)
    (s : Collapse.Exchange M I S) (a : p ∈ M) (r : Γ ∈ M)
    (l : SmallDomain M γ (p : Set Z)) :
    SmallDomain M γ (Collapse.shift I J S p : Set Z) := by
  let q := Collapse.shift I J S p
  have b := s.internal_shift m e d a
  let T := filterPairs (prod p q) fun x y =>
    ∃ z ∈ J, ∃ i ∈ I, ∃ j ∈ I, x = pair i z ∧ y = pair j z ∧ pair i j ∈ S
  have c : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
    ∃ z ∈ v (some (some (some 0))), ∃ i ∈ v (some (some (some 1))),
      ∃ j ∈ v (some (some (some 1))), v (some none) = pair i z ∧ v none = pair j z ∧
        pair i j ∈ v (some (some (some 2)))) := by firstOrder
  have t : T ∈ M := Long.filter_in m (m.product a b) c (i := ![J,I,S])
    (by intro k; fin_cases k; exact d; exact e; exact s.internal) (fun _ _ _ => Iff.rfl)
  apply partial_image_small m r a b t _ l
  · intro x h
    obtain ⟨i,k,z,u,rfl⟩ := mem_prod.mp (Collapse.shift_sub h)
    obtain ⟨_,j,n,w,g⟩ := Collapse.shift_iff.mp h
    exact ⟨h,_,g,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨g,h⟩,_,u,_,n,_,k,rfl,rfl,w⟩⟩
  intro x y z h k
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl,g⟩ := pair_filterPairs.mp h
  obtain ⟨_,_,_,_,_,_,_,u,rfl,v⟩ := pair_filterPairs.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp u
  exact pair_inj.mpr ⟨isFunc_unique s.acts g v,rfl⟩

end
end CanonicalContinuum.Low
