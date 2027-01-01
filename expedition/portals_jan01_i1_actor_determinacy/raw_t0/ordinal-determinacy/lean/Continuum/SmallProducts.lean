import Continuum.ComparePsi
namespace CanonicalContinuum.Referee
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Gap CanonicalContinuum.Coding CanonicalContinuum.Matrix
variable {ρ μ : UniversalDet.Ord} {n : ℕ} {s₁ : Strategy (Letter X)}
local notation "Κ" => ρ.toZFSet

def Zip (I A B F G p q : Z) := ∃ i ∈ I, ∃ j ∈ I, ∃ x ∈ A, ∃ y ∈ B,
  p = pair i j ∧ q = pair x y ∧ pair i x ∈ F ∧ pair j y ∈ G

theorem list_product (m : ModelsZF V) (u : Κ ∈ V) (l : Ω₀ ≤ ρ)
    (a : A ∈ V) (b : B ∈ V) (c : Lists V Κ A) (d : Lists V Κ B) :
    Lists V Κ (prod A B) := by
  obtain ⟨F,f₀,f₁,f₂⟩ := c
  obtain ⟨G,g₀,g₁,g₂⟩ := d
  let Y := prod (prod Κ Κ) (prod A B)
  let T := filterPairs Y (Zip Κ A B F G)
  let w := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 5) → Z) =>
      Zip (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (some none)) (v none)) := by
    unfold Zip; firstOrder
  have h : T ∈ V := by
    obtain ⟨φ,r⟩ := e
    have k : Y ∈ V := m.product (m.product u u) (m.product a b)
    have p : InModel V ![Κ,A,B,F,G] := by intro i; fin_cases i; exact u; exact a; exact b; exact f₀; exact g₀
    apply m.filter k _ _ p φ
    exact fun _ x _ y _ t => r _ m.trans (fun _ => False) _ (((p.cons (m.trans _ k t)).cons x).cons y)
  refine (Limit.Packing.square m u l).chain ⟨T,h,?_,?_⟩ m u (m.product u u) (m.product a b)
  · intro p q z j k
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,x,y⟩ := pair_filterPairs.mp j
    obtain ⟨_,_,_,_,_,_,_,_,_,r,rfl,x',y'⟩ := pair_filterPairs.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact pair_inj.mpr ⟨f₁ x x',g₁ y y'⟩
  intro q t
  obtain ⟨x,v,y,z,rfl⟩ := mem_prod.mp t
  obtain ⟨i,p,r⟩ := f₂ _ v
  obtain ⟨j,s,k⟩ := g₂ _ z
  have w' := pair_mem_prod.mpr ⟨p,s⟩
  exact ⟨_,w',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w',t⟩,i,p,j,s,x,v,y,z,rfl,rfl,r,k⟩⟩

def FixedLength (V X i : Z) := (Positions V X).sep (IsFunc i X)

theorem fixed_mem (m : ModelsZF V) (a : X ∈ V) (i : I ∈ V) :
    FixedLength V X I ∈ V := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    IsFunc (v (some 0)) (v (some 1)) (v none)) := by firstOrder
  exact e.sep m (positions_in m a) ![I,X] (by intro j; fin_cases j; exact i; exact a)

theorem fixed_of (m : ModelsZF V) (a : X ∈ V) (f : IsFunc (natZ n) X F) :
    F ∈ FixedLength V X (natZ n) := by
  obtain ⟨s,_,rfl⟩ := posZ_onto f
  exact mem_sep.mpr ⟨position m a s,f⟩

end
end CanonicalContinuum.Referee
