import Continuum.GroundRelation
namespace CanonicalContinuum.Mixture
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
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

open CanonicalContinuum.ChainCondition
local notation "Y₀" => Matrix.space M (prod A P)

def Success (G A E Y x : Z) :=
  ∃ a ∈ A, ReadsOne G A Y a ∧ pair a x ∈ E

theorem reader (m : ModelsZF V) (t : G ∈ V) (a : A ∈ V) (e : graphOn A (val G) ∈ V)
    (s : S ∈ V) (u : X ∈ V) (o : X.Nonempty) :
    ∃ K ∈ V, IsFunc S X K ∧ ∀ Y ∈ S, ∀ x ∈ X, Success G A (graphOn A (val G)) Y x →
      pair Y x ∈ K := by
  obtain ⟨b,j⟩ := o
  let E := graphOn A (val G)
  let U := filterPairs (prod S X) (Success G A E)
  have w : U ∈ V := by
    let c := fun i : Fin 3 => some (some (some i))
    have h : Expressible (fun _ (g : Forcing.Three (Fin 3) → Z) =>
        Success (g (c 0)) (g (c 1)) (g (c 2)) (g (some none)) (g none)) := by
      unfold Success ReadsOne Reads; firstOrder
    have r : InModel V ![G,A,E] := by intro k; fin_cases k; exact t; exact a; exact e
    exact Long.filter_in m (m.product s u) h r (fun _ _ _ => Iff.rfl)
  have unique : UniqueValues U := by
    intro y x z i k
    obtain ⟨_,a,l,f,n⟩ := pair_filterPairs.mp i
    obtain ⟨_,b,r,g,h⟩ := pair_filterPairs.mp k
    exact (pair_graphOn.mp n).2.trans ((f.2 b r g.1) ▸ (pair_graphOn.mp h).2.symm)
  have d : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair i x ∧
        (pair i x ∈ v (some 2) ∨
        (x = v (some 3) ∧ ¬ ∃ y ∈ v (some 1), pair i y ∈ v (some 2)))) := by firstOrder
  have h : filled S X U b ∈ V := d.sep m (m.product s u) ![S,X,U,b] (by
    intro k; fin_cases k; exact s; exact u; exact w; exact m.trans _ u j)
  refine ⟨_,h,⟨sep_subset,?_⟩,fun Y l x r k =>
    filled_mem.mpr ⟨l,r,.inl (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,r⟩,k⟩)⟩⟩
  intro i k
  by_cases v : ∃ x ∈ X, pair i x ∈ U
  · obtain ⟨x,r,t⟩ := v
    have p : pair i x ∈ filled S X U b := filled_mem.mpr ⟨k,r,.inl t⟩
    exact ⟨x,p,fun _ z => filled_unique unique z p⟩
  have p : pair i b ∈ filled S X U b := filled_mem.mpr ⟨k,j,.inr ⟨rfl,v⟩⟩
  exact ⟨b,p,fun _ z => filled_unique unique z p⟩

def Starts (M I S : Z) := (histories M I S).sep fun h => ∃ i ∈ I, IsFunc i S h

theorem starts_mem (m : ModelsZF M) (l : I ∈ M) (s : S ∈ M) : Starts M I S ∈ M := by
  have d : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), IsFunc i (v (some 1)) (v none)) := by firstOrder
  exact d.sep m (histories_mem m l s) ![I,S] (by intro k; fin_cases k; exact l; exact s)

end
end CanonicalContinuum.Mixture
