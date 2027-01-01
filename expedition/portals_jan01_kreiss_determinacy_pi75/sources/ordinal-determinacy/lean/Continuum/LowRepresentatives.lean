import Continuum.LowRestrictions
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
variable {o : Omega.Big M ε} {r₀ : PowerBound M ε}
local notation "C₀" => ε.toZFSet

def Matches (M X p q : Z) := ∀ t ∈ q, LowAt M X t → t ∈ p

def Represents (M X Y P E F : Z) :=
  ∀ i ∈ E, ∀ p ∈ P, pair i p ∈ F →
    ∃ j ∈ Y, ∃ q ∈ P, pair j q ∈ F ∧ Matches M X p q

include w

theorem representatives (o : Omega.Big M ε) (r : PowerBound M ε) (f : F ∈ M)
    (k : β < ε) : ∃ α < ε, Represents M β.toZFSet α.toZFSet P₀ E₀ F := by
  have m := w.model
  have x := o.low m k
  have u := (base w).order.conditions
  let Z₁ := space M (zone β.toZFSet Γ)
  have z : Z₁ ∈ M := m.power _ (m.product (m.product x w.row) x)
  let T := filterPairs (prod Z₁ E₀) (Minimum M β.toZFSet P₀ E₀ F)
  have d : T ∈ M := by
    let a := fun j : Fin 4 => some (some (some j))
    exact Long.filter_in m (m.product z w.height)
      (minimum_code (a 0) (a 1) (a 2) (a 3) (some none) none)
      (i := ![β.toZFSet,P₀,E₀,F]) (by intro i; fin_cases i; exact x; exact u; exact w.height; exact f)
      (fun _ _ _ => Iff.rfl)
  have l : UniqueValues T := by
    intro y i j a b
    obtain ⟨p,e,g⟩ := pair_filterPairs.mp a
    obtain ⟨q,t,h⟩ := pair_filterPairs.mp b
    exact Limit.Packing.Le.anti (g j (pair_mem_prod.mp q).2 t) (h i (pair_mem_prod.mp p).2 e)
  obtain ⟨α,s,h⟩ := image_bound m o z (shorten (zone_short m o r w.below k)) d l
  refine ⟨α,s,?_⟩
  intro i hi p b e
  obtain ⟨y,t,v⟩ := below_graph w b k
  obtain ⟨j,a,c,q⟩ := minimal (isOrdinal_toZFSet ε) (Realizes M β.toZFSet P₀ F y)
    ⟨i,hi,p,b,e,v⟩
  have z := h y t j a (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,a⟩,c,q⟩)
  obtain ⟨q,g,r,b⟩ := c
  exact ⟨j,z,q,g,r,fun x k i => (v.1 x (b.2 x k i)).1⟩

end
end CanonicalContinuum.Low
