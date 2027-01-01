import Continuum.ImageRows
namespace CanonicalContinuum.Images
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
local notation "ℜ" => space M omegaZ
local notation "Γ" => Parameters.realSets M
local notation "o₁" => natZ 1
open UniversalDet.Approx
local notation "Θ" => γ.toZFSet

theorem Theta.uncountable (b : Theta M γ) (m : ModelsZF M) (d : Forcing.DC M) :
    ¬ Omega.CofOmega M γ := by
  rintro ⟨_,H,h,f,t⟩
  obtain ⟨F,l,u,p⟩ := rows m d b h f
  let X := space M (prod ℜ Θ)
  let Y := prod w₀ ℜ
  let S := filterPairs (prod Y Θ) fun z x =>
    ∃ i ∈ w₀, ∃ A ∈ ℜ, z = pair i A ∧ ∃ G ∈ X, pair i G ∈ F ∧ pair A x ∈ G
  let w := fun j : Fin 4 => some (some (some j))
  have e : Expressible (fun _ (v : Three (Fin 4) → Z) =>
      ∃ i ∈ v (w 0), ∃ A ∈ v (w 1), v (some none) = pair i A ∧
      ∃ G ∈ v (w 2), pair i G ∈ v (w 3) ∧ pair A (v none) ∈ G) := by firstOrder
  have r := Collapse.reals_mem m
  have j := m.product m.omega_mem r
  have k := m.power _ (m.product r b.member)
  have s : S ∈ M := Long.filter_in m (m.product j b.member) e (i := ![w₀,ℜ,X,F])
    (by intro a; fin_cases a; exact m.omega_mem; exact r; exact k; exact l)
    (fun _ _ _ => Iff.rfl)
  apply b.fails
  apply (omega_times_real m).chain _ m r j b.member
  refine ⟨_,s,?_,?_⟩
  · intro _ _ _ a v
    obtain ⟨_,_,_,_,_,rfl,_,_,g,c⟩ := pair_filterPairs.mp a
    obtain ⟨_,_,_,_,_,y,_,_,q,o⟩ := pair_filterPairs.mp v
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    obtain rfl := isFunc_unique u g q
    exact (p _ _ g).1 c o
  intro x a
  obtain ⟨i,v,y,_,c,o⟩ := t x a
  obtain ⟨G,g,q⟩ := (isFunc_iff.mp u).2.2 _ v
  obtain ⟨_,_,_,z,n⟩ := p _ _ q
  obtain rfl := isFunc_unique f c z
  obtain ⟨A,y,j⟩ := n _ o
  have r := pair_mem_prod.mpr ⟨v,y⟩
  exact ⟨_,r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,a⟩,_,v,_,y,rfl,_,g,q,j⟩⟩

end
end CanonicalContinuum.Images
