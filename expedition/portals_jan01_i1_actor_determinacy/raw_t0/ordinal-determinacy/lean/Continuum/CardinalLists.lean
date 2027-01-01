import Continuum.FirstSlots
namespace CanonicalContinuum.Arithmetic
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

open CanonicalContinuum.Diagram.Blocks

open UniversalDet.Search.Code.Listing

theorem shorten (m : ModelsZF M) (a : X ∈ M) (k : CardinalIn M ε)
    (r : Lists M E₀ X) (b : Lists M X E₀) : EqualSize M E₀ X := by
  obtain ⟨F,f,u,c⟩ := r
  have o := isOrdinal_toZFSet ε
  let s := selectBy m k.1 a f o u c
  obtain ⟨D,d,H,h,p,e,t⟩ := listing m a s
  have single (i j x : Z) (l : pair i x ∈ H) (q : pair j x ∈ H) : i = j :=
    index_unique s ((e _ _).mp l) ((e _ _).mp q)
  have g := Listing.ordinal_iff.mp p.1
  rcases g.mem_trichotomous o with l|l|l
  · obtain ⟨α,v,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
    have y : Lists M α.toZFSet X := ⟨H,h,isFunc_unique p.2.1,t⟩
    exact ((y.chain b m d a k.1).contra m k v).elim
  · subst D
    exact ⟨_,h,⟨p.2.1,t⟩,fun i _ j _ => single i j⟩
  obtain ⟨z,q,_⟩ := p.2.1.2 E₀ l
  have j := (pair_mem_prod.mp (p.2.1.1 q)).2
  obtain ⟨v,v',z'⟩ := c z j
  obtain ⟨α,w,rfl⟩ := Ordinal.mem_toZFSet_iff.mp v'
  have y : Lists M α.toZFSet E₀ := by
    let U := filterPairs (prod α.toZFSet E₀) (fun i j => ∃ x ∈ X, pair i x ∈ F ∧ pair j x ∈ H)
    have a' : U ∈ M := by
      let v := fun t : Fin 3 => some (some (some t))
      have r : Expressible (fun _ (b : Forcing.Three (Fin 3) → Z) =>
          ∃ x ∈ b (v 0), pair (b (some none)) x ∈ b (v 1) ∧
            pair (b none) x ∈ b (v 2)) := by firstOrder
      have r' : InModel M ![X,F,H] := by intro i; fin_cases i; exact a; exact f; exact h
      exact Long.filter_in m (m.product (low m k.1 w) k.1) r r' (fun _ _ _ => Iff.rfl)
    refine ⟨U,a',?_,?_⟩
    · intro i j j' b y
      obtain ⟨_,x,_,h,t⟩ := pair_filterPairs.mp b
      obtain ⟨_,x',_,h',t'⟩ := pair_filterPairs.mp y
      exact single _ _ _ t ((u h h').symm ▸ t')
    intro i i'
    have q' := g.mem_trans i' l
    obtain ⟨x,y,_⟩ := p.2.1.2 _ q'
    obtain ⟨A,_,r,_,g'⟩ := p.have q' y
    have zA : z ∈ A := by
      apply (r.2 _ j).mpr
      intro j v e
      exact ZFSet.mem_asymm i' (single _ _ _ e q ▸ v)
    change pair A x ∈ picksBy M E₀ X F at g'
    obtain ⟨_,_,b,d,t,n⟩ := pair_filterPairs.mp g'
    have l' : b ∈ α.toZFSet := by
      rcases (o.mem d).mem_trichotomous (o.mem v') with p|e'|p
      · exact p
      · rw [e'] at t
        have eq := single _ _ _ y (show pair E₀ x ∈ H from (u t z').symm ▸ q)
        exact (ZFSet.mem_irrefl E₀ (eq ▸ i')).elim
      exact (n _ v' ⟨z,zA,z'⟩ p).elim
    exact ⟨b,l',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l',i'⟩,x,
      (pair_mem_prod.mp (p.2.1.1 y)).2,t,y⟩⟩
  exact (y.contra m k w).elim

end
end CanonicalContinuum.Arithmetic
