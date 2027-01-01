import Continuum.RefereeMaps
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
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
local notation "game" => OwnMoves.payoff

def Output (I T K B S F p x : Z) :=
  ∃ i ∈ I, ∃ j ∈ T, p = pair i j ∧ ∃ y ∈ K, pair i y ∈ F ∧ x ∈ y ∧
    ∃ H ∈ B, pair y H ∈ S ∧ pair x j ∈ H

theorem Simultaneous.flatten (a : Simultaneous M K T) (m : ModelsZF M)
    (i : I ∈ M) (t : T ∈ M) (k : K ∈ M) (v : F ∈ M) (f : IsFunc I K F)
    (c : ∀ x ∈ K, ∃ z ∈ I, ∃ y, pair z y ∈ F ∧ x ∈ y) :
    Lists M (prod I T) K := by
  obtain ⟨B,b,S,s,h,g⟩ := a
  let R := filterPairs (prod (prod I T) K) (Output I T K B S F)
  let u := fun i : Fin 6 => some (some (some i))
  have e : Expressible (fun _ (w : Three (Fin 6) → Z) =>
      Output (w (u 0)) (w (u 1)) (w (u 2)) (w (u 3)) (w (u 4)) (w (u 5))
        (w (some none)) (w none)) := by unfold Output; firstOrder
  have r : R ∈ M := Long.filter_in m (m.product (m.product i t) k) e (i := ![I,T,K,B,S,F])
    (by intro n; fin_cases n; exact i; exact t; exact k; exact b; exact s; exact v)
    (fun _ _ _ => Iff.rfl)
  refine ⟨R,r,?_,?_⟩
  · intro p x z d l
    obtain ⟨_,_,_,_,j,rfl,_,o,q,xy,_,_,yH,xj⟩ := pair_filterPairs.mp d
    obtain ⟨_,_,_,_,_,p,_,_,q',zy,_,_,yH',zj⟩ := pair_filterPairs.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain rfl := isFunc_unique f q q'
    obtain rfl := isFunc_unique h yH yH'
    exact (g _ o _ yH).2 _ xy _ zy _ j xj zj
  intro x u
  obtain ⟨_,p,_,q,d⟩ := c x u
  have y := (pair_mem_prod.mp (f.1 q)).2
  obtain ⟨_,v,z⟩ := (isFunc_iff.mp h).2.2 _ y
  obtain ⟨_,j,l⟩ := (g _ y _ z).1 x d
  have w := pair_mem_prod.mpr ⟨p,j⟩
  exact ⟨_,w,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,u⟩,_,p,_,j,rfl,_,y,q,d,_,v,z,l⟩⟩

theorem regular (m : ModelsZF M) (t : γ.toZFSet ∈ M) (h : Ordinal.omega0 ≤ γ)
    (n : Next M γ κ) (u : Simultaneous M Λ γ.toZFSet) : Omega.Big M κ := by
  refine ⟨n.initial m t,h.trans_lt (n.above m t),?_⟩
  intro α l F i f
  have a := low m n.mem l
  by_contra! bad
  apply n.large
  refine (n.rectangle m t h l).chain (u.flatten m a t n.mem i f ?_)
    m t (m.product a t) n.mem
  intro x j
  obtain ⟨β,g,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
  obtain ⟨_,p,_,q,r⟩ := bad _ g
  have o := (isOrdinal_toZFSet κ).mem (pair_mem_prod.mp (f.1 q)).2
  refine ⟨_,p,_,q,?_⟩
  rcases o.mem_trichotomous (isOrdinal_toZFSet β) with v|v|v
  · exact (r ((isOrdinal_toZFSet β).isTransitive _ v)).elim
  · exact (r (fun _ d => v ▸ d)).elim
  exact v

end
end CanonicalContinuum.RefereePlay
