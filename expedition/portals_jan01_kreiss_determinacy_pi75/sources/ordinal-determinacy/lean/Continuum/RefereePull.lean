import Continuum.RefereeOuter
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

theorem pull_list (m : ModelsZF I) (v : ModelsZF J) (s : I ⊆ J)
    (l : L ∈ I) (k : K ∈ I) (h : F ∈ I) (f : IsFunc L K F) (u : Collapse.One L F)
    (a : Y ∈ J) (p : IsFunc omegaZ L Y) (q : sequences J K ⊆ sequences I K) : Y ∈ I := by
  let H := Iteration.compose omegaZ L K Y F
  have i : H ∈ J := v.compose_mem v.omega_mem (s l) (s k) a (s h)
  have j := compose_function p f
  have t : H ∈ I := by
    obtain ⟨x,e⟩ := isFunc_iff_play.mp j
    change playZ x = H at e
    have r : H ∈ sequences J K := e ▸ all_sequences x (show playZ x ∈ J from e.symm ▸ i)
    obtain ⟨_,c,d⟩ := as_play (q r)
    exact d ▸ c
  let Z₁ := filterPairs (prod omegaZ L) fun n x => ∃ z ∈ K, pair n z ∈ H ∧ pair x z ∈ F
  let c := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (a : Three (Fin 3) → Z) =>
      ∃ z ∈ a (c 0), pair (a (some none)) z ∈ a (c 1) ∧ pair (a none) z ∈ a (c 2)) := by
    firstOrder
  have r : Z₁ ∈ I := Long.filter_in m (m.product m.omega_mem l) e (i := ![K,H,F])
    (by intro n; fin_cases n; exact k; exact t; exact h) (fun _ _ _ => Iff.rfl)
  have b : Y = Z₁ := by
    ext z
    constructor
    · intro d
      obtain ⟨_,n,_,x,rfl⟩ := mem_prod.mp (p.1 d)
      obtain ⟨_,a,w⟩ := (isFunc_iff.mp f).2.2 _ x
      exact pair_filterPairs.mpr ⟨p.1 d,_,a,pair_mem_compose.mpr ⟨n,a,_,x,d,w⟩,w⟩
    intro d
    have s₁ : Z₁ ⊆ prod omegaZ L := sep_subset
    obtain ⟨_,_,_,x,rfl⟩ := mem_prod.mp (s₁ d)
    obtain ⟨_,_,_,a,w⟩ := pair_filterPairs.mp d
    obtain ⟨_,_,_,y,g,b⟩ := pair_mem_compose.mp a
    obtain rfl := u _ x _ y _ w b
    exact g
  exact b.symm ▸ r

end
end CanonicalContinuum.RefereePlay
