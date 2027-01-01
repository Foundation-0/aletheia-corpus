import Continuum.RefereeData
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
open UniversalDet.Search.Code.Collapse
local notation "Γ" => γ.toZFSet
local notation "𝟚" => natZ 2
local notation "St" => strings M K

def table (M D K : Z) := game M K (target D K)

structure Separation (J D I W : Z) (γ κ : UniversalDet.Ord) : Prop where
  next : Next I γ κ ∧ Next W γ κ
  preserved : Omega.Big I κ ∧ Omega.Big W κ
  lists : ∀ F ∈ W, IsFunc omegaZ I F → F ∈ I
  gameW : IsPayoff W κ.toZFSet (table W D κ.toZFSet)
  gameI : IsPayoff I κ.toZFSet (table I D κ.toZFSet)
  gameJ : IsPayoff J κ.toZFSet (table J D κ.toZFSet)
  outside : ¬ WinnerIn W κ.toZFSet (table W D κ.toZFSet)
  inside : ¬ Weak.Determined I κ.toZFSet (table I D κ.toZFSet)
  failure : ¬ Weak.Universal I
  first : ¬ Weak.Can J κ.toZFSet (table J D κ.toZFSet) .first
  second : Weak.Can J κ.toZFSet (table J D κ.toZFSet) .second
  new : ∀ u : Weak.Program J κ.toZFSet, u.Wins .second (table J D κ.toZFSet) → u.code ∉ I
  same : (sequences J κ.toZFSet = sequences I κ.toZFSet ∧
    sequences I κ.toZFSet = sequences W κ.toZFSet) ↔ ¬ Omega.CofOmega J κ
  local_payoff : table I D κ.toZFSet = table W D κ.toZFSet
  common : ¬ Omega.CofOmega J κ → table J D κ.toZFSet = table W D κ.toZFSet
  at_successor : Next J γ κ → Omega.Big J κ

theorem separation (c : Context J D I V W γ κ) : Separation J D I W γ κ := by
  obtain ⟨_,a,b,r⟩ := c.omits
  have k := c.local_big.card.1
  have u := target_in c.ground.1 c.successor.mem
  have y := c.left u
  have d := c.ground.1.trans _ u
  have l := (Limit.noLast_iff _).mpr (c.local_big.limit c.localZF)
  have t := undetermined c.ground c.ordinal c.outer c.outer_big c.outer_sub c.covers
    (c.old.1 a) b r
  have z := inner c.localZF c.outer c.old.1 c.old.2.1 k t
  have g := valid c.localZF k y
  have e := no_extra c.old.1 c.old.2.1 k
  refine ⟨c.next,⟨c.local_big,c.outer_big⟩,c.old.2.2,valid c.outer.1 (c.old.1 k) (c.old.1 y),
    g,valid c.full (c.right k) (c.right y),t,z,?_,
    no_first c.full c.ambient (c.right k) (isOrdinal_toZFSet _) l c.ground.1 d (c.right a) b r,
    second c.full c.ambient (c.right k) (isOrdinal_toZFSet _) l c.ground.1 d (c.right y)
      (c.right a) b r c.ta,?_,c.agreement,same_game c.localZF c.outer.1 e,?_,c.actual⟩
  · intro ta
    obtain ⟨_,i,_⟩ := l.1
    exact z (ta _ k ⟨_,i⟩ _ g)
  · intro w h p
    exact z (.inr (restrict_program c.localZF c.full c.right p h))
  intro h
  exact same_game c.full c.outer.1 (((c.agreement.mpr h).1).trans e)

end
end CanonicalContinuum.RefereePlay
