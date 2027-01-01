import Continuum.RefereeContext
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
variable (c : Context J D I V W γ κ)
include c

namespace Context

theorem old : I ⊆ W ∧ OldPlays I W ∧ ∀ F ∈ W, IsFunc omegaZ I F → F ∈ I :=
  lists323 c.localZF c.localDC (c.left c.theta) c.limit
    (not_countable_down c.right c.cofinality) c.force c.bits

theorem omits : ∃ A ∈ I, A ⊆ omegaZ ∧ A ∉ D := by
  obtain ⟨_,u,a,v⟩ := TailGame.ByChoice.missing_real c.full c.ad c.ground
    (fun _ i => c.right (c.left i))
  exact ⟨_,reals_from_plays c.localZF c.full (sub c.infinite) c.lists u a,a,v⟩

theorem outer_sub : D ⊆ W := fun _ i => c.old.1 (c.left i)

theorem ordinal : Omega.Big D κ :=
  regular c.ground.1 c.theta c.infinite c.successor
    (simultaneous c.ground c.successor.mem (isOrdinal_toZFSet _) c.theta
      (maps c.ground.1 c.theta c.successor))

theorem outer_big : Omega.Big W κ :=
  cover_big c.ground c.ordinal c.outer.1 c.outer_sub c.covers

theorem local_big : Omega.Big I κ := by
  have b := c.outer_big
  refine ⟨⟨c.left c.successor.mem,?_⟩,b.uncountable,?_⟩
  · rintro α h ⟨_,a,f⟩; exact b.card.2 α h ⟨_,c.old.1 a,f⟩
  exact fun _ l _ a f => b.reg _ l _ (c.old.1 a) f

theorem next : Next I γ κ ∧ Next W γ κ := by
  have h := c.successor.above c.ground.1 c.theta
  exact ⟨⟨c.local_big.card.1,fun t => t.contra c.localZF c.local_big.card h,
    fun _ i => Gap.enlarge (c.successor.small _ i) c.left⟩,
    ⟨c.outer_big.card.1,fun t => t.contra c.outer.1 c.outer_big.card h,
    fun _ i => Gap.enlarge (c.successor.small _ i) c.outer_sub⟩⟩

theorem actual (a : Next J γ κ) : Omega.Big J κ :=
  regular c.full (c.right (c.left c.theta)) c.infinite a
    ((simultaneous c.ground c.successor.mem (isOrdinal_toZFSet _) c.theta
      (maps c.ground.1 c.theta c.successor)).up (fun _ i => c.right (c.left i)))

theorem agreement :
    (sequences J Λ = sequences I Λ ∧ sequences I Λ = sequences W Λ) ↔
      ¬ Omega.CofOmega J κ :=
  equal_iff c.localZF c.full c.right c.local_big.card.1 (c.left c.theta)
    (maps c.localZF (c.left c.theta) c.next.1) c.lists c.outer.1 c.old.1 c.old.2.1 c.outer_big

end Context

end
end CanonicalContinuum.RefereePlay
