import Continuum.LabelDC
namespace CanonicalContinuum.Labels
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

theorem first_fails (m : ModelsZF M) (d : Forcing.DC M) (a : Star.AD M)
    (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) (k : Λ ∈ M) (l : Order.IsSuccLimit κ) :
    ¬ Weak.Can (Inner M x) Λ (RefereePlay.table (Inner M x) (Fixed M x) Λ) .first := by
  obtain ⟨_,j,p,t⟩ := absent m i o a
  have w := fixed_model m i o
  have g : Λ ∈ Fixed M x := Parameters.ord_mem m k (isOrdinal_toZFSet _)
  have h := RefereePlay.target_in w g
  exact RefereePlay.no_first (inner_model m i o) (inner_dc m d i o) (enlarge m g)
    (isOrdinal_toZFSet _) ((Limit.noLast_iff _).mpr l) w (w.trans _ h) j p t

theorem local_successor (m : ModelsZF M) (d : Forcing.DC M) (a : Star.AD M)
    (ta : Weak.Universal M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal)
    (r : ModelsZFC W) (u : γ.toZFSet ∈ M) (s : Ordinal.omega0 ≤ γ) (l : Order.IsSuccLimit γ)
    (z : ¬ Omega.CofOmega M γ)
    (b : sequences M γ.toZFSet ⊆ sequences (Inner M x) γ.toZFSet)
    (n : Next (Fixed M x) γ κ) (p : RefereePlay.Step (Inner M x) V)
    (q : RefereePlay.BinaryStep V W γ.toZFSet) (c : RefereePlay.CoversMaps (Fixed M x) W κ) :
    RefereePlay.Separation M (Fixed M x) (Inner M x) W γ κ ∧ Escape M x κ := by
  exact at_local m i o (V := V) ⟨m,d,a,ta,fixed_zfc m i o,inner_model m i o,
    inner_dc m d i o,r,enlarge m,Parameters.sub,Parameters.ord_mem m u (isOrdinal_toZFSet _),
    s,l,z,b,n,p,q,c⟩

end
end CanonicalContinuum.Labels
