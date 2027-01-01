import Continuum.LabelFixed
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
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

structure Escape (M x : Z) (κ : UniversalDet.Ord) : Prop where
  first : ¬ Weak.Can M κ.toZFSet (table M (Fixed M x) κ.toZFSet) .first
  winner : ∃ w : Weak.Program M κ.toZFSet, Def M (Params {x}) w.code ∧
    w.Wins .second (table M (Fixed M x) κ.toZFSet)
  disjoint : ∀ w : Weak.Program M κ.toZFSet, Def M (Params (Ext M x)) w.code →
    w.Wins .second (table M (Fixed M x) κ.toZFSet) → LegalBlock (Ext M x) w

theorem escape (m : ModelsZF M) (dc : Forcing.DC M) (a : Star.AD M) (ta : Weak.Universal M)
    (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (bad : ¬ Weak.Can (Inner M x) Λ (table (Inner M x) (Fixed M x) Λ) .second) :
    Escape M x κ := by
  have t := parameters_in m i o
  have v := fixed_model m i o
  have g : Λ ∈ Fixed M x := Parameters.ord_mem m k (isOrdinal_toZFSet _)
  have h := target_in v g
  have b := (Limit.noLast_iff κ).mpr l
  obtain ⟨_,j,_⟩ := b.1
  obtain ⟨_,p,r,e⟩ := absent m i o a
  have z := no_first m dc k (isOrdinal_toZFSet _) b v (v.trans _ h) (Parameters.sub p) r e
  have u := (ta _ k ⟨_,j⟩ _ (valid m k (Parameters.sub h))).resolve_left z
  refine ⟨z,defined_program m (fun _ d => .inl d) (parameter k (.inl (isOrdinal_toZFSet _)))
    (in_fixed m i o k) u,?_⟩
  exact fun _ d w => legal_disjoint m dc t (enlarge m g) ⟨_,j⟩ d w bad

theorem at_local (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal)
    (c : RefereePlay.Context M (Fixed M x) (Inner M x) V W γ κ) :
    Separation M (Fixed M x) (Inner M x) W γ κ ∧ Escape M x κ := by
  have s := separation c
  exact ⟨s,escape m c.ambient c.ad c.ta i o (Parameters.sub c.successor.mem)
    (c.ordinal.limit c.ground.1) (fun z => s.inside (.inr z))⟩

end
end CanonicalContinuum.Labels
