import Continuum.LabelAccept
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

theorem allowed (m : ModelsZF M) (i : x ∈ M) (j : B ∈ Inner M x) (l : E ∈ M)
    (h : ∃ y ∈ B, pair b y ∈ E) (k : b ∈ B) :
    ∃ A ∈ Γ, ∃ y ∈ B, Accepts M x B E b A y := by
  let Y := B.sep fun y => pair b y ∈ E
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  have u := Parameters.sub j
  have w : Y ∈ M := e.sep m u ![b,E] (by
    intro r; fin_cases r; exact m.trans _ u k; exact l)
  obtain ⟨y,r,d⟩ := h
  obtain ⟨A,a,t⟩ := compressed m i (Parameters.definable m (Parameters.trans m _ j r))
  have g := m.ordered i (in_space.mp a).2
  obtain ⟨z,v⟩ := pick_def m g w (mem_sep.mpr ⟨r,d⟩) t
  exact ⟨_,a,_,(mem_sep.mp v.1).1,_,g,rfl,_,w,fun _ _ => mem_sep,v⟩

def Step (M x B E R p q : Z) :=
  ∃ b ∈ B, ∃ c ∈ R, p = pair b c ∧ ∃ y ∈ B, ∃ A ∈ R, q = pair y A ∧ Accepts M x B E b A y

theorem step_code (x b e r p q : ι) : Expressible (fun M v =>
    Step M (v x) (v b) (v e) (v r) (v p) (v q)) := by
  unfold Step
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply accepts_expr

theorem step_read {c : Z} (h : Step M x B E R (pair b c) (pair y A)) : Accepts M x B E b A y := by
  obtain ⟨_,_,_,_,a,_,_,_,_,d,v⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp d
  exact v

end
end CanonicalContinuum.Labels
