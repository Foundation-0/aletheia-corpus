import Continuum.LabelChain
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

def Follows (M x B E R W o a G F : Z) :=
  IsFunc W B F ∧ pair o a ∈ F ∧ ∀ i ∈ W, ∀ j ∈ W, ∀ b ∈ B, ∀ y ∈ B, ∀ A ∈ R,
    (Succ i j ∧ pair i b ∈ F ∧ pair j y ∈ F ∧ pair j A ∈ G) → Accepts M x B E b A y

theorem follows_code (x b e r w o a g f : ι) : Expressible (fun M v =>
    Follows M (v x) (v b) (v e) (v r) (v w) (v o) (v a) (v g) (v f)) := by
  unfold Follows
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl (by unfold Succ; firstOrder)
  apply accepts_expr

theorem follows_iff {v : Play (Letter B)} {u : Play (Letter Γ)}
    (m : ModelsZF M) (h : ∀ n, Accepts M x B E (v n).val (u (n+1)).val (v (n+1)).val) :
    Follows M x B E Γ w₀ o₀ (v 0).val (playZ u) F ↔ F = playZ v := by
  constructor
  · rintro ⟨l,p,t⟩
    obtain ⟨z,rfl⟩ := isFunc_iff_play.mp l
    apply congrArg playZ
    funext n
    apply Subtype.ext
    induction n with
    | zero => exact (seqZ_apply _ _ _).mp p
    | succ n ih =>
      have e := t _ (natZ_in_omega n) _ (natZ_in_omega (n+1)) _ (z n).property _
        (z (n+1)).property _ (u (n+1)).property ⟨(succ_iff _ _).mpr rfl,
          (seqZ_apply _ _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl⟩
      rw [ih] at e
      exact deterministic m e (h n)
  rintro rfl
  refine ⟨play_isFunc _,(seqZ_apply _ _ _).mpr rfl,?_⟩
  rintro i a j _ b _ y _ A _ ⟨s,p,q,r⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain rfl := (succ_iff n _).mp s
  obtain rfl := (seqZ_apply _ _ _).mp p
  obtain rfl := (seqZ_apply _ _ _).mp q
  obtain rfl := (seqZ_apply _ _ _).mp r
  exact h n

end
end CanonicalContinuum.Labels
