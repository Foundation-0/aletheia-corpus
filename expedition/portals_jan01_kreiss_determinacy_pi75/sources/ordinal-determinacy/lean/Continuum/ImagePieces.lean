import Continuum.ImageCof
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

def Piece (W F o R A : Z) := ∀ j ∈ W, j ∈ A ↔ ∃ z ∈ R, Referee.Number F z o j

theorem piece_code (w f o r a : ι) : Expressible (fun _ v =>
    Piece (v w) (v f) (v o) (v r) (v a)) := by
  unfold Piece
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply Expressible.bounded
  apply Referee.number_expr

theorem piece_unique (a : A ∈ ℜ) (b : B ∈ ℜ) (s : Piece w₀ F i R A) (t : Piece w₀ F i R B) :
    A = B := ZFSet.ext fun _ => ⟨fun j => (t _ ((in_space.mp a).1 j)).mpr
    ((s _ ((in_space.mp a).1 j)).mp j),fun j => (s _ ((in_space.mp b).1 j)).mpr
    ((t _ ((in_space.mp b).1 j)).mp j)⟩

theorem two_pieces (m : ModelsZF M) (f : F ∈ M) (d : Referee.Chart M w₀ F)
    (a : A ∈ ℜ) (b : B ∈ ℜ) :
    ∃ R ∈ ℜ, Piece w₀ F o₀ R A ∧ Piece w₀ F o₁ R B := by
  obtain ⟨c,u⟩ := Referee.chart_full m m.omega_mem d
  let R := omegaZ.sep fun z => (∃ j ∈ A, Referee.Number F z o₀ j) ∨
    ∃ j ∈ B, Referee.Number F z o₁ j
  let w := fun j : Fin 5 => some j
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      (∃ j ∈ v (w 0), Referee.Number (v (w 2)) (v none) (v (w 3)) j) ∨
      ∃ j ∈ v (w 1), Referee.Number (v (w 2)) (v none) (v (w 4)) j) := by
    apply Expressible.disj <;> apply Expressible.bounded <;> apply Referee.number_expr
  have k : R ∈ M := e.sep m m.omega_mem ![A,B,F,o₀,o₁] (by
    intro j; fin_cases j; exact (in_space.mp a).2; exact (in_space.mp b).2
    · exact f
    · exact natZ_mem m 0
    exact natZ_mem m 1)
  have l : o₀ ≠ o₁ := fun e => (by decide : 0 ≠ 1) (natZ_inj.mp e)
  refine ⟨_,in_space.mpr ⟨sep_subset,k⟩,?_,?_⟩
  · intro j h
    obtain ⟨z,i,q⟩ := c _ (natZ_in_omega 0) _ h
    refine ⟨fun g => ⟨_,mem_sep.mpr ⟨i,.inl ⟨_,g,q⟩⟩,q⟩,?_⟩
    rintro ⟨_,s,t⟩
    rcases (mem_sep.mp s).2 with ⟨_,r,p⟩|⟨_,_,p⟩
    · exact (Referee.number_unique u p t).2 ▸ r
    exact (l (Referee.number_unique u t p).1).elim
  intro j h
  obtain ⟨z,i,q⟩ := c _ (natZ_in_omega 1) _ h
  refine ⟨fun g => ⟨_,mem_sep.mpr ⟨i,.inr ⟨_,g,q⟩⟩,q⟩,?_⟩
  rintro ⟨_,s,t⟩
  rcases (mem_sep.mp s).2 with ⟨_,_,p⟩|⟨_,r,p⟩
  · exact (l (Referee.number_unique u p t).1).elim
  exact (Referee.number_unique u p t).2 ▸ r

end
end CanonicalContinuum.Images
