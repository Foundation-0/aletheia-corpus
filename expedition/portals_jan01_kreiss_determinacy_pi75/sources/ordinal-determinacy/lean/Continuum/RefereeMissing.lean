import Continuum.RefereeMirror
namespace CanonicalContinuum.TailGame.ByChoice
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Parameters
open CanonicalContinuum.Obstruction
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q a b i j k u p q r s t : Z}
variable {ι : Type} {d : Bool} {n l h : ℕ} {seat : Seat}
local notation "X₀" => Letter omegaZ
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
variable {x y : Play (Letter omegaZ)} {σ : Strategy (Letter omegaZ)}
variable {a₀ : Letter omegaZ} {k₀ : ℕ} {b₀ : List (Letter omegaZ)}
variable {sel : Selection M (space M omegaZ)}

theorem no_first (m : ModelsZF M) (r : Selection M (space M omegaZ))
    (h : strategyZ σ ∈ M) (win : ∀ x : Play X₀, playZ x ∈ M → Follows .first σ x →
      playZ x ∈ game r) : False := by
  obtain ⟨n,f⟩ := omegaZ_cases (σ []).property
  let a : X₀ := ⟨_,natZ_in_omega (n+1)⟩
  let x := against σ (mirror 1 a σ)
  have g : Follows .first σ x := against_first _ _
  have j : turn 1 ≠ Seat.first := by decide
  have k (i : ℕ) (l : turn i ≠ Seat.first) : x i = mirror 1 a σ (prefixAt x i) :=
    against_second _ _ _ (by cases u : turn i; exact absurd u l; rfl)
  have b : playZ x ∈ M := Match.internal m m.omega_mem h (mirror_mem m 1 a h)
  have w := moved_in m 1 b
  have u : HoldsSide r .first x := ⟨b,iff_of_true (win _ b g) rfl⟩
  have v : HoldsSide r .first (cut 1 x) := ⟨w,iff_of_true (win _ w (twin g k)) rfl⟩
  apply impossible m r u v le_rfl j
  intro i l
  obtain rfl : i = 0 := by omega
  rw [gap k j,g 0 rfl]
  change (σ []).val ∈ natZ (n+1)
  rw [← f]
  exact natZ_lt.mpr (Nat.lt_succ_self _)

theorem no_second (m : ModelsZF M) (r : Selection M (space M omegaZ))
    (h : strategyZ σ ∈ M) (win : ∀ x : Play X₀, playZ x ∈ M → Follows .second σ x →
      playZ x ∉ game r) : False := by
  let a : X₀ := ⟨_,natZ_in_omega 0⟩
  let x := against (mirror 0 a σ) σ
  have g : Follows .second σ x := against_second _ _
  have j : turn 0 ≠ Seat.second := by decide
  have k (i : ℕ) (l : turn i ≠ Seat.second) : x i = mirror 0 a σ (prefixAt x i) :=
    against_first _ _ _ (by cases u : turn i; rfl; exact absurd u l)
  have b : playZ x ∈ M := Match.internal m m.omega_mem (mirror_mem m 0 a h) h
  have w := moved_in m 0 b
  have u : HoldsSide r .second x := ⟨b,iff_of_false (win _ b g) (by decide)⟩
  have v : HoldsSide r .second (cut 0 x) := ⟨w,iff_of_false (win _ w (twin g k)) (by decide)⟩
  exact impossible m r u v (by decide) j (fun _ t => (Nat.not_lt_zero _ t).elim)


theorem incompatible (m : ModelsZFC M) (a : Star.AD M) : False := by
  obtain ⟨r⟩ := selection_exists m.1 m.2 (m.1.power _ m.1.omega_mem)
  rcases a _ (internal m.1 r) with ⟨_,h,w⟩|⟨_,h,w⟩
  · exact no_first m.1 r h w
  exact no_second m.1 r h w

theorem missing_real (m : ModelsZF M) (a : Star.AD M) (d : ModelsZFC D) (s : D ⊆ M) :
    ∃ A ∈ M, A ⊆ omegaZ ∧ A ∉ D := by
  by_contra! bad
  exact incompatible d (ad_down m d.1 s (fun _ i =>
    bad _ (in_space.mp i).2 (in_space.mp i).1) a)

end
end CanonicalContinuum.TailGame.ByChoice
