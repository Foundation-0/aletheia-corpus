import Continuum.TailLegality
namespace CanonicalContinuum.TailGame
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

theorem no_first (m : ModelsZF M) (r : ∀ a ∈ M, a ⊆ w₀ → OD M a)
    (h : strategyZ σ ∈ M) (win : ∀ x : Play X₀, playZ x ∈ M → Follows .first σ x →
      playZ x ∈ payoff M) : False := by
  obtain ⟨n,f⟩ := omegaZ_cases (σ []).property
  let a : X₀ := ⟨_,natZ_in_omega (n+1)⟩
  let x := against σ (mirror 1 a σ)
  have g : Follows .first σ x := against_first _ _
  have j : turn 1 ≠ Seat.first := by decide
  have k (i : ℕ) (l : turn i ≠ Seat.first) : x i = mirror 1 a σ (prefixAt x i) :=
    against_second _ _ _ (by cases u : turn i; exact absurd u l; rfl)
  have b : playZ x ∈ M := Match.internal m m.omega_mem h (mirror_mem m 1 a h)
  have w := moved_in m 1 b
  have u : OnSide M .first x := ⟨b,iff_of_true (win _ b g) rfl⟩
  have v : OnSide M .first (cut 1 x) := ⟨w,iff_of_true (win _ w (twin g k)) rfl⟩
  apply impossible m r u v le_rfl j
  intro i l
  obtain rfl : i = 0 := by omega
  rw [gap k j,g 0 rfl]
  change (σ []).val ∈ natZ (n+1)
  rw [← f]
  exact natZ_lt.mpr (Nat.lt_succ_self _)

theorem no_second (m : ModelsZF M) (r : ∀ a ∈ M, a ⊆ w₀ → OD M a)
    (h : strategyZ σ ∈ M) (win : ∀ x : Play X₀, playZ x ∈ M → Follows .second σ x →
      playZ x ∉ payoff M) : False := by
  let a : X₀ := ⟨_,natZ_in_omega 0⟩
  let x := against (mirror 0 a σ) σ
  have g : Follows .second σ x := against_second _ _
  have j : turn 0 ≠ Seat.second := by decide
  have k (i : ℕ) (l : turn i ≠ Seat.second) : x i = mirror 0 a σ (prefixAt x i) :=
    against_first _ _ _ (by cases u : turn i; rfl; exact absurd u l)
  have b : playZ x ∈ M := Match.internal m m.omega_mem (mirror_mem m 0 a h) h
  have w := moved_in m 0 b
  have u : OnSide M .second x := ⟨b,iff_of_false (win _ b g) (by decide)⟩
  have v : OnSide M .second (cut 0 x) := ⟨w,iff_of_false (win _ w (twin g k)) (by decide)⟩
  exact impossible m r u v (by decide) j (fun _ t => (Nat.not_lt_zero _ t).elim)

theorem undetermined (m : ModelsZF M) (r : ∀ a ∈ M, a ⊆ w₀ → OD M a) :
    IsPayoff M w₀ (payoff M) ∧ OD M (payoff M) ∧ ¬ WinnerIn M w₀ (payoff M) := by
  refine ⟨(defined m).1,(defined m).2,?_⟩
  rintro (⟨_,h,w⟩|⟨_,h,w⟩)
  · exact no_first m r h w
  exact no_second m r h w

theorem new_real (m : ModelsZF M) (w : WinnerIn M w₀ (payoff M)) :
    ∃ a ∈ M, a ⊆ w₀ ∧ ¬ OD M a := by
  by_contra! r
  exact (undetermined m r).2.2 w

theorem universal (m : ModelsZF M) (d : UniversalOD M) :
    ∃ a ∈ M, a ⊆ w₀ ∧ a ∉ HOD M := by
  obtain ⟨a,h,p,r⟩ := new_real m (d _ m.omega_mem Ordinal.omega0_pos _
    (defined m).1 (defined m).2)
  exact ⟨_,h,p,fun i => r (HOD.od i)⟩

end
end CanonicalContinuum.TailGame
