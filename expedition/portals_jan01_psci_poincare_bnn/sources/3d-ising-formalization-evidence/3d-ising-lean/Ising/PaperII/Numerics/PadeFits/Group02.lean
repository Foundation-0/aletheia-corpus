import Ising.PaperII.Numerics.PadeFits.Core
import Ising.PaperII.Numerics.PadeFits.Group01

/-!
# Paper II, appendix D.2: the reported Padé fits, groups 20–38 of `yFitGroups` (C77)

Kernel checks (`chRY_aux_groupCheck` by `decide +kernel`) of the groups 20 to 38 of `yFitGroups`
(55 fits): every fit has a Padé approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. The
argument `lam` is a scale `λ` that makes `v_c x(λ w)` integral (found offline; the check verifies
it).
-/

set_option autoImplicit false

namespace IsingGalois

/-- The groups 20 to 38 of `yFitGroups`. -/
def chRY_aux_groups02 : List (Bool × ℚ × ℚ × List ℤ) :=
  [(false, 0.5, 0.45, [-1, 1]), (false, 0.5, 0.5, [-2, -1]), (false, 0.5, 0.55, [-2, -1, 0, 2]),
  (false, 0.5, 0.6, [-2, -1, 0, 2]), (false, 0.5, 0.65, [-2, -1, 0, 2]),
  (false, 0.5, 0.7, [-2, -1, 0, 1, 2]), (false, 0.5, 0.75, [-2, -1, 1, 2]),
  (false, 0.5, 0.8, [-2, -1, 1, 2]), (false, 0.5, 1, [-2]), (false, 0.7, 0.4, [-1, 1, 2]),
  (false, 0.7, 0.45, [-2, -1, 1, 2]), (false, 0.7, 0.5, [-2, 0, 1, 2]), (false, 0.7, 0.55, [-2, 2]),
  (false, 0.7, 0.6, [-2, 2]), (false, 0.7, 0.65, [1, 2]), (false, 0.7, 0.7, [-2, 1, 2]),
  (false, 0.7, 0.75, [-1, 1]), (false, 0.7, 0.8, [-1, 1]), (false, 0.7, 1, [-2])]

/-- Group 20: the selected `K_c`, `a = 0.5`, `θ = 0.45`, offsets `[-1, 1]`. -/
theorem chRY_aux_g020 : chRY_aux_GroupOK (false, 0.5, 0.45, [-1, 1]) :=
  chRY_aux_groupOK_of_check (lam := 675000000) (by decide +kernel)

/-- Group 21: the selected `K_c`, `a = 0.5`, `θ = 0.5`, offsets `[-2, -1]`. -/
theorem chRY_aux_g021 : chRY_aux_GroupOK (false, 0.5, 0.5, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 750000000) (by decide +kernel)

/-- Group 22: the selected `K_c`, `a = 0.5`, `θ = 0.55`, offsets `[-2, -1, 0, 2]`. -/
theorem chRY_aux_g022 : chRY_aux_GroupOK (false, 0.5, 0.55, [-2, -1, 0, 2]) :=
  chRY_aux_groupOK_of_check (lam := 9075000000) (by decide +kernel)

/-- Group 23: the selected `K_c`, `a = 0.5`, `θ = 0.6`, offsets `[-2, -1, 0, 2]`. -/
theorem chRY_aux_g023 : chRY_aux_GroupOK (false, 0.5, 0.6, [-2, -1, 0, 2]) :=
  chRY_aux_groupOK_of_check (lam := 900000000) (by decide +kernel)

/-- Group 24: the selected `K_c`, `a = 0.5`, `θ = 0.65`, offsets `[-2, -1, 0, 2]`. -/
theorem chRY_aux_g024 : chRY_aux_GroupOK (false, 0.5, 0.65, [-2, -1, 0, 2]) :=
  chRY_aux_groupOK_of_check (lam := 12675000000) (by decide +kernel)

/-- Group 25: the selected `K_c`, `a = 0.5`, `θ = 0.7`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g025 : chRY_aux_GroupOK (false, 0.5, 0.7, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 7350000000) (by decide +kernel)

/-- Group 26: the selected `K_c`, `a = 0.5`, `θ = 0.75`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g026 : chRY_aux_GroupOK (false, 0.5, 0.75, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 1125000000) (by decide +kernel)

/-- Group 27: the selected `K_c`, `a = 0.5`, `θ = 0.8`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g027 : chRY_aux_GroupOK (false, 0.5, 0.8, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 1200000000) (by decide +kernel)

/-- Group 28: the selected `K_c`, `a = 0.5`, `θ = 1`, offsets `[-2]`. -/
theorem chRY_aux_g028 : chRY_aux_GroupOK (false, 0.5, 1, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 1500000000) (by decide +kernel)

/-- Group 29: the selected `K_c`, `a = 0.7`, `θ = 0.4`, offsets `[-1, 1, 2]`. -/
theorem chRY_aux_g029 : chRY_aux_GroupOK (false, 0.7, 0.4, [-1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 680000000) (by decide +kernel)

/-- Group 30: the selected `K_c`, `a = 0.7`, `θ = 0.45`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g030 : chRY_aux_GroupOK (false, 0.7, 0.45, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 2295000000) (by decide +kernel)

/-- Group 31: the selected `K_c`, `a = 0.7`, `θ = 0.5`, offsets `[-2, 0, 1, 2]`. -/
theorem chRY_aux_g031 : chRY_aux_GroupOK (false, 0.7, 0.5, [-2, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 850000000) (by decide +kernel)

/-- Group 32: the selected `K_c`, `a = 0.7`, `θ = 0.55`, offsets `[-2, 2]`. -/
theorem chRY_aux_g032 : chRY_aux_GroupOK (false, 0.7, 0.55, [-2, 2]) :=
  chRY_aux_groupOK_of_check (lam := 10285000000) (by decide +kernel)

/-- Group 33: the selected `K_c`, `a = 0.7`, `θ = 0.6`, offsets `[-2, 2]`. -/
theorem chRY_aux_g033 : chRY_aux_GroupOK (false, 0.7, 0.6, [-2, 2]) :=
  chRY_aux_groupOK_of_check (lam := 3060000000) (by decide +kernel)

/-- Group 34: the selected `K_c`, `a = 0.7`, `θ = 0.65`, offsets `[1, 2]`. -/
theorem chRY_aux_g034 : chRY_aux_GroupOK (false, 0.7, 0.65, [1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 14365000000) (by decide +kernel)

/-- Group 35: the selected `K_c`, `a = 0.7`, `θ = 0.7`, offsets `[-2, 1, 2]`. -/
theorem chRY_aux_g035 : chRY_aux_GroupOK (false, 0.7, 0.7, [-2, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 8330000000) (by decide +kernel)

/-- Group 36: the selected `K_c`, `a = 0.7`, `θ = 0.75`, offsets `[-1, 1]`. -/
theorem chRY_aux_g036 : chRY_aux_GroupOK (false, 0.7, 0.75, [-1, 1]) :=
  chRY_aux_groupOK_of_check (lam := 3825000000) (by decide +kernel)

/-- Group 37: the selected `K_c`, `a = 0.7`, `θ = 0.8`, offsets `[-1, 1]`. -/
theorem chRY_aux_g037 : chRY_aux_GroupOK (false, 0.7, 0.8, [-1, 1]) :=
  chRY_aux_groupOK_of_check (lam := 1360000000) (by decide +kernel)

/-- Group 38: the selected `K_c`, `a = 0.7`, `θ = 1`, offsets `[-2]`. -/
theorem chRY_aux_g038 : chRY_aux_GroupOK (false, 0.7, 1, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 1700000000) (by decide +kernel)

/-- Every group of `chRY_aux_groups02` passes. -/
theorem chRY_aux_chunk02 : ∀ g ∈ chRY_aux_groups02, chRY_aux_GroupOK g := by
  simp only [chRY_aux_groups02, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨chRY_aux_g020, chRY_aux_g021, chRY_aux_g022, chRY_aux_g023, chRY_aux_g024, chRY_aux_g025,
    chRY_aux_g026, chRY_aux_g027, chRY_aux_g028, chRY_aux_g029, chRY_aux_g030, chRY_aux_g031,
    chRY_aux_g032, chRY_aux_g033, chRY_aux_g034, chRY_aux_g035, chRY_aux_g036, chRY_aux_g037,
    chRY_aux_g038⟩

end IsingGalois
