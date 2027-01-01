import Ising.PaperII.Numerics.PadeFits.Core
import Ising.PaperII.Numerics.PadeFits.Group02

/-!
# Paper II, appendix D.2: the reported Padé fits, groups 39–57 of `yFitGroups` (C77)

Kernel checks (`chRY_aux_groupCheck` by `decide +kernel`) of the groups 39 to 57 of `yFitGroups`
(56 fits): every fit has a Padé approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. The
argument `lam` is a scale `λ` that makes `v_c x(λ w)` integral (found offline; the check verifies
it).
-/

set_option autoImplicit false

namespace IsingGalois

/-- The groups 39 to 57 of `yFitGroups`. -/
def chRY_aux_groups03 : List (Bool × ℚ × ℚ × List ℤ) :=
  [(false, 1, 0.65, [-2, 2]), (false, 1, 0.7, [-2, -1, 0, 1, 2]),
  (false, 1, 0.75, [-2, -1, 0, 1, 2]), (false, 1, 0.8, [-2, -1, 0, 1, 2]), (false, 1, 1, [2]),
  (false, 1.35, 0.45, [-1]), (false, 1.35, 0.6, [0, 1]), (false, 1.35, 0.65, [0, 1]),
  (false, 1.35, 0.7, [-2, 0, 1]), (false, 1.35, 0.75, [-2, 0, 1]), (false, 1.35, 0.8, [-2, 0, 1]),
  (false, 1.35, 1, [-2]), (false, 2, 0.4, [-1]), (false, 2, 0.45, [-1, 2]), (false, 2, 0.5, [0, 1]),
  (false, 2, 0.55, [-2, 0, 1]), (false, 2, 0.6, [-2, -1, 0, 1, 2]),
  (false, 2, 0.65, [-2, -1, 0, 1, 2]), (false, 2, 0.7, [-2, -1, 0, 1, 2])]

/-- Group 39: the selected `K_c`, `a = 1`, `θ = 0.65`, offsets `[-2, 2]`. -/
theorem chRY_aux_g039 : chRY_aux_GroupOK (false, 1, 0.65, [-2, 2]) :=
  chRY_aux_groupOK_of_check (lam := 16900000000) (by decide +kernel)

/-- Group 40: the selected `K_c`, `a = 1`, `θ = 0.7`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g040 : chRY_aux_GroupOK (false, 1, 0.7, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 9800000000) (by decide +kernel)

/-- Group 41: the selected `K_c`, `a = 1`, `θ = 0.75`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g041 : chRY_aux_GroupOK (false, 1, 0.75, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 4500000000) (by decide +kernel)

/-- Group 42: the selected `K_c`, `a = 1`, `θ = 0.8`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g042 : chRY_aux_GroupOK (false, 1, 0.8, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 1600000000) (by decide +kernel)

/-- Group 43: the selected `K_c`, `a = 1`, `θ = 1`, offsets `[2]`. -/
theorem chRY_aux_g043 : chRY_aux_GroupOK (false, 1, 1, [2]) :=
  chRY_aux_groupOK_of_check (lam := 2000000000) (by decide +kernel)

/-- Group 44: the selected `K_c`, `a = 1.35`, `θ = 0.45`, offsets `[-1]`. -/
theorem chRY_aux_g044 : chRY_aux_GroupOK (false, 1.35, 0.45, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 3172500000) (by decide +kernel)

/-- Group 45: the selected `K_c`, `a = 1.35`, `θ = 0.6`, offsets `[0, 1]`. -/
theorem chRY_aux_g045 : chRY_aux_GroupOK (false, 1.35, 0.6, [0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 4230000000) (by decide +kernel)

/-- Group 46: the selected `K_c`, `a = 1.35`, `θ = 0.65`, offsets `[0, 1]`. -/
theorem chRY_aux_g046 : chRY_aux_GroupOK (false, 1.35, 0.65, [0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 19857500000) (by decide +kernel)

/-- Group 47: the selected `K_c`, `a = 1.35`, `θ = 0.7`, offsets `[-2, 0, 1]`. -/
theorem chRY_aux_g047 : chRY_aux_GroupOK (false, 1.35, 0.7, [-2, 0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 11515000000) (by decide +kernel)

/-- Group 48: the selected `K_c`, `a = 1.35`, `θ = 0.75`, offsets `[-2, 0, 1]`. -/
theorem chRY_aux_g048 : chRY_aux_GroupOK (false, 1.35, 0.75, [-2, 0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 5287500000) (by decide +kernel)

/-- Group 49: the selected `K_c`, `a = 1.35`, `θ = 0.8`, offsets `[-2, 0, 1]`. -/
theorem chRY_aux_g049 : chRY_aux_GroupOK (false, 1.35, 0.8, [-2, 0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 1880000000) (by decide +kernel)

/-- Group 50: the selected `K_c`, `a = 1.35`, `θ = 1`, offsets `[-2]`. -/
theorem chRY_aux_g050 : chRY_aux_GroupOK (false, 1.35, 1, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 2350000000) (by decide +kernel)

/-- Group 51: the selected `K_c`, `a = 2`, `θ = 0.4`, offsets `[-1]`. -/
theorem chRY_aux_g051 : chRY_aux_GroupOK (false, 2, 0.4, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 1200000000) (by decide +kernel)

/-- Group 52: the selected `K_c`, `a = 2`, `θ = 0.45`, offsets `[-1, 2]`. -/
theorem chRY_aux_g052 : chRY_aux_GroupOK (false, 2, 0.45, [-1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 1350000000) (by decide +kernel)

/-- Group 53: the selected `K_c`, `a = 2`, `θ = 0.5`, offsets `[0, 1]`. -/
theorem chRY_aux_g053 : chRY_aux_GroupOK (false, 2, 0.5, [0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 1500000000) (by decide +kernel)

/-- Group 54: the selected `K_c`, `a = 2`, `θ = 0.55`, offsets `[-2, 0, 1]`. -/
theorem chRY_aux_g054 : chRY_aux_GroupOK (false, 2, 0.55, [-2, 0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 18150000000) (by decide +kernel)

/-- Group 55: the selected `K_c`, `a = 2`, `θ = 0.6`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g055 : chRY_aux_GroupOK (false, 2, 0.6, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 1800000000) (by decide +kernel)

/-- Group 56: the selected `K_c`, `a = 2`, `θ = 0.65`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g056 : chRY_aux_GroupOK (false, 2, 0.65, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 25350000000) (by decide +kernel)

/-- Group 57: the selected `K_c`, `a = 2`, `θ = 0.7`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g057 : chRY_aux_GroupOK (false, 2, 0.7, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 14700000000) (by decide +kernel)

/-- Every group of `chRY_aux_groups03` passes. -/
theorem chRY_aux_chunk03 : ∀ g ∈ chRY_aux_groups03, chRY_aux_GroupOK g := by
  simp only [chRY_aux_groups03, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨chRY_aux_g039, chRY_aux_g040, chRY_aux_g041, chRY_aux_g042, chRY_aux_g043, chRY_aux_g044,
    chRY_aux_g045, chRY_aux_g046, chRY_aux_g047, chRY_aux_g048, chRY_aux_g049, chRY_aux_g050,
    chRY_aux_g051, chRY_aux_g052, chRY_aux_g053, chRY_aux_g054, chRY_aux_g055, chRY_aux_g056,
    chRY_aux_g057⟩

end IsingGalois
