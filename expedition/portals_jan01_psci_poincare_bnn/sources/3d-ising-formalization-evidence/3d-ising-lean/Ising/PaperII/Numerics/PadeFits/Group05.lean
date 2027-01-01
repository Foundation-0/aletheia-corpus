import Ising.PaperII.Numerics.PadeFits.Core
import Ising.PaperII.Numerics.PadeFits.Group04

/-!
# Paper II, appendix D.2: the reported Padé fits, groups 77–95 of `yFitGroups` (C77)

Kernel checks (`chRY_aux_groupCheck` by `decide +kernel`) of the groups 77 to 95 of `yFitGroups`
(49 fits): every fit has a Padé approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. The
argument `lam` is a scale `λ` that makes `v_c x(λ w)` integral (found offline; the check verifies
it).
-/

set_option autoImplicit false

namespace IsingGalois

/-- The groups 77 to 95 of `yFitGroups`. -/
def chRY_aux_groups05 : List (Bool × ℚ × ℚ × List ℤ) :=
  [(true, 0.5, 0.4, [-2, 1]), (true, 0.5, 0.45, [-1]), (true, 0.5, 0.5, [-2, -1]),
  (true, 0.5, 0.55, [-2, -1, 0, 2]), (true, 0.5, 0.6, [-2, -1, 0, 2]),
  (true, 0.5, 0.65, [-2, -1, 0, 2]), (true, 0.5, 0.7, [-2, -1, 1, 2]),
  (true, 0.5, 0.75, [-2, -1, 1, 2]), (true, 0.5, 0.8, [-1, 1, 2]), (true, 0.5, 1, [-2]),
  (true, 0.7, 0.4, [-1, 1, 2]), (true, 0.7, 0.45, [-2, -1, 1, 2]), (true, 0.7, 0.5, [-2, 1]),
  (true, 0.7, 0.55, [-2]), (true, 0.7, 0.6, [-2, 2]), (true, 0.7, 0.65, [2]),
  (true, 0.7, 0.7, [-2, 1, 2]), (true, 0.7, 0.75, [-1, 1]), (true, 0.7, 0.8, [-1, 1])]

/-- Group 77: the higher `K_c`, `a = 0.5`, `θ = 0.4`, offsets `[-2, 1]`. -/
theorem chRY_aux_g077 : chRY_aux_GroupOK (true, 0.5, 0.4, [-2, 1]) :=
  chRY_aux_groupOK_of_check (lam := 187500000000) (by decide +kernel)

/-- Group 78: the higher `K_c`, `a = 0.5`, `θ = 0.45`, offsets `[-1]`. -/
theorem chRY_aux_g078 : chRY_aux_GroupOK (true, 0.5, 0.45, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 210937500000) (by decide +kernel)

/-- Group 79: the higher `K_c`, `a = 0.5`, `θ = 0.5`, offsets `[-2, -1]`. -/
theorem chRY_aux_g079 : chRY_aux_GroupOK (true, 0.5, 0.5, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 234375000000) (by decide +kernel)

/-- Group 80: the higher `K_c`, `a = 0.5`, `θ = 0.55`, offsets `[-2, -1, 0, 2]`. -/
theorem chRY_aux_g080 : chRY_aux_GroupOK (true, 0.5, 0.55, [-2, -1, 0, 2]) :=
  chRY_aux_groupOK_of_check (lam := 2835937500000) (by decide +kernel)

/-- Group 81: the higher `K_c`, `a = 0.5`, `θ = 0.6`, offsets `[-2, -1, 0, 2]`. -/
theorem chRY_aux_g081 : chRY_aux_GroupOK (true, 0.5, 0.6, [-2, -1, 0, 2]) :=
  chRY_aux_groupOK_of_check (lam := 281250000000) (by decide +kernel)

/-- Group 82: the higher `K_c`, `a = 0.5`, `θ = 0.65`, offsets `[-2, -1, 0, 2]`. -/
theorem chRY_aux_g082 : chRY_aux_GroupOK (true, 0.5, 0.65, [-2, -1, 0, 2]) :=
  chRY_aux_groupOK_of_check (lam := 3960937500000) (by decide +kernel)

/-- Group 83: the higher `K_c`, `a = 0.5`, `θ = 0.7`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g083 : chRY_aux_GroupOK (true, 0.5, 0.7, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 2296875000000) (by decide +kernel)

/-- Group 84: the higher `K_c`, `a = 0.5`, `θ = 0.75`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g084 : chRY_aux_GroupOK (true, 0.5, 0.75, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 351562500000) (by decide +kernel)

/-- Group 85: the higher `K_c`, `a = 0.5`, `θ = 0.8`, offsets `[-1, 1, 2]`. -/
theorem chRY_aux_g085 : chRY_aux_GroupOK (true, 0.5, 0.8, [-1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 375000000000) (by decide +kernel)

/-- Group 86: the higher `K_c`, `a = 0.5`, `θ = 1`, offsets `[-2]`. -/
theorem chRY_aux_g086 : chRY_aux_GroupOK (true, 0.5, 1, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 468750000000) (by decide +kernel)

/-- Group 87: the higher `K_c`, `a = 0.7`, `θ = 0.4`, offsets `[-1, 1, 2]`. -/
theorem chRY_aux_g087 : chRY_aux_GroupOK (true, 0.7, 0.4, [-1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 212500000000) (by decide +kernel)

/-- Group 88: the higher `K_c`, `a = 0.7`, `θ = 0.45`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g088 : chRY_aux_GroupOK (true, 0.7, 0.45, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 717187500000) (by decide +kernel)

/-- Group 89: the higher `K_c`, `a = 0.7`, `θ = 0.5`, offsets `[-2, 1]`. -/
theorem chRY_aux_g089 : chRY_aux_GroupOK (true, 0.7, 0.5, [-2, 1]) :=
  chRY_aux_groupOK_of_check (lam := 265625000000) (by decide +kernel)

/-- Group 90: the higher `K_c`, `a = 0.7`, `θ = 0.55`, offsets `[-2]`. -/
theorem chRY_aux_g090 : chRY_aux_GroupOK (true, 0.7, 0.55, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 3214062500000) (by decide +kernel)

/-- Group 91: the higher `K_c`, `a = 0.7`, `θ = 0.6`, offsets `[-2, 2]`. -/
theorem chRY_aux_g091 : chRY_aux_GroupOK (true, 0.7, 0.6, [-2, 2]) :=
  chRY_aux_groupOK_of_check (lam := 956250000000) (by decide +kernel)

/-- Group 92: the higher `K_c`, `a = 0.7`, `θ = 0.65`, offsets `[2]`. -/
theorem chRY_aux_g092 : chRY_aux_GroupOK (true, 0.7, 0.65, [2]) :=
  chRY_aux_groupOK_of_check (lam := 4489062500000) (by decide +kernel)

/-- Group 93: the higher `K_c`, `a = 0.7`, `θ = 0.7`, offsets `[-2, 1, 2]`. -/
theorem chRY_aux_g093 : chRY_aux_GroupOK (true, 0.7, 0.7, [-2, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 2603125000000) (by decide +kernel)

/-- Group 94: the higher `K_c`, `a = 0.7`, `θ = 0.75`, offsets `[-1, 1]`. -/
theorem chRY_aux_g094 : chRY_aux_GroupOK (true, 0.7, 0.75, [-1, 1]) :=
  chRY_aux_groupOK_of_check (lam := 1195312500000) (by decide +kernel)

/-- Group 95: the higher `K_c`, `a = 0.7`, `θ = 0.8`, offsets `[-1, 1]`. -/
theorem chRY_aux_g095 : chRY_aux_GroupOK (true, 0.7, 0.8, [-1, 1]) :=
  chRY_aux_groupOK_of_check (lam := 425000000000) (by decide +kernel)

/-- Every group of `chRY_aux_groups05` passes. -/
theorem chRY_aux_chunk05 : ∀ g ∈ chRY_aux_groups05, chRY_aux_GroupOK g := by
  simp only [chRY_aux_groups05, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨chRY_aux_g077, chRY_aux_g078, chRY_aux_g079, chRY_aux_g080, chRY_aux_g081, chRY_aux_g082,
    chRY_aux_g083, chRY_aux_g084, chRY_aux_g085, chRY_aux_g086, chRY_aux_g087, chRY_aux_g088,
    chRY_aux_g089, chRY_aux_g090, chRY_aux_g091, chRY_aux_g092, chRY_aux_g093, chRY_aux_g094,
    chRY_aux_g095⟩

end IsingGalois
