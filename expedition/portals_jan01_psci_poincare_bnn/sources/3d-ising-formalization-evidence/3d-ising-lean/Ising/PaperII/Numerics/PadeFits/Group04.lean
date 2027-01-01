import Ising.PaperII.Numerics.PadeFits.Core
import Ising.PaperII.Numerics.PadeFits.Group03

/-!
# Paper II, appendix D.2: the reported Padé fits, groups 58–76 of `yFitGroups` (C77)

Kernel checks (`chRY_aux_groupCheck` by `decide +kernel`) of the groups 58 to 76 of `yFitGroups`
(38 fits): every fit has a Padé approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. The
argument `lam` is a scale `λ` that makes `v_c x(λ w)` integral (found offline; the check verifies
it).
-/

set_option autoImplicit false

namespace IsingGalois

/-- The groups 58 to 76 of `yFitGroups`. -/
def chRY_aux_groups04 : List (Bool × ℚ × ℚ × List ℤ) :=
  [(false, 2, 0.75, [-2, -1, 0, 1, 2]), (false, 2, 0.8, [-2, -1, 0, 1, 2]), (true, 0, 0.4, [-1]),
  (true, 0, 0.45, [-1]), (true, 0, 0.5, [-1]), (true, 0, 0.6, [0]), (true, 0, 0.65, [0]),
  (true, 0, 0.7, [0]), (true, 0, 0.75, [0]), (true, 0, 0.8, [0]), (true, 0.3, 0.4, [-2, -1]),
  (true, 0.3, 0.45, [-2, -1]), (true, 0.3, 0.5, [-2, -1]), (true, 0.3, 0.55, [-2, -1]),
  (true, 0.3, 0.6, [-2, 0]), (true, 0.3, 0.65, [-2, 0]), (true, 0.3, 0.7, [-2, -1, 0]),
  (true, 0.3, 0.75, [-2, -1, 0]), (true, 0.3, 0.8, [-2, -1])]

/-- Group 58: the selected `K_c`, `a = 2`, `θ = 0.75`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g058 : chRY_aux_GroupOK (false, 2, 0.75, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 2250000000) (by decide +kernel)

/-- Group 59: the selected `K_c`, `a = 2`, `θ = 0.8`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g059 : chRY_aux_GroupOK (false, 2, 0.8, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 2400000000) (by decide +kernel)

/-- Group 60: the higher `K_c`, `a = 0`, `θ = 0.4`, offsets `[-1]`. -/
theorem chRY_aux_g060 : chRY_aux_GroupOK (true, 0, 0.4, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 125000000000) (by decide +kernel)

/-- Group 61: the higher `K_c`, `a = 0`, `θ = 0.45`, offsets `[-1]`. -/
theorem chRY_aux_g061 : chRY_aux_GroupOK (true, 0, 0.45, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 421875000000) (by decide +kernel)

/-- Group 62: the higher `K_c`, `a = 0`, `θ = 0.5`, offsets `[-1]`. -/
theorem chRY_aux_g062 : chRY_aux_GroupOK (true, 0, 0.5, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 156250000000) (by decide +kernel)

/-- Group 63: the higher `K_c`, `a = 0`, `θ = 0.6`, offsets `[0]`. -/
theorem chRY_aux_g063 : chRY_aux_GroupOK (true, 0, 0.6, [0]) :=
  chRY_aux_groupOK_of_check (lam := 562500000000) (by decide +kernel)

/-- Group 64: the higher `K_c`, `a = 0`, `θ = 0.65`, offsets `[0]`. -/
theorem chRY_aux_g064 : chRY_aux_GroupOK (true, 0, 0.65, [0]) :=
  chRY_aux_groupOK_of_check (lam := 2640625000000) (by decide +kernel)

/-- Group 65: the higher `K_c`, `a = 0`, `θ = 0.7`, offsets `[0]`. -/
theorem chRY_aux_g065 : chRY_aux_GroupOK (true, 0, 0.7, [0]) :=
  chRY_aux_groupOK_of_check (lam := 1531250000000) (by decide +kernel)

/-- Group 66: the higher `K_c`, `a = 0`, `θ = 0.75`, offsets `[0]`. -/
theorem chRY_aux_g066 : chRY_aux_GroupOK (true, 0, 0.75, [0]) :=
  chRY_aux_groupOK_of_check (lam := 703125000000) (by decide +kernel)

/-- Group 67: the higher `K_c`, `a = 0`, `θ = 0.8`, offsets `[0]`. -/
theorem chRY_aux_g067 : chRY_aux_GroupOK (true, 0, 0.8, [0]) :=
  chRY_aux_groupOK_of_check (lam := 250000000000) (by decide +kernel)

/-- Group 68: the higher `K_c`, `a = 0.3`, `θ = 0.4`, offsets `[-2, -1]`. -/
theorem chRY_aux_g068 : chRY_aux_GroupOK (true, 0.3, 0.4, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 162500000000) (by decide +kernel)

/-- Group 69: the higher `K_c`, `a = 0.3`, `θ = 0.45`, offsets `[-2, -1]`. -/
theorem chRY_aux_g069 : chRY_aux_GroupOK (true, 0.3, 0.45, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 548437500000) (by decide +kernel)

/-- Group 70: the higher `K_c`, `a = 0.3`, `θ = 0.5`, offsets `[-2, -1]`. -/
theorem chRY_aux_g070 : chRY_aux_GroupOK (true, 0.3, 0.5, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 203125000000) (by decide +kernel)

/-- Group 71: the higher `K_c`, `a = 0.3`, `θ = 0.55`, offsets `[-2, -1]`. -/
theorem chRY_aux_g071 : chRY_aux_GroupOK (true, 0.3, 0.55, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 2457812500000) (by decide +kernel)

/-- Group 72: the higher `K_c`, `a = 0.3`, `θ = 0.6`, offsets `[-2, 0]`. -/
theorem chRY_aux_g072 : chRY_aux_GroupOK (true, 0.3, 0.6, [-2, 0]) :=
  chRY_aux_groupOK_of_check (lam := 731250000000) (by decide +kernel)

/-- Group 73: the higher `K_c`, `a = 0.3`, `θ = 0.65`, offsets `[-2, 0]`. -/
theorem chRY_aux_g073 : chRY_aux_GroupOK (true, 0.3, 0.65, [-2, 0]) :=
  chRY_aux_groupOK_of_check (lam := 264062500000) (by decide +kernel)

/-- Group 74: the higher `K_c`, `a = 0.3`, `θ = 0.7`, offsets `[-2, -1, 0]`. -/
theorem chRY_aux_g074 : chRY_aux_GroupOK (true, 0.3, 0.7, [-2, -1, 0]) :=
  chRY_aux_groupOK_of_check (lam := 1990625000000) (by decide +kernel)

/-- Group 75: the higher `K_c`, `a = 0.3`, `θ = 0.75`, offsets `[-2, -1, 0]`. -/
theorem chRY_aux_g075 : chRY_aux_GroupOK (true, 0.3, 0.75, [-2, -1, 0]) :=
  chRY_aux_groupOK_of_check (lam := 914062500000) (by decide +kernel)

/-- Group 76: the higher `K_c`, `a = 0.3`, `θ = 0.8`, offsets `[-2, -1]`. -/
theorem chRY_aux_g076 : chRY_aux_GroupOK (true, 0.3, 0.8, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 325000000000) (by decide +kernel)

/-- Every group of `chRY_aux_groups04` passes. -/
theorem chRY_aux_chunk04 : ∀ g ∈ chRY_aux_groups04, chRY_aux_GroupOK g := by
  simp only [chRY_aux_groups04, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨chRY_aux_g058, chRY_aux_g059, chRY_aux_g060, chRY_aux_g061, chRY_aux_g062, chRY_aux_g063,
    chRY_aux_g064, chRY_aux_g065, chRY_aux_g066, chRY_aux_g067, chRY_aux_g068, chRY_aux_g069,
    chRY_aux_g070, chRY_aux_g071, chRY_aux_g072, chRY_aux_g073, chRY_aux_g074, chRY_aux_g075,
    chRY_aux_g076⟩

end IsingGalois
