import Ising.PaperII.Numerics.PadeFits.Core

/-!
# Paper II, appendix D.2: the reported Padé fits, groups 1–19 of `yFitGroups` (C77)

Kernel checks (`chRY_aux_groupCheck` by `decide +kernel`) of the groups 1 to 19 of `yFitGroups`
(34 fits): every fit has a Padé approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. The
argument `lam` is a scale `λ` that makes `v_c x(λ w)` integral (found offline; the check verifies
it).
-/

set_option autoImplicit false

namespace IsingGalois

/-- The groups 1 to 19 of `yFitGroups`. -/
def chRY_aux_groups01 : List (Bool × ℚ × ℚ × List ℤ) :=
  [(false, 0, 0.4, [-1]), (false, 0, 0.45, [-1]), (false, 0, 0.5, [-1]), (false, 0, 0.55, [-1]),
  (false, 0, 0.6, [0]), (false, 0, 0.65, [0]), (false, 0, 0.7, [0]), (false, 0, 0.75, [0]),
  (false, 0, 0.8, [0]), (false, 0.3, 0.4, [-2, -1]), (false, 0.3, 0.45, [-2, -1]),
  (false, 0.3, 0.5, [-2, -1]), (false, 0.3, 0.55, [-2, -1, 0]), (false, 0.3, 0.6, [-2, 0]),
  (false, 0.3, 0.65, [-2, 0]), (false, 0.3, 0.7, [-2, -1, 0]), (false, 0.3, 0.75, [-2, -1, 0]),
  (false, 0.3, 0.8, [-2, -1]), (false, 0.5, 0.4, [-2, -1, 1, 2])]

/-- Group 1: the selected `K_c`, `a = 0`, `θ = 0.4`, offsets `[-1]`. -/
theorem chRY_aux_g001 : chRY_aux_GroupOK (false, 0, 0.4, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 400000000) (by decide +kernel)

/-- Group 2: the selected `K_c`, `a = 0`, `θ = 0.45`, offsets `[-1]`. -/
theorem chRY_aux_g002 : chRY_aux_GroupOK (false, 0, 0.45, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 1350000000) (by decide +kernel)

/-- Group 3: the selected `K_c`, `a = 0`, `θ = 0.5`, offsets `[-1]`. -/
theorem chRY_aux_g003 : chRY_aux_GroupOK (false, 0, 0.5, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 500000000) (by decide +kernel)

/-- Group 4: the selected `K_c`, `a = 0`, `θ = 0.55`, offsets `[-1]`. -/
theorem chRY_aux_g004 : chRY_aux_GroupOK (false, 0, 0.55, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 6050000000) (by decide +kernel)

/-- Group 5: the selected `K_c`, `a = 0`, `θ = 0.6`, offsets `[0]`. -/
theorem chRY_aux_g005 : chRY_aux_GroupOK (false, 0, 0.6, [0]) :=
  chRY_aux_groupOK_of_check (lam := 1800000000) (by decide +kernel)

/-- Group 6: the selected `K_c`, `a = 0`, `θ = 0.65`, offsets `[0]`. -/
theorem chRY_aux_g006 : chRY_aux_GroupOK (false, 0, 0.65, [0]) :=
  chRY_aux_groupOK_of_check (lam := 8450000000) (by decide +kernel)

/-- Group 7: the selected `K_c`, `a = 0`, `θ = 0.7`, offsets `[0]`. -/
theorem chRY_aux_g007 : chRY_aux_GroupOK (false, 0, 0.7, [0]) :=
  chRY_aux_groupOK_of_check (lam := 4900000000) (by decide +kernel)

/-- Group 8: the selected `K_c`, `a = 0`, `θ = 0.75`, offsets `[0]`. -/
theorem chRY_aux_g008 : chRY_aux_GroupOK (false, 0, 0.75, [0]) :=
  chRY_aux_groupOK_of_check (lam := 2250000000) (by decide +kernel)

/-- Group 9: the selected `K_c`, `a = 0`, `θ = 0.8`, offsets `[0]`. -/
theorem chRY_aux_g009 : chRY_aux_GroupOK (false, 0, 0.8, [0]) :=
  chRY_aux_groupOK_of_check (lam := 800000000) (by decide +kernel)

/-- Group 10: the selected `K_c`, `a = 0.3`, `θ = 0.4`, offsets `[-2, -1]`. -/
theorem chRY_aux_g010 : chRY_aux_GroupOK (false, 0.3, 0.4, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 520000000) (by decide +kernel)

/-- Group 11: the selected `K_c`, `a = 0.3`, `θ = 0.45`, offsets `[-2, -1]`. -/
theorem chRY_aux_g011 : chRY_aux_GroupOK (false, 0.3, 0.45, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 1755000000) (by decide +kernel)

/-- Group 12: the selected `K_c`, `a = 0.3`, `θ = 0.5`, offsets `[-2, -1]`. -/
theorem chRY_aux_g012 : chRY_aux_GroupOK (false, 0.3, 0.5, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 650000000) (by decide +kernel)

/-- Group 13: the selected `K_c`, `a = 0.3`, `θ = 0.55`, offsets `[-2, -1, 0]`. -/
theorem chRY_aux_g013 : chRY_aux_GroupOK (false, 0.3, 0.55, [-2, -1, 0]) :=
  chRY_aux_groupOK_of_check (lam := 7865000000) (by decide +kernel)

/-- Group 14: the selected `K_c`, `a = 0.3`, `θ = 0.6`, offsets `[-2, 0]`. -/
theorem chRY_aux_g014 : chRY_aux_GroupOK (false, 0.3, 0.6, [-2, 0]) :=
  chRY_aux_groupOK_of_check (lam := 2340000000) (by decide +kernel)

/-- Group 15: the selected `K_c`, `a = 0.3`, `θ = 0.65`, offsets `[-2, 0]`. -/
theorem chRY_aux_g015 : chRY_aux_GroupOK (false, 0.3, 0.65, [-2, 0]) :=
  chRY_aux_groupOK_of_check (lam := 845000000) (by decide +kernel)

/-- Group 16: the selected `K_c`, `a = 0.3`, `θ = 0.7`, offsets `[-2, -1, 0]`. -/
theorem chRY_aux_g016 : chRY_aux_GroupOK (false, 0.3, 0.7, [-2, -1, 0]) :=
  chRY_aux_groupOK_of_check (lam := 6370000000) (by decide +kernel)

/-- Group 17: the selected `K_c`, `a = 0.3`, `θ = 0.75`, offsets `[-2, -1, 0]`. -/
theorem chRY_aux_g017 : chRY_aux_GroupOK (false, 0.3, 0.75, [-2, -1, 0]) :=
  chRY_aux_groupOK_of_check (lam := 2925000000) (by decide +kernel)

/-- Group 18: the selected `K_c`, `a = 0.3`, `θ = 0.8`, offsets `[-2, -1]`. -/
theorem chRY_aux_g018 : chRY_aux_GroupOK (false, 0.3, 0.8, [-2, -1]) :=
  chRY_aux_groupOK_of_check (lam := 1040000000) (by decide +kernel)

/-- Group 19: the selected `K_c`, `a = 0.5`, `θ = 0.4`, offsets `[-2, -1, 1, 2]`. -/
theorem chRY_aux_g019 : chRY_aux_GroupOK (false, 0.5, 0.4, [-2, -1, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 600000000) (by decide +kernel)

/-- Every group of `chRY_aux_groups01` passes. -/
theorem chRY_aux_chunk01 : ∀ g ∈ chRY_aux_groups01, chRY_aux_GroupOK g := by
  simp only [chRY_aux_groups01, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨chRY_aux_g001, chRY_aux_g002, chRY_aux_g003, chRY_aux_g004, chRY_aux_g005, chRY_aux_g006,
    chRY_aux_g007, chRY_aux_g008, chRY_aux_g009, chRY_aux_g010, chRY_aux_g011, chRY_aux_g012,
    chRY_aux_g013, chRY_aux_g014, chRY_aux_g015, chRY_aux_g016, chRY_aux_g017, chRY_aux_g018,
    chRY_aux_g019⟩

end IsingGalois
