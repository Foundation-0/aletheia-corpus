import Ising.PaperII.Numerics.PadeFits.Core
import Ising.PaperII.Numerics.PadeFits.Group05

/-!
# Paper II, appendix D.2: the reported Padé fits, groups 96–114 of `yFitGroups` (C77)

Kernel checks (`chRY_aux_groupCheck` by `decide +kernel`) of the groups 96 to 114 of `yFitGroups`
(59 fits): every fit has a Padé approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. The
argument `lam` is a scale `λ` that makes `v_c x(λ w)` integral (found offline; the check verifies
it).
-/

set_option autoImplicit false

namespace IsingGalois

/-- The groups 96 to 114 of `yFitGroups`. -/
def chRY_aux_groups06 : List (Bool × ℚ × ℚ × List ℤ) :=
  [(true, 0.7, 1, [-2]), (true, 1, 0.65, [-2, -1, 0, 1, 2]), (true, 1, 0.7, [-2, -1, 0, 1, 2]),
  (true, 1, 0.75, [-2, -1, 0, 1, 2]), (true, 1, 0.8, [-2, -1, 0, 1, 2]), (true, 1, 1, [2]),
  (true, 1.35, 0.45, [-1]), (true, 1.35, 0.6, [0, 1]), (true, 1.35, 0.65, [0, 1]),
  (true, 1.35, 0.7, [-2, 0, 1]), (true, 1.35, 0.75, [-2, 0, 1]), (true, 1.35, 0.8, [0, 1]),
  (true, 2, 0.4, [-1]), (true, 2, 0.45, [-1, 2]), (true, 2, 0.55, [-2, -1, 0, 1, 2]),
  (true, 2, 0.6, [-2, -1, 0, 1, 2]), (true, 2, 0.65, [-2, -1, 0, 1, 2]),
  (true, 2, 0.7, [-2, -1, 0, 1, 2]), (true, 2, 0.75, [-2])]

/-- Group 96: the higher `K_c`, `a = 0.7`, `θ = 1`, offsets `[-2]`. -/
theorem chRY_aux_g096 : chRY_aux_GroupOK (true, 0.7, 1, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 531250000000) (by decide +kernel)

/-- Group 97: the higher `K_c`, `a = 1`, `θ = 0.65`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g097 : chRY_aux_GroupOK (true, 1, 0.65, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 5281250000000) (by decide +kernel)

/-- Group 98: the higher `K_c`, `a = 1`, `θ = 0.7`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g098 : chRY_aux_GroupOK (true, 1, 0.7, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 3062500000000) (by decide +kernel)

/-- Group 99: the higher `K_c`, `a = 1`, `θ = 0.75`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g099 : chRY_aux_GroupOK (true, 1, 0.75, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 1406250000000) (by decide +kernel)

/-- Group 100: the higher `K_c`, `a = 1`, `θ = 0.8`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g100 : chRY_aux_GroupOK (true, 1, 0.8, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 500000000000) (by decide +kernel)

/-- Group 101: the higher `K_c`, `a = 1`, `θ = 1`, offsets `[2]`. -/
theorem chRY_aux_g101 : chRY_aux_GroupOK (true, 1, 1, [2]) :=
  chRY_aux_groupOK_of_check (lam := 625000000000) (by decide +kernel)

/-- Group 102: the higher `K_c`, `a = 1.35`, `θ = 0.45`, offsets `[-1]`. -/
theorem chRY_aux_g102 : chRY_aux_GroupOK (true, 1.35, 0.45, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 991406250000) (by decide +kernel)

/-- Group 103: the higher `K_c`, `a = 1.35`, `θ = 0.6`, offsets `[0, 1]`. -/
theorem chRY_aux_g103 : chRY_aux_GroupOK (true, 1.35, 0.6, [0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 1321875000000) (by decide +kernel)

/-- Group 104: the higher `K_c`, `a = 1.35`, `θ = 0.65`, offsets `[0, 1]`. -/
theorem chRY_aux_g104 : chRY_aux_GroupOK (true, 1.35, 0.65, [0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 6205468750000) (by decide +kernel)

/-- Group 105: the higher `K_c`, `a = 1.35`, `θ = 0.7`, offsets `[-2, 0, 1]`. -/
theorem chRY_aux_g105 : chRY_aux_GroupOK (true, 1.35, 0.7, [-2, 0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 3598437500000) (by decide +kernel)

/-- Group 106: the higher `K_c`, `a = 1.35`, `θ = 0.75`, offsets `[-2, 0, 1]`. -/
theorem chRY_aux_g106 : chRY_aux_GroupOK (true, 1.35, 0.75, [-2, 0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 1652343750000) (by decide +kernel)

/-- Group 107: the higher `K_c`, `a = 1.35`, `θ = 0.8`, offsets `[0, 1]`. -/
theorem chRY_aux_g107 : chRY_aux_GroupOK (true, 1.35, 0.8, [0, 1]) :=
  chRY_aux_groupOK_of_check (lam := 587500000000) (by decide +kernel)

/-- Group 108: the higher `K_c`, `a = 2`, `θ = 0.4`, offsets `[-1]`. -/
theorem chRY_aux_g108 : chRY_aux_GroupOK (true, 2, 0.4, [-1]) :=
  chRY_aux_groupOK_of_check (lam := 375000000000) (by decide +kernel)

/-- Group 109: the higher `K_c`, `a = 2`, `θ = 0.45`, offsets `[-1, 2]`. -/
theorem chRY_aux_g109 : chRY_aux_GroupOK (true, 2, 0.45, [-1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 421875000000) (by decide +kernel)

/-- Group 110: the higher `K_c`, `a = 2`, `θ = 0.55`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g110 : chRY_aux_GroupOK (true, 2, 0.55, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 5671875000000) (by decide +kernel)

/-- Group 111: the higher `K_c`, `a = 2`, `θ = 0.6`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g111 : chRY_aux_GroupOK (true, 2, 0.6, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 562500000000) (by decide +kernel)

/-- Group 112: the higher `K_c`, `a = 2`, `θ = 0.65`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g112 : chRY_aux_GroupOK (true, 2, 0.65, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 7921875000000) (by decide +kernel)

/-- Group 113: the higher `K_c`, `a = 2`, `θ = 0.7`, offsets `[-2, -1, 0, 1, 2]`. -/
theorem chRY_aux_g113 : chRY_aux_GroupOK (true, 2, 0.7, [-2, -1, 0, 1, 2]) :=
  chRY_aux_groupOK_of_check (lam := 4593750000000) (by decide +kernel)

/-- Group 114: the higher `K_c`, `a = 2`, `θ = 0.75`, offsets `[-2]`. -/
theorem chRY_aux_g114 : chRY_aux_GroupOK (true, 2, 0.75, [-2]) :=
  chRY_aux_groupOK_of_check (lam := 703125000000) (by decide +kernel)

/-- Every group of `chRY_aux_groups06` passes. -/
theorem chRY_aux_chunk06 : ∀ g ∈ chRY_aux_groups06, chRY_aux_GroupOK g := by
  simp only [chRY_aux_groups06, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨chRY_aux_g096, chRY_aux_g097, chRY_aux_g098, chRY_aux_g099, chRY_aux_g100, chRY_aux_g101,
    chRY_aux_g102, chRY_aux_g103, chRY_aux_g104, chRY_aux_g105, chRY_aux_g106, chRY_aux_g107,
    chRY_aux_g108, chRY_aux_g109, chRY_aux_g110, chRY_aux_g111, chRY_aux_g112, chRY_aux_g113,
    chRY_aux_g114⟩

end IsingGalois
