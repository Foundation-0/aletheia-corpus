import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Numerics.CoefficientTables.Poly
import Ising.PaperII.Numerics.CoefficientTables.Table

/-!
# Paper II, appendix D: the table rows `B_n` through `n = 10` (C100)

The statement is word for word the challenge theorem of `IsingGaloisPressure/Challenge.lean`. The
proof is the kernel computation of the walk-tree recursion at `Y = 2^{80}`, budget 10 (files
`TbnK*`: 726 table entries in `TbnKTab01` … `TbnKTab12`, six subtrees and the root check
`tbnK_check_ten` in `TbnKTable`), turned into the polynomial identities by
`tbnK_rows_of_check` (M10); the height bound of the table rows is a further kernel check.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace IsingGalois

/-- **C100 (appendix D, the data, rows 1 … 10).** The first ten rows of the table are the
coefficients of the polynomials `B_1, …, B_10` defined in section 4 (C54 states `n ≤ 3`; for
`n ≥ 11` the agreement with `Bpoly n` is the dataset's claim and is not stated). -/
theorem data_table_rows_ten : ∀ n ∈ Finset.Icc 1 10, dataB n = Bpoly n := by
  exact Ising3D.tbnK_rows_of_check 10 (by norm_num) Ising3D.tbnK_check_ten (by decide +kernel)

end IsingGalois
