import Ising.PaperII.MagneticField.Matchings.Main
import Ising.PaperII.Automata.GreenFunctions.Main
import Ising.PaperII.Automata.TransitionSystems.Main

/-!
# Stage ExAM: definitions for the reduction of the dense field inverse

Definitions for `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
subsection `field:app-dense` (tex l.4062-4083): the matrices of equation `field:dense-inverse`,
the symbol `field:symbol`, the onsite matrix `a(v)` of equation `field:rank-one`, and the
ordinary rational Green arrays.

**Matrices on the decorated torus** (ring-generic, weights `v, q` in a commutative ring `R`;
the cells are ordered lexicographically by `exAL_ckey`, the field stub is the label `13`):
* `exAM_u R L`: the indicator column `u` of all field stubs;
* `exAM_Ds R L`: the diagonal projection `D_s` onto the field stubs;
* `exAM_Lt R L`: the matrix `𝖫` whose entry on two field stubs is `1` when the row cell is
  later than the column cell, and `0` otherwise;
* `exAM_Aloc R L v = A_{loc,L}`: the skew matrix with only local and physical edges
  (`exAL_AL R L v 0`);
* `exAM_BL R L v q = A_{loc,L} - q D_s` and `exAM_CL R L v q = B_L + q u uᵗ`.

**Symbol.** `exAM_Lau R = R[X₁^{±1}, X₂^{±1}, X₃^{±1}]`, `exAM_symbol R v q = 𝓑(v, q, X)`
(equation `field:symbol`, for a thermal weight `v` and a field weight `q` in the Laurent ring),
`exAM_hop R = ∑_i (E_{a_i b_i} - E_{b_i a_i})`, `exAM_B1 R v = 𝓑(v, 0, 1)` and
`exAM_a R v = 𝓑(v, 0, 1)⁻¹`, the matrix `a(v)` of the paper.

**Ordinary Green arrays.** `exAM_Bhat = 𝓑(v X₁X₂X₃, q, X)` is a polynomial matrix in the five
variables `(v, q, X₁, X₂, X₃)` (indices `0, 1, 2, 3, 4`), `exAM_Ghat` its inverse over
`ℤ⟦v, q, X₁, X₂, X₃⟧`; `exAM_B1hat` and `exAM_ahat` are `𝓑(v, 0, 1)` and `a(v)` in the same
five-variable rings. `exAM_ghat lab y` is the coefficient array of `Ĝ_{αβ}` (`lab = inl (α, β)`)
or of `a_{αβ}` (`lab = inr (α, β)`), extended by zero to `ℤ⁵`; `exAM_num lab / exAM_den lab` is
its rational form (adjugate entry over determinant).

**Specialisations.** `exAM_Sp p = (ℤ/2^p)⟦v, q⟧`, `exAM_BLp p L`, `exAM_CLp p L`, `exAM_ap p`
are the matrices over that ring with `v = X 0`, `q = X 1`; `exAM_link`, `exAM_chainSrc`,
`exAM_chainDst` describe the chains of the expansion of an entry of `A_L⁻¹`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- `2n + 5 ≠ 0`. -/
instance exAM_neZero (n : ℕ) : NeZero (2 * n + 5) := ⟨by omega⟩

/-! ### The matrices of equation `field:dense-inverse` -/

section Matrices

variable (R : Type*) [CommRing R]

/-- The indicator column `u` of all field stubs: `u_{(r, α)} = 1` if `α = 13`, else `0`
(tex l.4064). -/
def exAM_u (L : ℕ) : exAL_Vtx L → R :=
  fun x ↦ if exAL_label x = 13 then 1 else 0

/-- The diagonal projection `D_s` onto the field stubs (tex l.4064). -/
def exAM_Ds (L : ℕ) [NeZero L] : Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  Matrix.diagonal (exAM_u R L)

/-- The matrix `𝖫`: its entry on two field stubs is `1` when the row cell is later than the
column cell in the lexicographic order of the cells, and `0` otherwise; all other entries
vanish (tex l.4064). -/
def exAM_Lt (L : ℕ) [NeZero L] : Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  Matrix.of fun x y ↦
    if exAL_label x = 13 ∧ exAL_label y = 13 ∧
      exAL_ckey L (exAL_site y) < exAL_ckey L (exAL_site x) then 1 else 0

/-- The skew matrix `A_{loc,L}` with only local and physical edges (tex l.4064): the matrix
`A_L(v, q)` at `q = 0`. -/
def exAM_Aloc (L : ℕ) [NeZero L] (v : R) : Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  exAL_AL R L v 0

/-- `B_L = A_{loc,L} - q D_s` (tex l.4066). -/
def exAM_BL (L : ℕ) [NeZero L] (v q : R) : Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  exAM_Aloc R L v - q • exAM_Ds R L

/-- `C_L = B_L + q u uᵗ` (tex l.4066). -/
def exAM_CL (L : ℕ) [NeZero L] (v q : R) : Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  exAM_BL R L v q + q • Matrix.vecMulVec (exAM_u R L) (exAM_u R L)

/-! ### The symbol -/

/-- The matrix `∑_i (E_{a_i b_i} - E_{b_i a_i})`, `(a_i) = (1, 3, 5)`, `(b_i) = (7, 9, 11)`:
the intercell part of the symbol at `X = 1`. -/
def exAM_hop : Matrix (Fin 22) (Fin 22) R :=
  ∑ i : Fin 3, (Matrix.single (exAL_out i) (exAL_in i) 1 -
    Matrix.single (exAL_in i) (exAL_out i) 1)

/-- The matrix unit `E_{ss}` of the field stub `s = 13`. -/
def exAM_Ess : Matrix (Fin 22) (Fin 22) R :=
  Matrix.single 13 13 1

/-- The symbol at `q = 0`, `X = 1`: `𝓑(v, 0, 1) = A₀ + v ∑_i (E_{a_i b_i} - E_{b_i a_i})`
(tex l.4076). -/
def exAM_B1 (v : R) : Matrix (Fin 22) (Fin 22) R :=
  exAL_A0 R + v • exAM_hop R

/-- The onsite matrix `a(v) = 𝓑(v, 0, 1)⁻¹` (tex l.4076). -/
noncomputable def exAM_a (v : R) : Matrix (Fin 22) (Fin 22) R :=
  (exAM_B1 R v)⁻¹

/-- The Laurent polynomial ring `R[X₁^{±1}, X₂^{±1}, X₃^{±1}]`; the monomial `X^r` is
`AddMonoidAlgebra.single r 1`, `r ∈ ℤ³`. -/
abbrev exAM_Lau : Type _ := AddMonoidAlgebra R (Fin 3 → ℤ)

/-- The Laurent monomial `X^r`. -/
noncomputable def exAM_mono (r : Fin 3 → ℤ) : exAM_Lau R :=
  AddMonoidAlgebra.single r 1

/-- The symbol `𝓑(v, q, X) = A₀ + v ∑_i (X_i E_{a_i b_i} - X_i⁻¹ E_{b_i a_i}) - q E_{ss}`,
`s = 13` (equation `field:symbol`), for a thermal weight `v` and a field weight `q` in the
Laurent ring. -/
noncomputable def exAM_symbol (v q : exAM_Lau R) : Matrix (Fin 22) (Fin 22) (exAM_Lau R) :=
  exAL_A0 (exAM_Lau R) +
    v • ∑ i : Fin 3, (Matrix.single (exAL_out i) (exAL_in i) (exAM_mono R (cubAK_unit i)) -
      Matrix.single (exAL_in i) (exAL_out i) (exAM_mono R (-cubAK_unit i))) -
    q • exAM_Ess (exAM_Lau R)

end Matrices

/-! ### The ordinary rational Green arrays -/

/-- The polynomial matrix `𝓑̂ = 𝓑(v X₁X₂X₃, q, X)` over `ℤ[v, q, X₁, X₂, X₃]` (variables
`0 = v`, `1 = q`, `i + 2 = X_{i+1}`): the entry `(a_i, b_i)` is `v X₁X₂X₃ · X_i`, the entry
`(b_i, a_i)` is `-v X₁X₂X₃ / X_i`, the entry `(13, 13)` is `-q`, and the other entries are
those of `A₀` (tex l.4081). -/
noncomputable def exAM_Bhat : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ) :=
  exAL_A0 (MvPolynomial (Fin 5) ℤ) +
    ∑ i : Fin 3,
      (Matrix.single (exAL_out i) (exAL_in i)
          (MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ.succ) *
            MvPolynomial.X i.succ.succ) -
        Matrix.single (exAL_in i) (exAL_out i)
          (MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ.succ)) -
    Matrix.single 13 13 (MvPolynomial.X 1)

/-- The ordinary Green matrix `Ĝ = 𝓑̂⁻¹` over `ℤ⟦v, q, X₁, X₂, X₃⟧` (tex l.4081). -/
noncomputable def exAM_Ghat : Matrix (Fin 22) (Fin 22) (MvPowerSeries (Fin 5) ℤ) :=
  (exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom)⁻¹

/-- The matrix `𝓑(v, 0, 1)` over `ℤ[v, q, X₁, X₂, X₃]` (only the variable `0 = v` occurs). -/
noncomputable def exAM_B1hat : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 5) ℤ) :=
  exAM_B1 (MvPolynomial (Fin 5) ℤ) (MvPolynomial.X 0)

/-- The onsite matrix `a(v) = 𝓑(v, 0, 1)⁻¹` as a matrix over `ℤ⟦v, q, X₁, X₂, X₃⟧` (only the
variable `0 = v` occurs). -/
noncomputable def exAM_ahat : Matrix (Fin 22) (Fin 22) (MvPowerSeries (Fin 5) ℤ) :=
  (exAM_B1hat.map MvPolynomial.coeToMvPowerSeries.ringHom)⁻¹

/-- Labels of the rational arrays of the normal form: `inl (α, β)` is the entry `Ĝ_{αβ}` of the
ordinary Green matrix, `inr (α, β)` the entry `a_{αβ}(v)` of the onsite matrix. -/
abbrev exAM_Lab : Type := (Fin 22 × Fin 22) ⊕ (Fin 22 × Fin 22)

/-- The integral power series in `(v, q, X₁, X₂, X₃)` of a label. -/
noncomputable def exAM_series : exAM_Lab → MvPowerSeries (Fin 5) ℤ
  | .inl q => exAM_Ghat q.1 q.2
  | .inr q => exAM_ahat q.1 q.2

/-- The numerator of the rational form of the series of a label: an adjugate entry. -/
noncomputable def exAM_num : exAM_Lab → MvPolynomial (Fin 5) ℤ
  | .inl q => exAM_Bhat.adjugate q.1 q.2
  | .inr q => exAM_B1hat.adjugate q.1 q.2

/-- The denominator of the rational form of the series of a label: `det 𝓑̂` or
`det 𝓑(v, 0, 1)`. -/
noncomputable def exAM_den : exAM_Lab → MvPolynomial (Fin 5) ℤ
  | .inl _ => exAM_Bhat.det
  | .inr _ => exAM_B1hat.det

/-- The coefficient array of the series of a label, extended by zero to `ℤ⁵`:
`ĝ_{lab}(y) = [v^{y₀} q^{y₁} X^{(y₂, y₃, y₄)}] series(lab)` if all `y_j ≥ 0`, and `0` otherwise.
-/
noncomputable def exAM_ghat (lab : exAM_Lab) (y : Fin 5 → ℤ) : ℤ :=
  if ∀ j, 0 ≤ y j then
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ (y j).toNat) (exAM_series lab)
  else 0

/-- The ring homomorphism `ℤ[v, q, X₁, X₂, X₃] → ℤ[v, q][X₁^{±1}, X₂^{±1}, X₃^{±1}]` sending the
polynomial variables to the corresponding Laurent monomials. -/
noncomputable def exAM_hatHom :
    MvPolynomial (Fin 5) ℤ →+* exAM_Lau (MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Fin.cons (AddMonoidAlgebra.single 0 (MvPolynomial.X 0))
      (Fin.cons (AddMonoidAlgebra.single 0 (MvPolynomial.X 1))
        fun i : Fin 3 ↦ AddMonoidAlgebra.single (cubAK_unit i) 1))

/-! ### The coefficients of `Ĝ` in the thermal variable

The coefficient of `v^ν` in `Ĝ` is a polynomial matrix in `(q, X₁, X₂, X₃)` (variables
`0 = q`, `i + 1 = X_{i+1}` of `MvPolynomial (Fin 4) ℤ`), given by the geometric expansion. -/

/-- The matrix `A₀ - q E_{ss}` over `ℤ[q, X₁, X₂, X₃]`: the part of `𝓑̂` of degree `0` in `v`. -/
noncomputable def exAM_M0 : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ) :=
  exAL_A0 (MvPolynomial (Fin 4) ℤ) - Matrix.single 13 13 (MvPolynomial.X 0)

/-- The inverse `a₀ + q a₀ E_{ss} a₀`, `a₀ = A₀⁻¹`, of `A₀ - q E_{ss}` over
`ℤ[q, X₁, X₂, X₃]`. -/
noncomputable def exAM_N0 : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ) :=
  ((exAL_A0 ℤ)⁻¹).map (Int.castRingHom _) +
    (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) • (((exAL_A0 ℤ)⁻¹).map (Int.castRingHom _) *
      (Matrix.single 13 13 1 : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ)) *
      ((exAL_A0 ℤ)⁻¹).map (Int.castRingHom _))

/-- The coefficient of `v` in `𝓑̂`: the entry `(a_i, b_i)` is `X₁X₂X₃ · X_i` and the entry
`(b_i, a_i)` is `-X₁X₂X₃ / X_i`. -/
noncomputable def exAM_M1 : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ) :=
  ∑ i : Fin 3,
    (Matrix.single (exAL_out i) (exAL_in i)
        ((∏ j : Fin 3, MvPolynomial.X j.succ) * MvPolynomial.X i.succ) -
      Matrix.single (exAL_in i) (exAL_out i) (∏ j ∈ univ.erase i, MvPolynomial.X j.succ))

/-- The coefficient of `v^ν` in `Ĝ`: `(-N₀ M₁)^ν N₀`, a polynomial matrix in
`(q, X₁, X₂, X₃)`. -/
noncomputable def exAM_Mhat (ν : ℕ) : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ) :=
  (-(exAM_N0 * exAM_M1)) ^ ν * exAM_N0

/-- The slice map `R[Y₁, …, Y_n]⟦v⟧ → R⟦v, Y₁, …, Y_n⟧`: the coefficient of `v^{m₀} Y^{m'}` of
the image of `F` is the coefficient of `Y^{m'}` in the coefficient of `v^{m₀}` of `F`. -/
noncomputable def exAM_sliceFun (n : ℕ) (R : Type*) [CommRing R]
    (F : PowerSeries (MvPolynomial (Fin n) R)) : MvPowerSeries (Fin (n + 1)) R :=
  fun m ↦ (PowerSeries.coeff (m 0) F).coeff
    (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ m j.succ)

/-- The local Green coefficient `g_{αβ}(r; ν, κ)`, the coefficient of `v^ν q^κ X^r` in the
inverse of the symbol `𝓑(v, q, X)`, expressed through the ordinary array by the index shift
`y = r + (ν, ν, ν)`; it is `0` when some `r_i + ν < 0`. -/
noncomputable def exAM_gam (α β : Fin 22) (ν κ : ℕ) (r : Fin 3 → ℤ) : ℤ :=
  exAM_ghat (.inl (α, β)) (Fin.cons (ν : ℤ) (Fin.cons (κ : ℤ) fun i ↦ r i + ν))

/-! ### The matrices over `(ℤ/2^p)⟦v, q⟧` -/

/-- The ring `R_p⟦v, q⟧ = (ℤ/2^p)⟦v, q⟧` (variable `0` is `v`, variable `1` is `q`). -/
abbrev exAM_Sp (p : ℕ) : Type := MvPowerSeries (Fin 2) (ZMod (2 ^ p))

/-- `B_L` over `R_p⟦v, q⟧`. -/
noncomputable def exAM_BLp (p L : ℕ) [NeZero L] :
    Matrix (exAL_Vtx L) (exAL_Vtx L) (exAM_Sp p) :=
  exAM_BL (exAM_Sp p) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)

/-- `C_L` over `R_p⟦v, q⟧`. -/
noncomputable def exAM_CLp (p L : ℕ) [NeZero L] :
    Matrix (exAL_Vtx L) (exAL_Vtx L) (exAM_Sp p) :=
  exAM_CL (exAM_Sp p) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)

/-- `𝖫` over `R_p⟦v, q⟧`. -/
noncomputable def exAM_Ltp (p L : ℕ) [NeZero L] :
    Matrix (exAL_Vtx L) (exAL_Vtx L) (exAM_Sp p) :=
  exAM_Lt (exAM_Sp p) L

/-- The onsite matrix `a(v)` over `R_p⟦v, q⟧`. -/
noncomputable def exAM_ap (p : ℕ) : Matrix (Fin 22) (Fin 22) (exAM_Sp p) :=
  exAM_a (exAM_Sp p) (MvPowerSeries.X 0)

/-- One link of the expansion of an entry of `A_L⁻¹` between the vertices `x` and `y`: the
entry `(B_L⁻¹)_{xy}` (`r = false`), or the cell-independent rank-one term
`a_{αs}(v) a_{sβ}(v)`, `α, β` the labels of `x, y` and `s = 13` (`r = true`). -/
noncomputable def exAM_link (p L : ℕ) [NeZero L] (r : Bool) (x y : exAL_Vtx L) : exAM_Sp p :=
  if r then exAM_ap p (exAL_label x) 13 * exAM_ap p 13 (exAL_label y)
  else (exAM_BLp p L)⁻¹ x y

/-- The configurations of `a` insertions of `𝖫` on the torus of size `L`: for each insertion a
row cell `(z j).1` and a column cell `(z j).2` with the column cell earlier than the row cell
in the lexicographic order. -/
def exAM_insSet (L a : ℕ) [NeZero L] : Finset (Fin a → InfraSite L × InfraSite L) :=
  univ.filter fun z ↦ ∀ j, exAL_ckey L (z j).2 < exAL_ckey L (z j).1

/-- The row vertices of the `a + 1` links of a chain from `x` through `a` insertions of `𝖫`:
`x`, then the field stubs of the column cells `(z j).2` of the insertions. -/
def exAM_chainSrc {L a : ℕ} (x : exAL_Vtx L) (z : Fin a → InfraSite L × InfraSite L) :
    Fin (a + 1) → exAL_Vtx L :=
  Fin.cons x fun j ↦ exAL_cell L (z j).2 13

/-- The column vertices of the `a + 1` links of a chain to `y` through `a` insertions of `𝖫`:
the field stubs of the row cells `(z j).1` of the insertions, then `y`. -/
def exAM_chainDst {L a : ℕ} (y : exAL_Vtx L) (z : Fin a → InfraSite L × InfraSite L) :
    Fin (a + 1) → exAL_Vtx L :=
  Fin.snoc (α := fun _ ↦ exAL_Vtx L) (fun j ↦ exAL_cell L (z j).1 13) y

end Ising3D
