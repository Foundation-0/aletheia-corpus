import Ising.PaperII.Arithmetic.SpinReversal.Definitions
import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclo
import Ising.PaperII.Arithmetic.Supports.Shell
import Ising.PaperII.Pressure.TreeExpansion.Edge
import Ising.PaperII.Pressure.TreeExpansion.Tree
import Ising.PaperII.Arithmetic.Reconstruction.Pack

set_option autoImplicit false

/-!
# Paper II, stage P2O: the four-dimensional model (definitions)

Source: `appendices/H-four-dimensional-model.tex` of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/` (Appendix H, "Extension to the
four-dimensional Ising model").

The model itself is the one of `P2NDefs.lean` with `d = 4`: `Q_G^{(4)}` is `p2N_QT`, `p2N_QB`,
`G_m^{(4)} = p2N_G 4 m`, `C_n^{(4)} = p2N_C 4 n ∈ ℤ[y_1, …, y_4]`, the pressure is
`ψ_{4D}(𝐊, h) = p2N_psi K h` with `K : Fin 4 → ℝ`. This file adds

* the Mayer function `f` of the lattice-gas representation, for one weight per axis
  (`p2O_mayer`);
* the coefficient arrays `a^{A,d}_{n,𝐤}` (`p2O_arr d n k`, the paper's `a^A_{n,𝐤}` for `d = 4`);
* the packing of the anisotropic array: the index `j(𝐤) = Σ_i b^{i-1} k_i` (`p2O_idx`), the
  Kronecker substitution `y_i ↦ X^{b^{i-1}}` (`p2O_kron`), the integer `W_n^A` at `M = 2^{9N}`
  (`p2O_WA`) and the residues `b^A_{n,𝐤}` given by the displayed formula (`p2O_bA`);
* the isotropic polynomial `B_n^{(4)}` (`p2O_B`), its coefficients `a^{(4)}_{n,k}` (`p2O_a`), the
  integer `W_n^iso` (`p2O_Wiso`) and the formal series `𝓕_4^iso` (`p2O_Fiso`);
* the isotropic torus polynomial with vertex fugacities and the operator
  `d Σ θ_i - Σ_{{i,j}} θ_i θ_j` in the encoding of stage P2C (`p2O_Qmv`, `p2O_opA`).
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

variable {d : ℕ}

/-! ### The Mayer function -/

/-- The Mayer function of the lattice gas on the torus with side lengths `N_i` (Appendix H
l.119-122), "equal to the pair Boltzmann factor minus one": `-1` when the two particles occupy the
same vertex, `y_i⁻¹ - 1` for nearest neighbours in direction `i`, and zero otherwise
(`p2O_mayer_spec`). -/
def p2O_mayer (N : Fin d → ℕ) {F : Type*} [Field F] (y : Fin d → F)
    (e : Sym2 (p2A_TorusSite N)) : F :=
  open Classical in
  if e.IsDiag then -1
  else if e ∈ (p2G_stepGraph (p2N_tu N)).edgeSet then
    p2G_stepW (p2N_tu N) (fun i ↦ (y i)⁻¹) e - 1
  else 0

/-! ### Coefficient arrays and packing -/

/-- `a^{A,d}_{n,𝐤} = [𝐲^𝐤] C_n^{(d)}(𝐲)`: the anisotropic array (Appendix H l.110-117, l.298-304;
the paper's `a^A_{n,𝐤}` is the case `d = 4`). -/
def p2O_arr (d n : ℕ) (k : Fin d → ℕ) : ℤ :=
  (p2N_C d n).coeff (Finsupp.equivFunOnFinite.symm k)

/-- The index `j(𝐤) = k_1 + b k_2 + b² k_3 + b³ k_4` (Appendix H l.150). -/
def p2O_idx (b : ℕ) (k : Fin d → ℕ) : ℕ := ∑ i : Fin d, b ^ (i : ℕ) * k i

/-- The Kronecker substitution `P(X, X^b, X^{b²}, …) ∈ ℤ[X]`. -/
def p2O_kron (b : ℕ) (P : MvPolynomial (Fin d) ℤ) : ℤ[X] :=
  MvPolynomial.aeval (fun i : Fin d ↦ (X : ℤ[X]) ^ b ^ (i : ℕ)) P

/-- `W_n^A = C_n^{(4)}(M, M^b, M^{b²}, M^{b³})` with `M = 2^{9N}` and `b = N + 1` (Appendix H
l.147-158). -/
def p2O_WA (n N : ℕ) : ℤ :=
  p2N_ev (fun i : Fin 4 ↦ ((2 : ℤ) ^ (9 * N)) ^ (N + 1) ^ (i : ℕ)) (p2N_C 4 n)

/-- `b^A_{n,𝐤} = rem_{R_n} ⌊(2 W_n^A + M^{j(𝐤)})/(2 M^{j(𝐤)})⌋`, `R_n = 2^{9n}`, `M = 2^{9N}`
(Appendix H l.163-168). That it does not depend on `N ≥ n` is `p2O_pack_aniso`. -/
def p2O_bA (n N : ℕ) (k : Fin 4 → ℕ) : ℤ :=
  p2L_rem (2 ^ (9 * n)) (p2L_round (p2O_WA n N) (2 ^ (9 * N)) (p2O_idx (N + 1) k))

/-! ### The isotropic polynomials -/

/-- The specialization `y_1 = ⋯ = y_d = y` of `ℤ[y_1, …, y_d]`. -/
def p2O_diag (d : ℕ) : MvPolynomial (Fin d) ℤ →+* ℤ[X] :=
  (MvPolynomial.aeval fun _ : Fin d ↦ (X : ℤ[X])).toRingHom

/-- `B_n^{(4)}(y) = C_n^{(4)}(y, y, y, y)/(1 - y)^n ∈ ℤ[y]` (Appendix H l.209-213), the quotient by
the monic polynomial `(y - 1)^n` times the sign `(-1)^n`. The division is exact: `p2O_B_spec`. -/
def p2O_B (n : ℕ) : ℤ[X] :=
  (-1) ^ n * (p2N_ev (fun _ : Fin 4 ↦ (X : ℤ[X])) (p2N_C 4 n) /ₘ (X - 1) ^ n)

/-- `a^{(4)}_{n,k} = [y^k] B_n^{(4)}(y)` (Appendix H l.212). -/
def p2O_a (n k : ℕ) : ℤ := (p2O_B n).coeff k

/-- `W_n^iso = B_n^{(4)}(M)`, `M = 2^{9N}` (Appendix H l.247). -/
def p2O_Wiso (n N : ℕ) : ℤ := (p2O_B n).eval (2 ^ (9 * N))

/-- `𝓕_4^iso(ξ, y) = Σ_{n ≥ 1} B_n^{(4)}(y) ξ^n/n` (Appendix H l.253-254), a formal series in `ξ`
over `ℚ[y]`. -/
def p2O_Fiso : ℚ[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ((n : ℚ)⁻¹) • (p2O_B n).map (Int.castRingHom ℚ)

/-! ### The isotropic torus with vertex fugacities -/

/-- `Σ_i p_i(S) = d|S| - e_G(S)`, the exponent of `y` in the isotropic torus polynomial. -/
def p2O_ptot (N : Fin d → ℕ) [∀ i, NeZero (N i)] (S : Finset (p2A_TorusSite N)) : ℕ :=
  ∑ i, p2N_pi (p2N_tu N) S i

/-- `Q_V^{(d)}(𝐭, y, …, y) = Σ_S y^{d|S| - e_G(S)} ∏_{i ∈ S} t_i` (Appendix H l.189-191), an integer
polynomial in `y` (the variable `none`) and the vertex fugacities `t_i` (the variables `some i`):
the encoding of `p2C_Qmv`. -/
def p2O_Qmv (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    MvPolynomial (Option (p2A_TorusSite N)) ℤ :=
  ∑ S : Finset (p2A_TorusSite N),
    MvPolynomial.X none ^ p2O_ptot N S * ∏ i ∈ S, MvPolynomial.X (some i)

/-- The operator `d Σ_i θ_i - Σ_{{i,j} ∈ E_G} θ_i θ_j` of Appendix H l.196 (there `d = 4`); the
edges are the bonds `(x, i) = {x, x + e_i}` of the torus. -/
def p2O_opA (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    Module.End ℤ (MvPolynomial (Option (p2A_TorusSite N)) ℤ) :=
  d • ∑ x : p2A_TorusSite N, p2C_theta (some x) -
    ∑ b : p2A_TorusSite N × Fin d, p2C_theta (some b.1) * p2C_theta (some (b.1 + p2N_tu N b.2))

/-- The isotropic torus polynomial `Q_V^{(d)}(t, y, …, y) ∈ ℤ[y][t]`. -/
def p2O_Qiso (N : Fin d → ℕ) [∀ i, NeZero (N i)] : (ℤ[X])[X] := p2N_QT N X fun _ ↦ C X

end

end Ising3D
