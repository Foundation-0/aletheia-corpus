import Ising.PaperII.Arithmetic.IsotropicCoefficients.Definitions
import Ising.PaperII.Arithmetic.SpinReversal.Reduce

set_option autoImplicit false

/-!
# Paper II, stage P2O: the facts of stage P2N used for Appendix H

Appendix H of the paper uses (eq:directional-C) and the degree bounds of Appendix G "in four
dimensions". Stage P2N states them for every dimension `d`. The statements used by the files of
stage P2O are collected here; each one is a clause of the theorem of stage P2N named in its
docstring.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

variable {d : ℕ}

/-- Last clause of `p2N_G_spec`: `H_m[Q_V] = -V G_m^{(d)}` on every torus with sides at least `2m`.
-/
theorem p2O_glue_G (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, 2 * m ≤ N i) :
    p2B_H (p2N_QTX N) m = -(((∏ i, N i : ℕ) : MvPolynomial (Fin d) ℤ) * p2N_G d m) :=
  (p2N_G_spec N m hm hN fun _ ↦ 0).2.2.2

/-- `p2N_boundary_torus`: the number of bonds in direction `i` with exactly one end in `S` is
`2 p_i(S)`. -/
theorem p2O_glue_boundary (N : Fin d → ℕ) [∀ i, NeZero (N i)] (S : Finset (p2A_TorusSite N))
    (i : Fin d) :
    (Finset.univ.filter fun x : p2A_TorusSite N ↦ ¬(x ∈ S ↔ x + p2N_tu N i ∈ S)).card =
      2 * p2N_pi (p2N_tu N) S i :=
  p2N_boundary_torus N S i

/-- `p2N_QT_eq_QDir`: the directional polynomial of the torus is the polynomial `p2A_QDir` of stage
P2A. -/
theorem p2O_glue_QT (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (t : R) (y : Fin d → R) :
    p2N_QT N t y = p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) t y :=
  p2N_QT_eq_QDir N t y

/-- `p2N_QB_eq_QDir`: the directional polynomial of a finite `V ⊆ ℤ^d` is the polynomial `p2A_QDir`
of stage P2A. -/
theorem p2O_glue_QB (V : Finset (Fin d → ℤ)) {R : Type*} [CommRing R] (t : R) (y : Fin d → R) :
    p2N_QB V t y = p2A_QDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t y :=
  p2N_QB_eq_QDir V t y

/-- `p2N_degree_C`: `deg_{y_i} C_n^{(d)} ≤ n`. -/
theorem p2O_glue_degree (i : Fin d) (n : ℕ) : (p2N_C d n).degreeOf i ≤ n :=
  p2N_degree_C i n

/-- The reciprocity of the torus polynomial (`p2N_QT_reciprocal`), in the form used here. -/
theorem p2O_glue_reciprocal (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    [Nontrivial R] (y : Fin d → R) :
    (p2N_QT N (X : R[X]) fun i ↦ C (y i)).natDegree = ∏ i, N i ∧
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).coeff 0 = 1 ∧
      (p2N_QT N (X : R[X]) fun i ↦ C (y i)).reflect (∏ i, N i) =
        p2N_QT N (X : R[X]) fun i ↦ C (y i) :=
  (p2N_QT_reciprocal N y).2

/-- First clause of `p2N_directional_C`, (eq:directional-C): `C_n^{(d)} = -(n/V) [η^n] log W_V`, for
every torus with sides at least `2n`. -/
theorem p2O_glue_C (N : Fin d → ℕ) [∀ i, NeZero (N i)] (n : ℕ) (hn : 1 ≤ n)
    (hN : ∀ i, 2 * n ≤ N i) :
    p2N_toQ d (p2N_C d n) = -(((n : ℚ) / ((∏ i, N i : ℕ) : ℚ)) • PowerSeries.coeff n
        (PowerSeries.logOf (((p2N_W N).map (p2N_toQ d) : (MvPolynomial (Fin d) ℚ)[X]) :
          (MvPolynomial (Fin d) ℚ)⟦X⟧))) :=
  (p2N_directional_C N n hn hN).1

end Ising3D
