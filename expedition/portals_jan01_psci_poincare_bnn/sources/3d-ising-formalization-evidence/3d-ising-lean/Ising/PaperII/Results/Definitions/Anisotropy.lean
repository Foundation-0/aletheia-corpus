import Ising.PaperII.Results.Definitions.Model

/-!
# Challenge, Part I, section 23: anisotropic couplings

A verbatim copy of section 23 of Part I of `IsingGaloisPressure/Challenge.lean` (checked by
`IsingGaloisPressure/compare.py`), used by C98.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## 23. Anisotropic couplings (revision 7431775a; C98)

The torus `(ℤ/Lℤ)^d` with a coupling `K_i` in each direction, its pressure and the coefficients
of the series in `η = 1/(4 cosh² h)` (appendix E). -/

/-- The torus `(ℤ/Lℤ)^d`. -/
abbrev TorusD (d L : ℕ) : Type := Fin d → ZMod L

/-- The nearest-neighbour bonds of `(ℤ/Lℤ)^d` in direction `i`. -/
def dirGraph (d L : ℕ) (i : Fin d) : SimpleGraph (TorusD d L) :=
  SimpleGraph.fromRel fun x y ↦ (∀ j, j ≠ i → x j = y j) ∧ y i = x i + 1

instance (d L : ℕ) (i : Fin d) : DecidableRel (dirGraph d L i).Adj := fun x y ↦ by
  dsimp [dirGraph, SimpleGraph.fromRel]
  infer_instance

/-- `Z_V(𝐊, h)` on `(ℤ/Lℤ)^d` with coupling `K_i` on the bonds in direction `i`. -/
def anisoPartitionFn (d L : ℕ) [NeZero L] (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  ∑ σ : TorusD d L → ℤˣ, Real.exp (∑ i, K i * ∑ e ∈ (dirGraph d L i).edgeFinset,
      Sym2.lift ⟨fun a b ↦ ((σ a : ℤ) : ℝ) * ((σ b : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e +
    h * ∑ a, ((σ a : ℤ) : ℝ))

/-- The anisotropic pressure `ψ_{dD}(𝐊, h) = lim_{L → ∞} L^{-d} log Z_V(𝐊, h)`. -/
def anisoPressure (d : ℕ) (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  limUnder atTop fun L : ℕ ↦ Real.log (anisoPartitionFn d (L + 1) K h) / ((L + 1 : ℕ) : ℝ) ^ d

/-- `Q_V^{(d)}(t, 𝐲) = Σ_S t^{|S|} ∏_i y_i^{|S| - e_i(S)}` (`|S| - e_i(S)` is half the number of
bonds in direction `i` leaving `S`). -/
def anisoQ (d L : ℕ) [NeZero L] : (MvPolynomial (Fin d) ℤ)[X] :=
  ∑ S : Finset (TorusD d L),
    C (∏ i, MvPolynomial.X i ^ (S.card - edgesIn (dirGraph d L i) S)) * X ^ S.card

/-- `G_m^{(d)} = -L^{-d} H_m[Q_V^{(d)}]` on the torus of side `2m + 1`. -/
def anisoG (d m : ℕ) : MvPolynomial (Fin d) ℚ :=
  -((((2 * m + 1 : ℕ) : ℚ) ^ d)⁻¹ •
    MvPolynomial.map (Int.castRingHom ℚ) (logDerivCoeff (anisoQ d (2 * m + 1)) m))

/-- `C_n^{(d)} = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) G_m^{(d)}`, the coefficient of `η^n/n`,
`η = 1/(4 cosh² h)`, in `log(2 cosh h) + Σ K_i - ψ_{dD}`; for `d = 3` and equal couplings it is
`(1 - y)^n B_n(y)`. -/
def anisoC (d n : ℕ) : MvPolynomial (Fin d) ℚ :=
  MvPolynomial.C ((Nat.choose (2 * n) n : ℚ) / 2) +
    ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : ℚ) • anisoG d m

end IsingGalois
