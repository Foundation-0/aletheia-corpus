/- Reading edition
Derives the norm bound reduction implication from projective theta image invariance and
special linear hypotheses, taking a unit constant and working with a fixed valuation for
each large prime.
-/

import P.PureShimura.T.ThetaInvarianceEstimates
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.P.PadicExpansionStatementInterfaces
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix hiding inv_zpow
open PureShimura2.LatticeModel PureShimura2.LatticeModel.K Filter
open MvPolynomial hiding funext
open Transfer4 (RulePiece Eqv queryKey CoordDual digitIndex IsAdaptedPoint)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open EntrywiseAnalyticAt.P (relMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d M k κ j : ℕ} {α β : SquareMatrix D.n ℚ} {f : Vec2 D.n ℝ → ℂ} {x : Vec2 D.n ℝ}
theorem normBoundReduction_of_theta_invariance (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) : normBoundReductionStmt := fun parameters cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := IsBoundedIsogeny D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (exists_lattice_matrix_factorization k β (C.θ 3 · i) y) ≤ p ^ a * digitIndex C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (hom_of_projective_height b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((parameters D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (exists_lattice_matrix_factorization k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact homogeneous_of_dvd_level (s k _ (homogeneousCoefficients_component w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (pos_valuation v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (digitIndex C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, IsBoundedIsogeny D D (p ^ j) α → ∀ y ∈ D.X, digitIndex C v (translateWitt α y) ≤ p ^ a * digitIndex C v y * v.ν (D.idx5 (ratMatrixToComplex α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : IsBoundedIsogeny D D (p ^ j) β := by
      have := isogeny_trans (height_of_mem_congruence (inv_mem g)) b
      rwa [e, ← mul_assoc, show castMap2 γ⁻¹ * castMap2 γ = 1 from (L.cast_integral_matrix_inv_products γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := pos_valuation (C := C) v (x := translateWitt α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← slash_invariant_congruence cn (homogeneousCoefficients_component w i) g b' z, ← e, exists_lattice_matrix_factorization, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (factor_ne_zero_and_cocycle cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, homogeneousCoefficients_component w, fun α b y z y' z' => ?_⟩
  have hPointBound := u _ (admissible_inv b) (translateWitt α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((factor_ne_zero_and_cocycle cn b z').2 α⁻¹)
  simp only [admissible_inv_mul b, rat_cast_single_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← rational_action_mul, admissible_inv_mul b, rational_action_one] at hPointBound
  have n1 := (pos_valuation (C := C) v z).1
  have hZPrimeBound := (pos_valuation (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left hPointBound (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (digitIndex C v (translateWitt α y') * (v.ν (D.idx5 (ratMatrixToComplex α) y) ^ k * digitIndex C v y))) * c⟩
end PureShimura2.TangentSymplecticCorrespondence.Q
