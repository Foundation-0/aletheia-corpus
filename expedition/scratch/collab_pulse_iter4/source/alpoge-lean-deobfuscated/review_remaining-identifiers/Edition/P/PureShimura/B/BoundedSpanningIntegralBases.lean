/- Reading edition
Derives bounded spanning sets from integral matrices satisfying orthogonality conditions,
and extracts linearly independent bounded integral spanning vectors carrying
specialisation data with polynomial bounds.
-/

import P.PureShimura.B.BasisSelectionForReductionBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix MvPolynomial PureShimura2.L PureShimura2.LinearGroup
variable {D : Datum2} {V : RationalSubspace D.n} {y : Vec2 D.n ℝ}

theorem rowSpans_of_integral (o : D.TorsionMatrixCompatibility V y) {N B : ℕ} (hPos13 : 0 < N) {v : SquareMatrix D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, matrixCentralizer (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • matrixCentralizer a - matrixCentralizer (v *ᵥ a)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) : SpannedByBounded V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • matrixCentralizer (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [cast_single_eq_single, smul_comm])
  have z := PrimeFiltrationFamily.trace_form_nondegenerate o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 hPos13.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem exists_basis_certificates (uniform_point_stabilizer_bound : uniformPointStabilizerBound) : ∃ c₁ c₂ : ℕ, ∀ (V : RationalSubspace D.n) y (B : ℕ), D.TorsionMatrixCompatibility V y → SpannedByBounded V B → ∃ (m : ℕ) (a : Fin m → Vec2 D.n ℤ), m ≤ D.n ∧
    (∀ l, matrixCentralizer (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, PolynomialCertificate D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => matrixCentralizer (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => matrixCentralizer (a l)) := by
  obtain ⟨c₁, h1⟩ := main3 D
  obtain ⟨c₂, h2⟩ := uniform_point_stabilizer_bound D
  refine ⟨c₁, c₂, fun V y B o sp => right_independent_of_basis_change (fun t => matrixCentralizer t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, PolynomialCertificate D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (hSegment (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [eval_affineSubst, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, hPSpec, hTSpec⟩ := h1 V y B 1 _ o sp ((totalDegree_affineSubst_le _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (hTSpec i).trans_eq (by push_cast; ring)
  exact hPSpec ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (ad_mulVec_self _))).1 s⟩, rfl⟩))))

end PureShimura2.GeometricPointStabilizers.bigN
