/- Reading edition
Writes Taylor coefficients as binomial sums, relates binomial times connection matrices to
tangent coordinates, and identifies the pullback of the jet space with a comap along the
connection matrix.
-/

module

public import P.Zeta.C.ConnectionMatrixDefinitions
public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Zeta.B.BinomialShiftJetFiltration
public import P.PrimeCoordinates.I.IntegerStepMomentSummations

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic ZetaTheory.Probabilistic.NodeDegreeBounds

variable {A : ArithmeticModel} {k : ℕ}

private theorem taylor_coeff_eq_binomial_sum (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem natDegree_nodePoly_le (node : Fin k → ℤ) : (nodePoly2 node).natDegree ≤ k := by
  unfold nodePoly2
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem natDegree_basis_lt (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * nodePoly2 node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := nodePoly2 node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (nodePoly2 node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_nodePoly_le node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem binomial_mul_connection_eq (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, taylorMatrix (node v) (2 * R * k) m n * nodePowerBasisMatrix node R n p = nodeJetMatrix node R (m', v) p := by
  simp only [taylorMatrix, nodePowerBasisMatrix, nodeJetMatrix, Matrix.of_apply]
  rw [taylor_coeff_eq_binomial_sum (node v) _ (natDegree_basis_lt node p), hm]

private theorem cast_mul_apply_eq_cast_sum {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (intMatrixCast ℚ s * intMatrixCast ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [intMatrixCast, Matrix.mul_apply]

theorem pull_jetSpace_eq_comap (E : IntegralSupportData A k) (node : Fin k → ℤ) (hg : ∀ v, E.mappedLift v = shear6 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (stackedShiftedSteps E.z R) = (E.sectionSubmodule (2 * R * k)).comap2 (intMatrixCast ℚ (nodePowerBasisMatrix node R)) := by
  ext x
  rw [pull, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_comap2, mem_sections_iff_forall E node hg hR]
  simp only [stackedShiftedSteps, SubmoduleModel.Sub.mem_pi2, LocalModels.mem_sigmaTensor_iff, arithmeticAction_comp_apply]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      act2 A.M.W (intMatrixCast ℚ (taylorMatrix (node v) (2 * R * k)) * intMatrixCast ℚ (nodePowerBasisMatrix node R)) x m =
        act2 A.M.W (intMatrixCast ℚ (nodeJetMatrix node R)) x (m', v) := by
    intro v m m' hm
    rw [arithmeticAction_apply, arithmeticAction_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cast_mul_apply_eq_cast_sum, binomial_mul_connection_eq node v m m' hm p]
    simp [intMatrixCast]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [PrimeCoordinates.ConePoints.step_eq_top_of_le_neg_radius (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis
