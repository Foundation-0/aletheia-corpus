/- Reading edition
Shows endomorphisms commute with the Hodge metric, have real eigenvalues by positive
definiteness, and that the commutant algebra is a totally real number field of degree
greater than one.
-/

import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements
import P.PureShimura.A.AdjointCentralizerAlgebraFacts
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Matrix Complex NumberField Module Polynomial PureShimura2.L PureShimura2.E.Estimates31 PureShimura2.Z.Lattice5
open W (isIrreducibleDatum boundedIntegralGeneratorData)
variable {D : Datum2}

theorem transpose_mul_hodgeMetric_comm {X : SquareMatrix D.n ℝ} (h : X ∈ adCentralizer D.L ℝ) : Xᵀ * extendModuli D.L D.y₀ = extendModuli D.L D.y₀ * X := by
  have k : Xᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * X := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killingForm_centralizer_symm h]
  have c : Commute X (ad D.L ℝ D.y₀) := mem_centralizer_iff3.1 h _
  have c' : X * twistMatrix D.L D.y₀ = twistMatrix D.L D.y₀ * X := (Commute.one_right X).add_right ((c.pow_right 2).smul_right (2 : ℝ))
  rw [extendModuli, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c']
theorem eigenvalue_real_of_self_adjoint_posDef {Q T : SquareMatrix D.n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) {μ : ℂ} (z : (scalar _ μ - T.map ofReal).det = 0) :
    ∃ r : ℝ, μ = r := by
  obtain ⟨P, P', d, e, -, rfl⟩ := exists_simultaneous_diagonalization4 h s
  have e1 : scalar _ μ = P.map ofReal * (diagonal fun _ => μ) * P'.map ofReal := by
    rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, map_ofReal_mul_eq_one2 e]
  rw [e1, map_ofReal_mul8, map_ofReal_mul8, diagonal_map ofReal_zero, ← sub_mul, ← mul_sub, diagonal_sub, det_mul, det_mul, mul_right_comm, ← det_mul, map_ofReal_mul_eq_one2 e,
    det_one, one_mul, det_diagonal, Finset.prod_eq_zero_iff] at z
  obtain ⟨i, -, a⟩ := z
  exact ⟨_, sub_eq_zero.1 a⟩
theorem exists_totally_real_commutant_field (s : isIrreducibleDatum D) (b : HasNonscalarAdjointCommutant D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* SquareMatrix D.n ℚ),
    1 < finrank ℚ K ∧ ∀ ω, ω ∈ boundedIntegralGeneratorData D ↔ ∃ x, ρ x = ω := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (adCentralizer D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (adCentralizer_mul_comm D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := exists_scalar_mul s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* SquareMatrix D.n ℚ), ∀ ω, ω ∈ boundedIntegralGeneratorData D ↔ ∃ x, ρ x = ω :=
    ⟨adCentralizer D.L ℚ, f.toField, (adCentralizer D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, mem_centralizer_iff3.2 h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact mem_centralizer_iff3.1 x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  refine ⟨K, inferInstance, {}, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩, ρ,
    by_contra fun l => ?_, h⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (realMatrix (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := eigenvalue_real_of_self_adjoint_posDef (hodgeMetric_posDef2 D.mem) (transpose_mul_hodgeMetric_comm (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 ((h _).2 ⟨x, rfl⟩)))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · obtain ⟨ω, m, n⟩ := b
    obtain ⟨x, rfl⟩ := (h ω).1 m
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 (le_antisymm (not_lt.1 l) finrank_pos) x
    exact n c (by rw [map_rat_smul, map_one])

theorem exists_mem_congruenceSubgroup_of_inverse {B A' : SquareMatrix D.n ℤ} (e : (1 + (3 : ℤ) • B) * A' = 1) (r : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D ((1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ))) :
    ∃ γ ∈ D.level2 3, γ.1 = 1 + (3 : ℤ) • B := by
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨_, A', e, mul_eq_one_comm.1 e⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm (Set.image_subset_iff.2 r.2)
    fun x hx => ⟨_, (EntrywiseAnalyticAt.P.inv_of_admissible r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (mul_nonsing_inv _ r.1.1)).trans
      (one_mulVec x))⟩⟩, fun i j => ?_⟩, rfl⟩
  · rw [map_mul, map_mul, ← EntrywiseAnalyticAt.Y.ad_intCast3, ← EntrywiseAnalyticAt.Y.ad_intCast3]
    exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))
  · simp only [add_sub_cancel_left]
    exact Dvd.intro _ rfl

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
