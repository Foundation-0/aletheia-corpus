/- Reading edition
Constructs a complex matrix projecting onto the common kernel of the adjoint operators at
all points and commuting with the adjoint action, then uses it to obtain the renaming
transfer statement.
-/

import P.PureShimura.I.IntegerMatrixReductionsModN
import P.PureShimura.P.PAdicLimitsAndRationalProjections
import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix PureShimura2.normProduct Complex
open L (ad_mul_vec_antisymm ad_bracket_eq_commutator ad_zero ad_smul ad_complexify complexify_mulVec2 killing_complexify killing_symm killing_ad_mulVec_left pos_coeff exp_ad_mem_hermitianDomain)
namespace boundConstant
open scoped ComplexOrder in
theorem exists_projector_commuting (D : Datum2) : ∃ ε : SquareMatrix D.n ℂ, (∀ x, (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.complexAdjoint y).mulVecLin ↔ ∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, hEpsSpec⟩ := consequence_of_common_and_shared (killing_symm (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.complexAdjoint y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((pos_coeff D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : SquareMatrix D.n ℝ) ofReal = -(killingMatrix2 D.L ℂ * (1 + (2 : ℂ) • D.complexAdjoint D.y₀ ^ 2)) by
      rw [Datum2.complexAdjoint, ad_complexify, killing_complexify]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [Datum2.complexAdjoint, ad_complexify, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => hEpsSpec _ (fun x h => (m _).2 fun y t => ?_)
    (killing_ad_mulVec_left a)⟩
  have k := ad_bracket_eq_commutator (L := D.L) (permutationTags y) x
  rw [show ad D.L ℂ (permutationTags y) *ᵥ x = 0 from (m x).1 h y t, ad_zero, eq_comm, sub_eq_zero] at k
  rw [ad_mul_vec_antisymm a, mulVec_neg, mulVec_mulVec, Datum2.complexAdjoint, k, show ad D.L ℂ x * ad D.L ℂ (permutationTags y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm (permutationTags y), show (Pi.single i 1 : Vec2 D.n ℂ) = permutationTags (Pi.single i 1) from funext fun j => by
    simp [permutationTags, Pi.single_apply, apply_ite ofReal], ad_complexify, ← complexify_mulVec2, mulVec_neg, neg_eq_zero]
  exact mulVec_vanish_of_exp_flow _ _ y fun s => by
    rw [← ad_smul, ad_mul_vec_antisymm, neg_eq_zero]
    exact (m x).1 h _ (exp_ad_mem_hermitianDomain _ t)
end boundConstant
open boundConstant
theorem agreeOff (holds_of_chartData : LinearGroup.CorrespondenceCommutesWithCentralizer) : renamingAwayTransfer := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : SquareMatrix D.n v.V →+* SquareMatrix D.n ℂ := v.V.subtype.mapMatrix
  have hFIntMatrix : ∀ A : SquareMatrix D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = ratMatrixToComplex (queryKey A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : SquareMatrix D.n ℚ), ratMatrixToComplex ((e : ℚ) • A) = (e : ℂ) • ratMatrixToComplex A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have hMulVecMem : ∀ (g : SquareMatrix D.n v.V) (z : Vec2 D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.GaloisCompatibleData σ y y' u → ∃ g g' : SquareMatrix D.n v.V, matchesActivity p g u ∧ f g * f g' = 1 ∧
      ∀ z : Vec2 D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, hwSpec, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := exists_limit_of_compatible c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := exists_limit_of_compatible c q (C.wf _ _ _ _ hwSpec).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (integer_matrix_matches_const 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, hMulVecMem g z⟩⟩
    have := hMulVecMem g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * ratMatrixToComplex α = ratMatrixToComplex β * f g := smul_cancel_natCast (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← hFIntMatrix, ← hFIntMatrix, ← map_mul, ← map_mul,
      (a₁.mul (integer_matrix_matches_const A)).eq c q ((integer_matrix_matches_const B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := exists_projector_commuting D
  have cm : f g * ε = ε * f g := mem_of_rational_projections_mem2 ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, hDataZ⟩ := den (ε.map φ)
    have hDataZ : queryKey Z = (t : ℚ) • ε.map φ := Matrix.ext hDataZ
    refine smul_cancel_natCast (K := ℂ) t0 (show (t : ℂ) • (f g * ratMatrixToComplex (ε.map φ)) = (t : ℂ) • (ratMatrixToComplex (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← hDataZ, ← hFIntMatrix, ← map_mul, ← map_mul, (a.mul (integer_matrix_matches_const Z)).eq c q ((integer_matrix_matches_const Z).mul a)
      (holds_of_chartData D C σ y y' u m Z fun s => cast_injective2 ?_)]
    rw [cast_mul3, cast_mul3, hDataZ, smul_mul_assoc, mul_smul_comm, commute_rational_projection φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end PureShimura2.extendLie
