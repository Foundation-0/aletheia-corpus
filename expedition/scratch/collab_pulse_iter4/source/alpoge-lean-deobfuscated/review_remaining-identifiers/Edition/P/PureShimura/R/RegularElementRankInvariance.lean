/- Reading edition
Relates kernel dimension of a semisimple-at-zero matrix to the trailing degree of its
characteristic polynomial and uses 2-adic openness arguments to show any two tangent data
share the same rank.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.P.PadicExponentialNearIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix Polynomial Filter Topology PureShimura2.L Module
open scoped PureShimura2.E.TorsionApproximation

section
variable {n : ℕ}

theorem finrank_ker_le_trailing_degree {K : Type} [Field K] (B : SquareMatrix n K) :
    finrank K (LinearMap.ker (Matrix.toLin' B)) ≤ B.charpoly.natTrailingDegree := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  apply Submodule.finrank_mono
  intro x hx
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simpa using hx⟩

theorem ker_pow_eq_ker_of_semisimple_zero {K : Type} [Field K] (B : SquareMatrix n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    ∀ (k : ℕ) (x : Vec2 n K), (Matrix.toLin' B ^ k) x = 0 → B *ᵥ x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ k ih =>
    intro x hx
    rw [pow_succ, Module.End.mul_apply] at hx
    exact h x (by have := ih _ hx; simpa using this)

theorem trailing_degree_eq_finrank_ker {K : Type} [Field K] (B : SquareMatrix n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    B.charpoly.natTrailingDegree = finrank K (LinearMap.ker (Matrix.toLin' B)) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have e : Module.End.maxGenEigenspace (Matrix.toLin' B) 0 = LinearMap.ker (Matrix.toLin' B) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [zero_smul, sub_zero] at hk
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      exact ker_pow_eq_ker_of_semisimple_zero B h k x hk
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simpa using hx⟩
  rw [e]

theorem eq_X_mul_of_separable_root_zero (f : ℤ[X]) (d : ℕ) (h0 : f.eval 0 = 0) (hd : 0 < d)
    (hs : (d : ℤ[X]) ∈ Ideal.span {f, derivative f}) :
    ∃ g : ℤ[X], f = X * g ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := (Polynomial.X_dvd_iff (f := f)).2 (by rwa [coeff_zero_eq_eval_zero])
  refine ⟨g, hg, fun hSupport34 => ?_⟩
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
  have e := congrArg (eval 0) huv
  rw [hg] at e
  simp [derivative_mul, ← coeff_zero_eq_eval_zero, hSupport34] at e
  omega

theorem semisimple_zero_and_projection {K : Type} [Field K] [CharZero K] (A : SquareMatrix n K) (f g : ℤ[X]) (hfg : f = X * g)
    (hSupport34 : g.coeff 0 ≠ 0) (hA : aeval A f = 0) :
    (∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) ∧ (∀ z, A *ᵥ (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = 0) ∧
      (∀ z, A *ᵥ z = 0 → (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = z) := by
  have e1 : A * aeval A g = 0 := by
    have := congrArg (aeval A) hfg
    simpa [hA] using this.symm
  have e2 : aeval A g * A = 0 := by
    have := congrArg (aeval A) (hfg.trans (mul_comm _ _))
    simpa [hA] using this.symm
  have c0 : ((g.coeff 0 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 hSupport34
  have e3 : ∀ z, A *ᵥ z = 0 → aeval A g *ᵥ z = ((g.coeff 0 : ℤ) : K) • z := by
    intro z hz
    have key : aeval A g = aeval A g.divX * A + algebraMap ℤ (SquareMatrix n K) (g.coeff 0) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add g]
      simp
    rw [key]
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add]
    rw [Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul K, Matrix.smul_mulVec, one_mulVec]
  refine ⟨fun x hx => ?_, fun z => ?_, fun z hz => ?_⟩
  · have k := congrArg (· *ᵥ x) e2
    simp only [← mulVec_mulVec, zero_mulVec] at k
    rw [e3 _ hx] at k
    exact (smul_eq_zero.1 k).resolve_left c0
  · rw [mulVec_mulVec, Matrix.mul_smul, e1, smul_zero, zero_mulVec]
  · rw [Matrix.smul_mulVec, e3 z hz, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem aeval_mulVec_of_ker {K : Type} [Field K] (A : SquareMatrix n K) (p : K[X]) (b : Vec2 n K) (hb : A *ᵥ b = 0) :
    aeval A p *ᵥ b = p.eval 0 • b := by
  have key : aeval A p = aeval A p.divX * A + algebraMap K (SquareMatrix n K) (p.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  rw [key, coeff_zero_eq_eval_zero]
  simp only [add_mulVec, ← mulVec_mulVec, hb, mulVec_zero, zero_add]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]

theorem ad_map_eq {L : LieLattice2 n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec2 n R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem aeval_map_algebra_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (B : SquareMatrix n R) (p : R[X]) :
    aeval (B.map (algebraMap R S)) p = (aeval B p).map (algebraMap R S) := by
  have := Polynomial.aeval_algHom_apply ((Algebra.ofId R S).mapMatrix (m := Fin n)) B p
  exact this

open PureShimura2.E.TorsionApproximation NormedSpace in
theorem eventually_conj_of_kernel_projection {l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {a : Vec2 n ℚ_[l]} (P : SquareMatrix n ℚ_[l])
    (h : ∀ x, ad L ℚ_[l] a *ᵥ ad L ℚ_[l] a *ᵥ x = 0 → ad L ℚ_[l] a *ᵥ x = 0)
    (hMulBound6 : ∀ z, ad L ℚ_[l] a *ᵥ P *ᵥ z = 0) (BinaryPolynomial2 : ∀ z, ad L ℚ_[l] a *ᵥ z = 0 → P *ᵥ z = z) :
    ∀ᶠ t in 𝓝 a, ∃ (v v' : SquareMatrix n ℚ_[l]) (w : Vec2 n ℚ_[l]), harm L v ∧ v * v' = 1 ∧ t = v *ᵥ (a + P *ᵥ w) := by
  have inj : ∀ z, (P - ad L ℚ_[l] a) *ᵥ z = 0 → z = 0 := fun z hz => by
    rw [sub_mulVec, sub_eq_zero] at hz
    have k := h z (hz ▸ hMulBound6 z)
    rw [← BinaryPolynomial2 z k, hz, k]
  obtain ⟨c1, f, f1, f2⟩ := hasStrictFDerivAt_exp_mulVec (adLinear L ℚ_[l]) P a
  have sj : f.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun z hz => inj z (by
      rw [sub_mulVec, sub_eq_add_neg, ← ad_mul_vec_antisymm]; exact (f1 z).symm.trans hz)))
  have m := f2.map_nhds_eq_of_surj sj
  simp only [map_zero, exp_zero, mulVec_zero, add_zero, one_mulVec] at m
  rw [← m, eventually_map]
  have hEventuallyDistLtOne := Metric.tendsto_nhds.1 c1 1 one_pos
  have hEventuallyMapDistLtPow := Metric.tendsto_nhds.1 ((adLinear L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (hrZeroCond (l := l)) 2)
  filter_upwards [hEventuallyDistLtOne, hEventuallyMapDistLtPow] with v d1 d2
  simp only [map_zero, exp_zero, dist_eq_norm, sub_zero] at d1 d2
  obtain ⟨v', e, -, -⟩ := exists_inverse_norm_le_one d1
  exact ⟨_, v', v, exp_intertwines_ad_of_derivation (y := v) d2.le, e, rfl⟩

theorem eventually_low_charpoly_coeffs_zero {l : ℕ} [Fact l.Prime] {L : LieLattice2 n} (A : SquareMatrix n ℚ_[l]) (a0 : Vec2 n ℚ_[l]) (hA : A = ad L ℚ_[l] a0)
    (P : SquareMatrix n ℚ_[l]) (hSignSq : ∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) (hMulBound6 : ∀ z, A *ᵥ P *ᵥ z = 0)
    (BinaryPolynomial2 : ∀ z, A *ᵥ z = 0 → P *ᵥ z = z) (m : ℕ) (hTrailingDegree : m ≤ A.charpoly.natTrailingDegree)
    (hKerComap : ∀ w b, A *ᵥ b = 0 → ad L ℚ_[l] (a0 + P *ᵥ w) *ᵥ b = 0) :
    ∀ᶠ t in 𝓝 a0, ∀ k < m, (ad L ℚ_[l] t).charpoly.coeff k = 0 := by
  subst hA
  filter_upwards [eventually_conj_of_kernel_projection P hSignSq hMulBound6 BinaryPolynomial2] with t ⟨v, v', w, hWitness, e, ht⟩ k hk
  have hCharpolyEq : (ad L ℚ_[l] t).charpoly = (ad L ℚ_[l] (a0 + P *ᵥ w)).charpoly := by
    rw [ht, hWitness.ad_mulVec_eq_conj e]
    have := Matrix.charpoly_units_conj (⟨v, v', e, mul_eq_one_comm.1 e⟩ : (SquareMatrix n ℚ_[l])ˣ) (ad L ℚ_[l] (a0 + P *ᵥ w))
    rw [Units.val_mk, Matrix.inv_eq_right_inv e] at this
    exact this
  rw [hCharpolyEq]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  calc k < m := hk
    _ ≤ (ad L ℚ_[l] a0).charpoly.natTrailingDegree := hTrailingDegree
    _ = finrank ℚ_[l] (LinearMap.ker (Matrix.toLin' (ad L ℚ_[l] a0))) := trailing_degree_eq_finrank_ker _ hSignSq
    _ ≤ _ := Submodule.finrank_mono fun b hb => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb ⊢; exact hKerComap w b hb
    _ ≤ _ := finrank_ker_le_trailing_degree _

theorem tangent_poly_annihilates_ad {D : Datum2} {𝔱 : RationalSubspace D.n} {B : ℕ} {a : Vec2 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : SemisimpleElementData D 𝔱 B a f d)
    (K : Type) [Field K] [CharZero K] : aeval (ad D.L K (fun i => (a i : K))) f = 0 := by
  have e : ad D.L K (fun i => (a i : K)) = (ad D.L ℤ a).map (algebraMap ℤ K) := by rw [ad_map_eq]; simp
  rw [e, aeval_map_algebra_map, T.right_base_of_compatible_forms.2.2.2.1]
  simp

theorem finrank_eq_trailing_degree {D : Datum2} {𝔱 : RationalSubspace D.n} {B : ℕ} {a : Vec2 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : SemisimpleElementData D 𝔱 B a f d) :
    finrank ℚ 𝔱 = (ad D.L ℚ (matrixCentralizer a)).charpoly.natTrailingDegree := by
  obtain ⟨g, hfg, hSupport34⟩ := eq_X_mul_of_separable_root_zero f d T.right_base_of_compatible_forms.2.2.1 T.evalRight.1 T.evalRight.2.2
  obtain ⟨hSignSq, -, -⟩ := semisimple_zero_and_projection (ad D.L ℚ (matrixCentralizer a)) f g hfg hSupport34 (tangent_poly_annihilates_ad T ℚ)
  rw [trailing_degree_eq_finrank_ker _ hSignSq]
  have e : 𝔱 = LinearMap.ker (Matrix.toLin' (ad D.L ℚ (matrixCentralizer a))) := by
    ext b
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (T.ker b).1
  exact congrArg (fun V : RationalSubspace D.n => finrank ℚ V) e

theorem eventually_low_coeffs_zero_two_adic {D : Datum2} {𝔱 : RationalSubspace D.n} {B : ℕ} {a : Vec2 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : SemisimpleElementData D 𝔱 B a f d) :
    ∀ᶠ t in 𝓝 (fun i => (a i : ℚ_[2])), ∀ k < finrank ℚ 𝔱, (ad D.L ℚ_[2] t).charpoly.coeff k = 0 := by
  obtain ⟨g, hfg, hSupport34⟩ := eq_X_mul_of_separable_root_zero f d T.right_base_of_compatible_forms.2.2.1 T.evalRight.1 T.evalRight.2.2
  obtain ⟨A, hA⟩ : ∃ A, A = ad D.L ℚ_[2] (fun i => (a i : ℚ_[2])) := ⟨_, rfl⟩
  obtain ⟨adMatrix, hAdMatrixEq⟩ : ∃ adMatrix, adMatrix = ad D.L ℚ (matrixCentralizer a) := ⟨_, rfl⟩
  obtain ⟨hSignSq, hMulBound6, BinaryPolynomial2⟩ := semisimple_zero_and_projection A f g hfg hSupport34 (hA ▸ tangent_poly_annihilates_ad T ℚ_[2])
  obtain ⟨-, hMulVecEq4, -⟩ := semisimple_zero_and_projection adMatrix f g hfg hSupport34 (hAdMatrixEq ▸ tangent_poly_annihilates_ad T ℚ)
  have hAEqMap : A = adMatrix.map (algebraMap ℚ ℚ_[2]) := by rw [hA, hAdMatrixEq, ad_map_eq]; simp [matrixCentralizer]
  have hTrailingDegree : finrank ℚ 𝔱 ≤ A.charpoly.natTrailingDegree := by
    rw [finrank_eq_trailing_degree T, ← hAdMatrixEq, hAEqMap, Matrix.charpoly_map]
    exact le_natTrailingDegree ((Matrix.charpoly_monic _).map _).ne_zero fun j hj => by
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  have hKernelPair : ∀ k : Vec2 D.n ℚ, adMatrix *ᵥ k = 0 → ∀ b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) *ᵥ b = 0 := by
    intro k hk b hb
    have hmem := (T.ker k).2 ((T.ker k).1.2 (hAdMatrixEq ▸ hk))
    rw [← hAdMatrixEq] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hAevalEqAd⟩ := hmem
    have hp : aeval adMatrix p = ad D.L ℚ k := hAevalEqAd
    by_cases hK6 : k = 0
    · subst hK6; simp [ad]
    have h1 : p.eval 0 • k = 0 := by rw [← aeval_mulVec_of_ker adMatrix p k hk]; exact (congrArg (· *ᵥ k) hp).trans (ad_mulVec_self k)
    have hp0 : p.eval 0 = 0 := (smul_eq_zero.1 h1).resolve_right hK6
    have h2 : ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) = aeval A (p.map (algebraMap ℚ ℚ_[2])) := by
      rw [← ad_map_eq, ← hp, aeval_map_algebraMap, hAEqMap, aeval_map_algebra_map]
    rw [h2, aeval_mulVec_of_ker A _ b hb, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, hp0, map_zero, zero_smul]
  obtain ⟨PQ, hPQ⟩ : ∃ PQ : SquareMatrix D.n ℚ, PQ = (((g.coeff 0 : ℤ) : ℚ))⁻¹ • aeval adMatrix g := ⟨_, rfl⟩
  have hP : ((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g = PQ.map (algebraMap ℚ ℚ_[2]) := by
    have hM : aeval A g = (aeval adMatrix g).map (algebraMap ℚ ℚ_[2]) := by
      rw [← aeval_map_algebraMap ℚ, hAEqMap, aeval_map_algebra_map, aeval_map_algebraMap]
    ext i j
    simp [hPQ, hM]
  have hKerComap : ∀ w b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + (((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g) *ᵥ w) *ᵥ b = 0 := by
    intro w b hb
    rw [ad_eq_ad_linear, map_add, add_mulVec, ← ad_eq_ad_linear, ← hA, hb, zero_add, hP]
    let Ψ : Vec2 D.n ℚ_[2] →ₗ[ℚ_[2]] Vec2 D.n ℚ_[2] :=
      { toFun := fun v => adLinear D.L ℚ_[2] v *ᵥ b
        map_add' := fun x y => by simp [map_add, add_mulVec]
        map_smul' := fun r x => by simp [map_smul, smul_mulVec] }
    have hr : LinearMap.range (PQ.map (algebraMap ℚ ℚ_[2])).mulVecLin ≤ LinearMap.ker Ψ := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : adMatrix *ᵥ (fun i => PQ i j) = 0 := by
        have := hMulVecEq4 (Pi.single j 1)
        rw [← hPQ, mulVec_single_one] at this
        exact this
      have := hKernelPair _ hj b hb
      exact this
    exact hr ⟨w, rfl⟩
  exact eventually_low_charpoly_coeffs_zero A _ hA _ hSignSq hMulBound6 BinaryPolynomial2 _ hTrailingDegree hKerComap

theorem finrank_le_of_tangent_data {D : Datum2} {𝔱 tPrime : RationalSubspace D.n} {B B' : ℕ} {a a' : Vec2 D.n ℤ} {f f' : ℤ[X]} {d d' : ℕ}
    (T : SemisimpleElementData D 𝔱 B a f d) (T' : SemisimpleElementData D tPrime B' a' f' d') : finrank ℚ 𝔱 ≤ finrank ℚ tPrime := by
  rw [finrank_eq_trailing_degree T']
  obtain ⟨u, hu⟩ : ∃ u : Vec2 D.n ℚ, u = matrixCentralizer a' - matrixCentralizer a := ⟨_, rfl⟩
  have hc : Tendsto (fun j : ℕ => (fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i)))
      atTop (𝓝 (fun i => (a i : ℚ_[2]))) := by
    have h0 := PureShimura2.E.TorsionApproximation.tendsto_pow_prime_zero (l := 2)
    have hcont : Continuous fun s : ℚ_[2] => (fun i => (a i : ℚ_[2])) + s • (fun i => algebraMap ℚ ℚ_[2] (u i)) := by
      fun_prop
    have h1 := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def] using h1
  obtain ⟨J, hEventuallyFromJ⟩ := eventually_atTop.1 (hc.eventually (eventually_low_coeffs_zero_two_adic T))
  refine le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin D.n) (Fin D.n) ℚ[X],
      M = (ad D.L ℚ (matrixCentralizer a)).map C + (X : ℚ[X]) • (ad D.L ℚ u).map C := ⟨_, rfl⟩
  have hQ : ∀ s : ℚ, (M.charpoly.coeff k).eval s = (ad D.L ℚ (matrixCentralizer a + s • u)).charpoly.coeff k := by
    intro s
    have e1 : (M.charpoly.coeff k).eval s = (M.charpoly.map (evalRingHom s)).coeff k := by
      rw [coeff_map, coe_evalRingHom]
    have e2 : M.map (evalRingHom s) = ad D.L ℚ (matrixCentralizer a + s • u) := by
      rw [ad_eq_ad_linear, map_add, map_smul, ← ad_eq_ad_linear, ← ad_eq_ad_linear, hM]
      ext i j
      (simp; ring)
    rw [e1, ← Matrix.charpoly_map, e2]
  have hCoeffEvalZero : ∀ j ≥ J, (M.charpoly.coeff k).eval ((2 : ℚ) ^ j) = 0 := by
    intro j hj
    rw [hQ]
    have h := hEventuallyFromJ j hj k hk
    have e3 : ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i))) =
        (ad D.L ℚ (matrixCentralizer a + (2 : ℚ) ^ j • u)).map (algebraMap ℚ ℚ_[2]) := by
      rw [ad_map_eq]
      congr 1
    rw [e3, Matrix.charpoly_map, coeff_map] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ ℚ_[2]).injective).1 h
  have hinf : Set.Infinite {x | IsRoot (M.charpoly.coeff k) x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun j : ℕ => (2 : ℚ) ^ (j + J)) ?_)
    · rintro _ ⟨j, rfl⟩
      exact hCoeffEvalZero _ (Nat.le_add_left J j)
    · intro x y hxy
      have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hxy
      omega
  have h1 := hQ 1
  rw [eq_zero_of_infinite_isRoot _ hinf, eval_zero, one_smul, hu, add_sub_cancel] at h1
  exact h1.symm

theorem tangent_rank_well_defined : rankInvariant := fun _ _ _ _ _ _ _ _ _ _ _ T T' => le_antisymm (finrank_le_of_tangent_data T T') (finrank_le_of_tangent_data T' T)

end
end PureShimura2.EffectiveLieBound
