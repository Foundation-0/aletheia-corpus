/- Reading edition
Uses derivation identities and determinant calculations to show that coordinate ratios
with the last partial derivative as denominator are logarithmic forms under smoothness and
degree hypotheses.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData MvPolynomial

theorem derivation_number_field_map_eq_zero {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    (D : Derivation ℚ L L) (ι : K →+* L) (c : K) : D (ι c) = 0 := by
  have hint : IsIntegral ℚ (ι c) := (Algebra.IsIntegral.isIntegral (R := ℚ) c).map ι.toRatAlgHom
  have h0 : Polynomial.aeval (ι c) (minpoly ℚ (ι c)) = 0 := minpoly.aeval ℚ (ι c)
  have hsep : (minpoly ℚ (ι c)).Separable := (minpoly.irreducible hint).separable
  have hd := D.map_aeval (minpoly ℚ (ι c)) (ι c)
  rw [h0, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero h0)

theorem derivation_eval2 {K L σ : Type} [CommRing K] [Field L] [CharZero L] [Fintype σ] [DecidableEq σ]
    (D : Derivation ℚ L L) (ι : K →+* L) (hι : ∀ c, D (ι c) = 0) (z : σ → L) (p : MvPolynomial σ K) :
    D (eval₂ ι z p) = ∑ l, eval₂ ι z (pderiv l p) * D (z l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hι]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [add_comm]
    congr 1
    simp [apply_ite (eval₂ ι z)]

theorem eval2_homogeneous_mul {K L σ : Type} [CommRing K] [CommRing L] [Fintype σ]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) (ι : K →+* L) (c : L) (w : σ → L) :
    eval₂ ι (fun l => c * w l) p = c ^ d * eval₂ ι w p := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : ∑ i, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs']
  ring

theorem det_cons_single_row {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1)) (c : R)
    (rows : Fin n → Fin (n + 1) → R) :
    (Matrix.of (Fin.cons (Pi.single k c) rows : Fin (n + 1) → Fin (n + 1) → R)).det =
      (-1) ^ (k : ℕ) * c * (Matrix.of fun r l => rows r (k.succAbove l)).det := by
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single k]
  · simp [Matrix.submatrix]
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

theorem det_of_unit_column {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (h0 : M 0 i = 1) (hs : ∀ a : Fin n, M a.succ i = 0) :
    M.det = (-1) ^ (i : ℕ) * (M.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.det_succ_column _ i, Fin.sum_univ_succ]
  simp [h0, hs]

theorem cofactor_mul_kernel_coord_eq {R : Type} [CommRing R] {n : ℕ} (rows : Fin n → Fin (n + 1) → R)
    (v : Fin (n + 1) → R) (hWitness : ∀ r, ∑ l, rows r l * v l = 0) (k k' : Fin (n + 1)) :
    (Matrix.of (Fin.cons (Pi.single k' 1) rows : Fin (n + 1) → Fin (n + 1) → R)).det * v k =
      (Matrix.of (Fin.cons (Pi.single k 1) rows : Fin (n + 1) → Fin (n + 1) → R)).det * v k' := by
  set A := Matrix.of (Fin.cons (Pi.single k' 1) rows : Fin (n + 1) → Fin (n + 1) → R) with hA
  have hAv : A.mulVec v = Pi.single 0 (v k') := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hA, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp [hA, Matrix.mulVec, dotProduct, hWitness r, Pi.single_apply, Fin.succ_ne_zero]
  have h := congrArg (fun u => (A.adjugate.mulVec u) k) hAv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have hUpdateRowEq : A.updateRow 0 (Pi.single k 1) =
      Matrix.of (Fin.cons (Pi.single k 1) rows : Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · simp [hA, Matrix.updateRow_ne (Fin.succ_ne_zero r)]
  rw [← hUpdateRowEq, ← Matrix.adjugate_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using h

theorem det_normalized_derivative_rows {R : Type} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R)
    (restRows : Fin n → Fin (n + 2) → R) (h0 : z 0 = 1) (hD0 : ∀ a, restRows a 0 = 0)
    (hD : ∀ a c : Fin n, restRows a c.succ.castSucc = if c = a then 1 else 0) :
    (Matrix.of (Fin.cons (Pi.single (Fin.last _) 1) (Fin.cons z restRows) : Fin (n + 2) → Fin (n + 2) → R)).det =
      (-1) ^ (n + 1) := by
  rw [det_cons_single_row, det_of_unit_column _ 0]
  · have h1 : ((Matrix.of fun r l => (Fin.cons z restRows : Fin (n + 1) → Fin (n + 2) → R) r
        ((Fin.last _).succAbove l)).submatrix Fin.succ (0 : Fin (n + 1)).succAbove) = 1 := by
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.succAbove_last, Fin.succAbove_zero,
        hD, Matrix.one_apply]
      by_cases h : a = c
      · simp [h]
      · simp [h, Ne.symm h]
    rw [h1]
    simp
  · simp [h0]
  · intro a
    simp [hD0]

theorem scaled_derivative_matrix_factorization {R : Type} [CommRing R] {n : ℕ} (y z w : Fin (n + 2) → R) (restRows otherRows : Fin n → Fin (n + 2) → R)
    (c : R) (d : Fin n → R) (hz : ∀ l, z l = c * w l) (hD : ∀ a l, restRows a l = d a * w l + c * otherRows a l) :
    (Matrix.of (Fin.cons y (Fin.cons z restRows) : Fin (n + 2) → Fin (n + 2) → R)) =
      Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
        fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R) *
      Matrix.of (Fin.cons y (Fin.cons w otherRows) : Fin (n + 2) → Fin (n + 2) → R) := by
  ext r l
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [Pi.single_apply]
  · refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, hz]
    · simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, hD]

theorem det_derivative_scaling_matrix {R : Type} [CommRing R] {n : ℕ} (c : R) (d : Fin n → R) :
    (Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R)).det =
      c ^ (n + 1) := by
  have hSuccEqOne : ∀ l : Fin (n + 1), Fin.succ l = 1 ↔ l = 0 := fun l => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]
  have e1 : (Matrix.of fun r l => (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1 : Fin (n + 1) → Fin (n + 2) → R) r
        ((0 : Fin (n + 2)).succAbove l)) =
      Matrix.of (Fin.cons (Pi.single 0 c) (fun a => d a • Pi.single 0 1 + c • Pi.single a.succ 1) :
        Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, hSuccEqOne]
    · simp [Pi.single_apply, hSuccEqOne, Fin.succ_inj]
  have e2 : (Matrix.of fun (a : Fin n) (l : Fin n) =>
      (d a • Pi.single 0 1 + c • Pi.single a.succ 1 : Fin (n + 1) → R) ((0 : Fin (n + 1)).succAbove l)) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    ext a l
    simp [Pi.single_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
  rw [det_cons_single_row, e1, det_cons_single_row, e2, Matrix.det_smul, Matrix.det_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.card_fin, mul_one]
  ring

theorem exists_alg_closure_map_killing_prime {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (ιR : K →+* R) (p : Ideal R) [hp : p.IsPrime] :
    ∃ ψ : R →+* AlgebraicClosure K, ψ.comp ιR = algebraMap K (AlgebraicClosure K) ∧ ∀ r ∈ p, ψ r = 0 := by
  obtain ⟨m, hm, hpLe⟩ := Ideal.exists_le_maximal p hp.ne_top
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℚ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  haveI : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  letI : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp ιR).toAlgebra
  haveI : IsScalarTower ℚ K (R ⧸ m) := IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap K (R ⧸ m)).comp (algebraMap ℚ K))) x
  haveI : Algebra.IsAlgebraic K (R ⧸ m) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : (R ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk m), ?_, fun r hr => ?_⟩
  · ext c
    exact φ.commutes c
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hpLe hr)]

theorem coordinate_div_last_partial_is_log_form : HypersurfaceResidueLogForms := by
  intro K _ _ P N F X hN hF hsmooth i b q
  classical
  obtain ⟨k, rfl⟩ : ∃ k, N = P.n + 3 + k := ⟨N - (P.n + 3), by omega⟩
  have hZNeZero2 : ∀ l, X.z l ≠ 0 := by
    intro l
    obtain ⟨c, hc⟩ := X.jet_block_map_eq_top l
    have h := P.x_ne c
    rw [X.hXOneOrVar, hc] at h
    exact right_ne_zero_of_mul h
  have hγ_ne : ∀ c, X.ι (X.γ c) ≠ 0 := fun c => left_ne_zero_of_mul (X.hXOneOrVar c ▸ P.x_ne c)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = X.z (X.e b) := ⟨_, rfl⟩
  have hc0NeZero : c0 ≠ 0 := hc0 ▸ hZNeZero2 _
  obtain ⟨w, hw⟩ : ∃ w : Fin (P.n + 2) → P.K, ∀ l, w l = X.z l / c0 := ⟨_, fun _ => rfl⟩
  have hzw : ∀ l, X.z l = c0 * w l := fun l => by rw [hw]; field_simp
  have hzEq : X.z = fun l => c0 * w l := funext hzw
  have hwOne : w (X.e b) = 1 := by rw [hw, ← hc0]; exact div_self hc0NeZero
  have hw0 : w 0 = c0⁻¹ := by rw [hw, X.z_zero, one_div]
  have hwMem : ∀ l, w l ∈ P.chart2 b := by
    intro l
    obtain ⟨c, hc⟩ := X.jet_block_map_eq_top l
    have h1 : P.x c / P.x b ∈ P.chart2 b := Algebra.subset_adjoin ⟨c, rfl⟩
    have h2 : X.ι (X.γ b / X.γ c) ∈ P.chart2 b := X.algebra_map_mem_gen_of_primitive_element b _
    have : w l = P.x c / P.x b * X.ι (X.γ b / X.γ c) := by
      rw [hw, X.hXOneOrVar, X.hXOneOrVar, hc, map_div₀, hc0]
      field_simp [hγ_ne b, hγ_ne c, hZNeZero2 l, hZNeZero2 (X.e b)]
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2
  haveI : Algebra.FiniteType ℚ (P.chart2 b) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨Finset.univ.image (fun i => P.x i / P.x b), by simp [Pair.chart2]⟩
  let ιR : K →+* P.chart2 b := X.ι.codRestrict (P.chart2 b) (X.algebra_map_mem_gen_of_primitive_element b)
  let chartPoint : Fin (P.n + 2) → P.chart2 b := fun l => ⟨w l, hwMem l⟩
  have hEvalCoe : ∀ p : MvPolynomial (Fin (P.n + 2)) K, ((eval₂ ιR chartPoint p : P.chart2 b) : P.K) = eval₂ X.ι w p := by
    intro p
    have h1 : ((P.chart2 b).val.toRingHom).comp ιR = X.ι := RingHom.ext fun _ => rfl
    have h2 : (P.chart2 b).val.toRingHom ∘ chartPoint = w := rfl
    have := MvPolynomial.eval₂_comp_left ((P.chart2 b).val.toRingHom) ιR chartPoint p
    rw [h1, h2] at this
    exact this
  have hwROne : chartPoint (X.e b) = 1 := Subtype.ext (by simp [chartPoint, hwOne])
  have hFzZero : eval₂ X.ι X.z F = 0 := (X.generic2 _ F hF).mpr dvd_rfl
  have hFwZero : eval₂ X.ι w F = 0 := by
    have h := eval2_homogeneous_mul hF X.ι c0 w
    rw [← hzEq, hFzZero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hc0NeZero)
  have hEulerSumZero : ∑ l, chartPoint l * eval₂ ιR chartPoint (pderiv l F) = 0 := by
    have h := congrArg (eval₂Hom ιR chartPoint) hF.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
    refine h.trans ?_
    have : eval₂ ιR chartPoint F = 0 := Subtype.ext (by rw [hEvalCoe]; exact hFwZero)
    rw [this, smul_zero]
  obtain ⟨j, hj, hDerivNotMem⟩ : ∃ j, j ≠ X.e b ∧ eval₂ ιR chartPoint (pderiv j F) ∉ q.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have hDerivMem : ∀ l, eval₂ ιR chartPoint (pderiv l F) ∈ q.asIdeal := by
      intro l
      rcases eq_or_ne l (X.e b) with rfl | hl
      · have hsum := hEulerSumZero
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X.e b)), hwROne, one_mul] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact q.asIdeal.neg_mem_iff.mpr (q.asIdeal.sum_mem fun l' hl' =>
          q.asIdeal.mul_mem_left _ (hcon l' (Finset.ne_of_mem_erase hl')))
      · exact hcon l hl
    obtain ⟨ψ, hPsiKernel, hPsiSpec⟩ := exists_alg_closure_map_killing_prime ιR q.asIdeal
    have hPoint := hsmooth (fun l => ψ (chartPoint l)) (fun l => by
      rw [aeval_def, ← hPsiKernel]
      exact (MvPolynomial.eval₂_comp_left ψ ιR chartPoint (pderiv l F)).symm.trans (hPsiSpec _ (hDerivMem l)))
    have := congrFun hPoint (X.e b)
    simp only [hwROne, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨preIndex, hSuccAbove⟩ := Fin.exists_succAbove_eq hj.symm
  have hPartialNeZero : eval₂ X.ι w (pderiv j F) ≠ 0 := by
    intro h0
    apply hDerivNotMem
    have : eval₂ ιR chartPoint (pderiv j F) = 0 := Subtype.ext (by rw [hEvalCoe]; exact h0)
    rw [this]
    exact q.asIdeal.zero_mem
  have hOneNotMem : (1 : P.chart2 b) ∉ q.asIdeal := (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  let σ : Fin P.n → Fin (P.n + 2) := fun c => j.succAbove (preIndex.succAbove c)
  let adjusted : Fin P.n → P.chart2 b := fun c => if chartPoint (σ c) ∈ q.asIdeal then chartPoint (σ c) + 1 else chartPoint (σ c)
  have hAdjustedNotMem : ∀ c, adjusted c ∉ q.asIdeal := by
    intro c
    by_cases h : chartPoint (σ c) ∈ q.asIdeal
    · simp only [adjusted, if_pos h]
      intro h'
      exact hOneNotMem (by simpa using q.asIdeal.sub_mem h' h)
    · simpa [adjusted, if_neg h] using h
  let U : Fin P.n → P.K := fun c => (adjusted c : P.K)
  have hUNeZero : ∀ c, U c ≠ 0 := fun c h => hAdjustedNotMem c (by
    have : adjusted c = 0 := Subtype.ext h
    rw [this]
    exact q.asIdeal.zero_mem)
  have hDerivEq : ∀ a c, P.basisOfQDerivations a (U c) = P.basisOfQDerivations a (w (σ c)) := by
    intro a c
    by_cases h : chartPoint (σ c) ∈ q.asIdeal <;> simp [U, adjusted, h, chartPoint, Derivation.map_one_eq_zero]
  have hDerivConst : ∀ a c, P.basisOfQDerivations a (X.ι c) = 0 := fun a c => derivation_number_field_map_eq_zero _ _ _
  have hRowSum : ∀ r, ∑ l, (Fin.cons X.z (fun a l => P.basisOfQDerivations a (X.z l)) : Fin (P.n + 1) → Fin (P.n + 2) → P.K) r l *
      eval₂ X.ι X.z (pderiv l F) = 0 := by
    intro r
    refine Fin.cases ?_ (fun a => ?_) r
    · have h := congrArg (eval₂Hom X.ι X.z) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
      simpa [hFzZero] using h
    · have h := derivation_eval2 (P.basisOfQDerivations a) X.ι (hDerivConst a) X.z F
      rw [hFzZero, map_zero] at h
      simpa [mul_comm] using h.symm
  have hadj := cofactor_mul_kernel_coord_eq (Fin.cons X.z (fun a l => P.basisOfQDerivations a (X.z l)))
    (fun l => eval₂ X.ι X.z (pderiv l F)) hRowSum j (Fin.last _)
  have hDetZRel := det_normalized_derivative_rows X.z (fun a l => P.basisOfQDerivations a (X.z l)) X.z_zero
    (fun a => by rw [X.z_zero]; exact Derivation.map_one_eq_zero _) (fun a c => X.dual c a)
  have hDetRel := scaled_derivative_matrix_factorization (Pi.single j 1) X.z w (fun a l => P.basisOfQDerivations a (X.z l)) (fun a l => P.basisOfQDerivations a (w l)) c0
    (fun a => P.basisOfQDerivations a c0) hzw (fun a l => by rw [hzw l, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have hDetConst := det_derivative_scaling_matrix c0 (fun a => P.basisOfQDerivations a c0)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (Matrix.of fun a c => P.basisOfQDerivations a (w (σ c))).det := ⟨_, rfl⟩
  have hMatrixEq : (Matrix.of (Fin.cons (Pi.single j 1) (Fin.cons w fun a l => P.basisOfQDerivations a (w l)) :
      Fin (P.n + 2) → Fin (P.n + 2) → P.K)).det = (-1) ^ (j : ℕ) * ((-1) ^ (preIndex : ℕ) * Δ) := by
    rw [det_cons_single_row, det_of_unit_column _ preIndex, hΔ, mul_one]
    · congr 3
    · simp [hSuccAbove, hwOne]
    · intro a
      simp [hSuccAbove, hwOne, Derivation.map_one_eq_zero]
  have hWronskEq : P.logJacobian2 U = (∏ c, U c)⁻¹ * Δ := by
    rw [hΔ, ← Matrix.det_transpose, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    unfold Pair.logJacobian2
    congr 1
    ext c a
    simp [hDerivEq, div_eq_inv_mul]
  have hDerivScale : eval₂ X.ι X.z (pderiv j F) = c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) := by
    have h := eval2_homogeneous_mul (hF.pderiv (i := j)) X.ι c0 w
    rw [← hzEq, show P.n + 3 + k - 1 = P.n + 2 + k by omega] at h
    exact h
  have hSignedDeriv : (-1 : P.K) ^ (P.n + 1) * eval₂ X.ι X.z (pderiv j F) =
      c0 ^ (P.n + 1) * ((-1) ^ (j : ℕ) * ((-1) ^ (preIndex : ℕ) * Δ)) * eval₂ X.ι X.z (pderiv (Fin.last _) F) := by
    have h := hadj
    rw [hDetZRel, hDetRel, Matrix.det_mul, hDetConst, hMatrixEq] at h
    linear_combination h
  have hLastDerivNeZero : eval₂ X.ι X.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, hDerivScale] at hSignedDeriv
    have : c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) = 0 := by simpa using hSignedDeriv
    exact mul_ne_zero (pow_ne_zero _ hc0NeZero) hPartialNeZero this
  have hsq : ∀ m : ℕ, ((-1 : P.K) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  obtain ⟨ε, hε⟩ : ∃ ε : P.K, ε = (-1) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (preIndex : ℕ) := ⟨_, rfl⟩
  have hEpsSq : ε * ε = 1 := by
    rw [hε]
    linear_combination ((-1 : P.K) ^ (j : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (preIndex : ℕ) * (-1) ^ (preIndex : ℕ)) * hsq (P.n + 1) +
      ((-1 : P.K) ^ (preIndex : ℕ) * (-1) ^ (preIndex : ℕ)) * hsq j + hsq preIndex
  have hε_ne : ε ≠ 0 := fun h => by simp [h] at hEpsSq
  have hPartialIdentity : Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) = ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F) := by
    apply mul_left_cancel₀ (pow_ne_zero (P.n + 1) hc0NeZero)
    rw [hε]
    linear_combination (-((-1 : P.K) ^ (j : ℕ) * (-1) ^ (preIndex : ℕ))) * hSignedDeriv +
      ((-1 : P.K) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (preIndex : ℕ)) * hDerivScale -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F)) * hsq j -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) * ((-1 : P.K) ^ (j : ℕ)) ^ 2) * hsq preIndex
  have hneg : ∀ m : ℕ, ((-1 : P.K) ^ m) ∈ P.chart2 b := fun m =>
    Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) m
  have hMulInv : ∀ c, (adjusted c : P.K) * (U c)⁻¹ = 1 := fun c => mul_inv_cancel₀ (hUNeZero c)
  have hP : (∏ c, U c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hUNeZero c
  refine ⟨1, fun _ => w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)), fun _ _ => U, ?_, ?_, ?_⟩
  · intro _
    unfold Pair.RegularAt2
    refine ⟨eval₂ ιR chartPoint (pderiv j F), hDerivNotMem, ?_⟩
    rw [hEvalCoe]
    have : eval₂ X.ι w (pderiv j F) * (w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F))) =
        w i * w 0 ^ k * (∏ c, U c) * ε := by
      rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right hEpsSq]
      field_simp <;> ring
    rw [this]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hwMem i)
      (Subalgebra.pow_mem _ (hwMem 0) _)) (Subalgebra.prod_mem _ fun c _ => (adjusted c).2)) ?_
    rw [hε]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hneg _) (hneg _)) (hneg _)
  · intro _ _ c
    show P.UnitOff2 b q (U c)
    unfold Pair.UnitOff2 Pair.RegularAt2
    refine ⟨hUNeZero c, fun j' => ⟨0, ⟨1, hOneNotMem, ?_⟩, ⟨adjusted c, hAdjustedNotMem c, ?_⟩⟩⟩
    · rw [pow_zero, one_mul]
      exact Subalgebra.mul_mem _ (1 : P.chart2 b).2 (adjusted c).2
    · simp only [pow_zero, one_mul, hMulInv]
      exact Subalgebra.one_mem _
  · simp only [pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    rw [hWronskEq, hzw i, hw0, div_eq_iff hLastDerivNeZero]
    have e1 : c0⁻¹ ^ k * c0 ^ (k + 1) = c0 := by
      rw [inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc0NeZero), one_mul]
    have e2 : (∏ c, U c) * (∏ c, U c)⁻¹ = 1 := mul_inv_cancel₀ hP
    have hInvMul : (ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hε_ne hPartialNeZero)
    calc c0 * w i = w i * (c0⁻¹ ^ k * c0 ^ (k + 1)) * ((∏ c, U c) * (∏ c, U c)⁻¹) *
          ((ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F))) := by
            rw [e1, e2, hInvMul]; ring
      _ = w i * c0⁻¹ ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)) * (∏ c, U c)⁻¹ *
          (ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← hPartialIdentity]; ring

end ArithmeticCore.V.importedCharts
