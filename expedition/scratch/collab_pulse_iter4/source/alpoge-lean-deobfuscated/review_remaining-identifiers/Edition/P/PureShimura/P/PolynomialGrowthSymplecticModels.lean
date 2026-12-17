/- Reading edition
Proves closure properties of polynomially bounded functions and constructs, under degree
and height hypotheses, symplectic integral models with commuting bounded frame values
satisfying trace bounds.
-/

import P.PureShimura.S.SegmentOutputsBlockGluing
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SymplecticModel
open Matrix Finset Polynomial

def encodedChartWitness (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem encodedChartWitness.const (n : ℕ) : encodedChartWitness fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem encodedChartWitness.id2 : encodedChartWitness fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem encodedChartWitness.mul {f g : ℕ → ℕ} : encodedChartWitness f → encodedChartWitness g → encodedChartWitness fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem encodedChartWitness.add {f g : ℕ → ℕ} : encodedChartWitness f → encodedChartWitness g → encodedChartWitness fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem encodedChartWitness.pow {f : ℕ → ℕ} (n : ℕ) : encodedChartWitness f → encodedChartWitness fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem exists_iterated_contraction {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def scaledOrbitSet {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * CoordPolynomial C l * σ')}
theorem exists_bounded_symplectic_commuting {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (hDomC : Db 1 C) (hLayout : HasCyclicBasis (R C)) (hG : isChartPlace G) (b : IsIntertwining G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (hTwoLeV : 2 ≤ V) (hDLeV : d ≤ V) (hPowLeV2 : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : BoundedSplitting V (-J (Fin g) ℚ) 1 σ σ')
    (rho_inv_mul_rho : isChartPlace (-(J (Fin g) ℝ * (R σ * u * R σ')))) (hIntertwine4 : ∀ k, IsIntertwining (J (Fin g) ℚ) (σ * CoordPolynomial C k * σ') (-(σ * CoordPolynomial C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ isChartPlace (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' scaledOrbitSet V C σ σ') ∧ ∀ A ∈ scaledOrbitSet V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ scaledOrbitSet V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := hLayout.exists_nonzero_control_one_of_inv_ht hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.hLeftInv7, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), cast_mul_eq_one y.hLeftInv7, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [cast_mul_eq_one y.hKMulYEq], rho_inv_mul_rho⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, hNSpec⟩ := ((y.hDomK.mul (denomBounded_oddPow hDomC l)).mul y.hDomY).exists_scaled_integral2
    obtain ⟨A, hA⟩ := hNSpec.int
    have : R σ * w l • CoordPolynomial (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [ratReal_oddPow, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have hTransposeMulJ : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, IsIntertwining] using (hIntertwine4 l).smul (N : ℚ))
  refine ⟨?_, by rw [hTransposeMulJ, mul_neg, neg_add_cancel], ?_⟩
  · have z := oddPow_growth_bound hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.abs_trace_le3 (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (CoordPolynomial C l * CoordPolynomial C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.hLeftInv7, one_mul]; rfl
    rw [← ratReal_oddPow, ← cast_mul4, trace_ratReal, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, hTransposeMulJ, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have hNegTraceSqLe : -(CoordPolynomial C l * CoordPolynomial C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have hNegTraceASqLe : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left hNegTraceSqLe (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast hNegTraceASqLe
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (commute_oddPow (commute_oddPow (Commute.refl C) l).symm l').eq])

theorem exists_symplectic_model_of_degree (hBase44 : ∀ m, ∃ c, BoundedSymplecticBasisExists m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    degree4 a = d → ψᵀ = -ψ → ψ.det ≠ 0 → IsIntertwining ψ a (-a) → Irreducible (minpoly ℚ a) → Db X ψ → Db X ψ⁻¹ → Db 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, isChartPlace Q ∧ IsIntertwining Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ isChartPlace (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), isChartPlace Q → j * R a = R a * j → IsIntertwining (R ψ) j (-j) → (∀ i, IsAdStable ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + degree4 a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        SegmentOutputs ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := hBase44 d
  obtain ⟨c₂, s2⟩ := hBase44 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : encodedChartWitness t := ht ▸ (encodedChartWitness.const _).mul (encodedChartWitness.id2.mul encodedChartWitness.id2)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => exists_iterated_contraction (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 huCond ir hPsiCond hTransformInput hCompInput ta hu ⟨Q₀, q0, hQSpec⟩
  have d0 : 0 < degree4 a := ir.natDegree_pos
  have : NeZero (degree4 a) := ⟨d0.ne'⟩
  have hMinpolyDegLe : degree4 a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have hFactPos := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have hFactLe := Nat.factorial_le hMinpolyDegLe
  obtain ⟨C, hDomC, hIntertwine⟩ := comp ir hCompInput
  obtain ⟨Y₀, hYSpec, -⟩ := exists_leftInverse_of_invariant_vector ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have hRIntertwine : R a * R (krylovMatrix a 1) = R (krylovMatrix a 1) * R C := by simpa using congrArg R (hIntertwine 1)
  have hLayout : HasCyclicBasis (R C) := fun l => by
    have e : ∀ l : Fin (degree4 a), R (krylovMatrix a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← cast_pow2]; simp [R, krylovMatrix, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← cast_mul_eq_one hYSpec, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (krylovMatrix a 1) = R (krylovMatrix a 1) * R C ^ l.1 by
        simpa using aeval_mul_eq_mul_aeval hRIntertwine (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      cast_mul_eq_one hYSpec, Matrix.one_mul]
  have hG := q0.pull (cast_mul_eq_one hYSpec)
  have b := hQSpec.restrict_skew hRIntertwine
  have o : PolynomialAction ((R (krylovMatrix a 1))ᵀ * Q₀ * R (krylovMatrix a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← hRIntertwine, ← mulVec_mulVec]
    exact (q0.weightedProductSum hQSpec).2.mono q0 (by rw [neg_mul, trace_neg, ← cast_mul4, trace_ratReal]; exact_mod_cast ta) _
  have hNegTraceLe : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.abs_trace_le3 (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ hMinpolyDegLe).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have huIntertwine : ∀ i, u i * R (krylovMatrix a 1) = R (krylovMatrix a 1) * aeval (R C) (P i) := fun i => hP i ▸ aeval_mul_eq_mul_aeval hRIntertwine _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨aeval_mul_eq_mul_aeval rfl _, cancel_left_of_leftInverse (cast_mul_eq_one hYSpec) (by
    rw [← Matrix.mul_assoc, ← huIntertwine, Matrix.mul_assoc, ← huIntertwine, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (degree4 a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, hXSqLeT⟩ := tb _ le_rfl
  have hkBase := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 rho_inv_mul_rho hIntertwine4 using transportModel s1 (g2.trans (two_mul g).symm) hDomC hLayout hG b (hNegTraceLe _ hXSqLeT) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))),
    fun i => scaledOrbitSet ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (exists_bounded_symplectic_commuting hDomC hLayout hG b (hNegTraceLe _ hXSqLeT) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (rho_inv_mul_rho _ (hp i))
      (hIntertwine4 _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨hFactAddLeT, hSqLeT, hXSqLeTShift⟩ := tb (X + B + 2) (by omega)
  have hkShift := (hk (X + B + 2) (by omega)).2.2.2
  have hPowLePow := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have htLePowM : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) hSqLeT
  obtain ⟨φ, φ', a1, a2, a3, hPhiProp, hPhiCond⟩ := segmentOutputs_of_ad_stable_pair (W := (X + B + 2) ^ k) (T := t (X + B + 2)) hLayout hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans hPowLePow))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans hPowLePow)) (by simp; omega) (le_trans (by nlinarith) hSqLeT) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := joinedRays s2 ir hCompInput hψ u0 huCond (g2.trans (two_mul g).symm) hIntertwine hLayout (hNegTraceLe _ (hXSqLeTShift.trans htLePowM)) (hPsiCond.mono (t8.trans htLePowM))
        (hTransformInput.mono (t8.trans htLePowM)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [cancel_left_of_leftInverse (cast_mul_eq_one hYSpec) ((huIntertwine 0).symm.trans (z.1 ▸ huIntertwine 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, hPhiProp, hPhiCond.trans (Nat.cast_le.2 l)⟩
end PureShimura2.ModularFunctionBounds.SymplecticModel
