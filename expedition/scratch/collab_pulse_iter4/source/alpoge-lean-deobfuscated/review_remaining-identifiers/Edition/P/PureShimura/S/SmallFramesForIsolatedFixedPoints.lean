/- Reading edition
Shows that an automorphism with a unique fixed point admits an integral frame vector at
that point with entries polynomially bounded, and derives a quadratic form bound and the
linear descent statement.
-/

import P.SpecialPoints.K.KillingMatrixAndReductionCoverBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix
theorem fixed_point_frame_bound (D : Datum2) {c : ℕ} (hc : PureShimuraBounds2.EffectiveStabilizerBounds.reductionStabilizerWitness D c) : ∀ (x : Vec2 D.n ℝ) (δ : SquareMatrix D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.reindexRat δ y = y ↔ y = x) → LinearGroup.SpannedByBounded (fixedSpace δ) B →
      ∃ t : Vec2 D.n ℤ, E.RationalSlTwoFrame D ⊤ t x ∧ ∀ i, |t i| ≤ (B + charpolyDegreeSum D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix hSetCondition
  have hxV : x ∈ project2 (fixedSpace δ) := mem_real_fixedSpace_iff.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ fixedSpace δ, MvPolynomial.eval a (charpolyCoeffPoly D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, eval_top_charpoly_coeff_ne_zero D 0⟩
  have hMinSpec := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, eval_top_charpoly_coeff_ne_zero D 0⟩
  have hEarlierEvalZero : ∀ j < Nat.find ex, ∀ a ∈ fixedSpace δ, MvPolynomial.eval a (charpolyCoeffPoly D.L j) = 0 := by
    intro j hj a ha
    by_contra hNonzero
    exact Nat.find_min ex hj ⟨a, ha, hNonzero⟩
  have hsub : D.Sub (fixedSpace δ) := fun u hu u' hu' => mem_fixedSpace_iff2.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, mem_fixedSpace_iff2.1 hu, mem_fixedSpace_iff2.1 hu'])
  have hIdealProp : D.TorsionMatrixCompatibility (fixedSpace δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ project2 (fixedSpace δ), ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u ∈ project2 (fixedSpace δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hvMem, rfl⟩ := hy
        rw [PureShimura2.PrimeFiltrationFamily.ad_rat_cast_real, ← PureShimura2.PrimeFiltrationFamily.rat_cast_mulVec_real]
        exact PureShimura2.PrimeFiltrationFamily.mem_real_span_iff_rho_add_central (hsub v hvMem u hu)
      | zero => simp [PureShimura2.L.ad_zero]
      | add y z _ _ hy hz =>
        rw [PureShimura2.L.ad_add, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [PureShimura2.L.ad_smul, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (charpolyCoeffPoly D.L (Nat.find ex)).totalDegree ≤ charpolyDegreeSum D :=
    Finset.single_le_sum (f := fun j => (charpolyCoeffPoly D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', hTSpec, hXAux, hWitnessBound⟩ := hc (fixedSpace δ) x B (charpolyDegreeSum D) _ hIdealProp hSetCondition hκ hMinSpec
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (mem_real_fixedSpace_iff.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, fullSpace_of_charpoly_nonvanishing δ x' (connectedComponentIn_subset _ _ hx) hxV _ hEarlierEvalZero t hTSpec hXAux, hWitnessBound⟩
end PureShimura2.GeometricPointStabilizers
namespace PureShimura2.GeometricPointStabilizers.FixedPointFrames
open Matrix PureShimura2.L
open heightSubmodule.E (PolynomiallyBounded2)
open Transfer4 (queryKey)
theorem exists_integral_vector_bound {scale27 : ℕ} {D : Datum2} (hDist7 : PureShimuraBounds2.EffectiveStabilizerBounds.hzPrimeBound D scale27) (tensor2 : PureShimuraBounds2.EffectiveStabilizerBounds.AuxiliaryDimensionWitnessBound) {C : ℝ} (_ : ⌈C⌉₊ ≤ scale27) (c : ℝ) : ∃ b ≤ PureShimuraBounds2.A 30 scale27, ∀ P,
    PureShimuraBounds2.EffectiveStabilizerBounds.B.reductionChartPairWitness D P P c C → ∀ x (δ δ' : SquareMatrix D.n ℚ) (N : ℕ) A B, D.IntegralChangeOfBasis P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → queryKey A = (N : ℚ) • δ → queryKey B = (N : ℚ) • δ' → (∀ y ∈ D.X, realMatrix δ *ᵥ y = y ↔ y = x) →
    ∃ t : Vec2 D.n ℤ, E.RationalSlTwoFrame D ⊤ t x ∧ |t ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have hLamLarge := hDist7.hundred_le_lam
  have := hDist7.sz.1
  obtain ⟨c₁, _, h₁⟩ := tensor2 D.n scale27 hLamLarge this
  obtain ⟨c₂, _, h₂⟩ := hDist7.main3
  replace h₂ := fixed_point_frame_bound D h₂
  obtain ⟨b, shiftedVertexProduct, hb⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.exists_power_bound_le_value_at_two (f := fun q => (∑ i, ∑ j, (killingMatrix2 D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + charpolyDegreeSum D + 2) ^ c₂) ^ 2) (by repeat' first | exact .id2 | exact .constantLift _ | apply SpecialPointTorsion.PolynomiallyBounded.add | apply SpecialPointTorsion.PolynomiallyBounded.mul | apply SpecialPointTorsion.PolynomiallyBounded.pow)
  refine ⟨b, shiftedVertexProduct.trans (by
    have := PureShimuraBounds2.EffectiveStabilizerBounds.B.sum_abs_killing_entries_le hLamLarge hDist7.sz
    have : charpolyDegreeSum D ≤ PureShimuraBounds2.A 2 scale27 := (PureShimuraBounds2.EffectiveStabilizerBounds.B.ackermannBound2 D).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLarge (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLarge | apply PureShimuraBounds2.Setup6.segmentProfile hLamLarge | apply PureShimuraBounds2.Setup6.scale2 hLamLarge | apply PureShimuraBounds2.Setup6.toPoint2 hLamLarge)
    beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLarge (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLarge | apply PureShimuraBounds2.Setup6.segmentProfile hLamLarge | apply PureShimuraBounds2.Setup6.scale2 hLamLarge | apply PureShimuraBounds2.Setup6.toPoint2 hLamLarge), fun P hC x δ δ' N A B r m h i hPos13 a a' f => ?_⟩
  have i' : realMatrix δ * realMatrix δ' = 1 := by rw [← ratMatrixToReal_mul, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have hTransposeMulEq : (realMatrix δ)ᵀ * D.twistedKillingForm (realMatrix δ *ᵥ x) = D.twistedKillingForm x * realMatrix δ' := by
    change _ * -(killingMatrix2 D.L ℝ * twistMatrix D.L _) = -(killingMatrix2 D.L ℝ * twistMatrix D.L x) * _
    rw [harm.twistMatrix (realMatrix_mul_ad_eq_ad_mul h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, harm.killingMatrix2 (realMatrix_mul_ad_eq_ad_mul h) i']
  rw [(f x m).2 rfl] at hTransposeMulEq
  have hBAEqScalar : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (intCast_mul2 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have rowSchedule := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [hControl5 a, hControl5 a', transpose_smul, smul_mul_assoc, mul_smul_comm, hTransposeMulEq])
    (by positivity) (by
      rw [hBAEqScalar, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have hDeltaSetBound : LinearGroup.HeightBoundedSubspaces.CutOutInWeight2 (fixedSpace δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : SquareMatrix D.n ℤ) : SquareMatrix D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (rowSchedule p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [mem_fixedSpace_iff2, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : matrixCentralizer ((A - (N : ℤ) • (1 : SquareMatrix D.n ℤ) : SquareMatrix D.n ℤ) p) = (N : ℚ) • (δ - 1 : SquareMatrix D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [matrixCentralizer, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hPos13.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ hDeltaSetBound)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem exists_bound7 {scale27 : ℕ} {D : Datum2} (hDist7 : PureShimuraBounds2.EffectiveStabilizerBounds.hzPrimeBound D scale27) (tensor2 : PureShimuraBounds2.EffectiveStabilizerBounds.AuxiliaryDimensionWitnessBound) :
    ∃ b ≤ PureShimuraBounds2.A 30 scale27, PureShimuraBounds2.Setup6.rowSchedule (fun h : IsolatedFixedPointHeightBound ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2) b := by
  obtain ⟨c, PP, hParameterCondition, -, -, C, hCSpec, bs⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.reduce2 hDist7.red
  obtain ⟨b, shiftedVertexProduct, hb⟩ := exists_integral_vector_bound hDist7 tensor2 hCSpec c
  refine ⟨b, shiftedVertexProduct, fun x δ N h ⟨hPos13, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := hParameterCondition x m
  have u := LinearGroup.UniformStatement.isAut_unipotent_real g
  have u' := LinearGroup.UniformStatement.isAut_unipotent_real (inv_mem g)
  have e : ∀ y, realMatrix (castMap2 γ * δ * castMap2 γ⁻¹) *ᵥ y = act2 γ (realMatrix δ *ᵥ act2 γ⁻¹ y) := fun y => by
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ), congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ⁻¹)]
  have k : ∀ y, act2 γ⁻¹ (act2 γ y) = y := fun y => by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have k' : ∀ y, act2 γ (act2 γ⁻¹ y) = y := fun y => by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, mul_inv_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have z : ∀ {A ε}, queryKey A = (N : ℚ) • ε → queryKey (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (castMap2 γ * ε * castMap2 γ⁻¹) := fun q => by
    rw [intCast_mul2, intCast_mul2, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : castMap2 γ * castMap2 γ⁻¹ = 1 ∧ castMap2 γ⁻¹ * castMap2 γ = 1 := cast_integral_matrix_inv_products γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (castMap2 γ * δ * castMap2 γ⁻¹) (castMap2 γ * δ⁻¹ * castMap2 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨harm.mul (harm.mul (cast_matrix_intertwines_ad u) h.1) (cast_matrix_intertwines_ad u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (castMap2 γ⁻¹), ← mul_assoc (castMap2 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    hPos13 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := harm.monoElt (cast_matrix_intertwines_ad (R := ℚ) u) v (castMap2 γ⁻¹ *ᵥ matrixCentralizer t)
    rw [mulVec_mulVec _ (hgZero2 ℚ γ) (castMap2 γ⁻¹), show hgZero2 ℚ γ * castMap2 γ⁻¹ = 1 from i.1, one_mulVec, show castMap2 γ⁻¹ *ᵥ matrixCentralizer t = _ from (PrimeFiltrationFamily.int_cast_mulVec_rat _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← realMatrix_mulVec_cast, show realMatrix (hgZero2 ℚ γ) *ᵥ countable_algebraicClosure_rat v = _ from congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((harm.monoElt (cast_matrix_intertwines_ad (R := ℝ) u) x (countable_algebraicClosure_rat v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← harm.killingMatrix2 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end PureShimura2.GeometricPointStabilizers.FixedPointFrames
namespace PureShimura2.GeometricPointStabilizers
open Matrix
theorem linear_descent_of_trivial_torsion_fiber3 (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.FirstJointWitnessFromStabilizerAndSupport S := by
  rintro tensor2 D scale27 hDist7 ⟨c, _, hc⟩ pt
  have hLamLarge := hDist7.hundred_le_lam
  have : scale27 ≤ scale27 := le_rfl
  obtain ⟨b, _, hb⟩ := FixedPointFrames.exists_bound7 hDist7 tensor2
  obtain ⟨y, k, η, hKYCondition, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).Support2 k y ∧ (S.C D).HasIntegralHeightBound k y η ∧
      ∃ m ≤ PureShimuraBounds2.A 2 scale27, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, scale27 + scale27 + 3, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLarge (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLarge | apply PureShimuraBounds2.Setup6.segmentProfile hLamLarge | apply PureShimuraBounds2.Setup6.scale2 hLamLarge | apply PureShimuraBounds2.Setup6.toPoint2 hLamLarge, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d scale27) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hLamLarge (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hLamLarge | apply PureShimuraBounds2.Setup6.segmentProfile hLamLarge | apply PureShimuraBounds2.Setup6.scale2 hLamLarge | apply PureShimuraBounds2.Setup6.toPoint2 hLamLarge, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) hKYCondition hh ⟨PrimeFiltrationFamily.bot_compatible hKYCondition.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [matrixCentralizer]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [lieCenter_bot_eq_top]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [lieCenter_bot_eq_top]; exact PureShimura2.L.mem_realSpan_top⟩ (by rw [lieCenter_bot_eq_top]; exact hp) ht
  obtain ⟨k', -, hfin, hFieldBound, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have hFinrankSumLePow : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hFinrankSumLePow c
  refine ⟨k', hFieldBound, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end PureShimura2.GeometricPointStabilizers
