/- Reading edition
Collects bounds on centralizing Lie subalgebras, transport of rational frames under
conjugation by group elements, and a polynomial bound on kernel test levels in terms of
earlier levels.
-/

import P.Siegel.K.KroneckerAdjointEntryBounds

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem count2 {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem lieCenter (h1 : coefficientNorm2) (h3 : hCoordBounds) (h4 : LocalUniformization) (d1 : ThetaStandardAndRational) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties) (hGLe4 : FactorNormBound) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → IsReduced3 c τ → TorsionMatrixCompatibility 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), TorsionMatrixCompatibility 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, IsInfinitesimallySymplectic Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ project2 𝔷) ∧ PrimePowerOrbitLocalSpec (intStep 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := hGLe4 g c hc
  obtain ⟨b, Z⟩ := dvd_of_hat_eq_zero (SymplecticIndex g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, mulVec_eq_zero_of_det_ne_zero, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, hOneLeZ2, hDetNe22⟩ := mulVec_eq_zero_of_det_ne_zero (intStep 𝔫)
  have n' : TorsionMatrixCompatibility (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (realSpan_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (mem_real_span_iff_rho_add_central hA.1), (hDetNe22 _).2 fun B hB => by
      have k := (hDetNe22 _).1 (mem_real_span_iff_rho_add_central hA.2)
      linear_combination (norm := noncomm_ring) hcLe2 τ * k B hB - k B hB * hcLe2 τ -
        commute_of_mem_realSpan k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, b1, b2⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * intToRat _ + intToRat _ * A = 0
      rw [← zero_sub, intToRat_sub, intToRat_J, show intToRat (0 : MatrixFamily g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsInfinitesimallySymplectic]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (hOneLeZ2 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((hOneLeZ2 B).1 hB.2 A hA).symm, fun Y hY2 y2 => (realSpan_inf h4 _ _).ge
    ⟨(s2 Y).2 hY2, (hDetNe22 Y).2 y2⟩, b1, b2.trans (up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (up scaled_C_zero_add_beta_le_C_zero_aux (by positivity)
      (up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem le_of_same_projection (h3 : hCoordBounds) (h5 : SpecialLieStructure) {𝔩 liePrime : Lie g} {τ τ' N v} (h : TorsionMatrixCompatibility 𝔩 τ) (h' : TorsionMatrixCompatibility liePrime τ')
    (p : IsCellProjection 𝔩 N v) (p' : IsCellProjection liePrime N v) : 𝔩 ≤ liePrime := fun A hA => (((h3 g).2.2 liePrime).2.1 A).1
  (((project2 liePrime).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (mem_real_span_iff_rho_add_central hA) ▸ ((h5 g liePrime τ' h').2.2.2.2.2 N v p').1 _))

theorem conj_mem_of_conjugate {γ : SubFamily g} {𝔩 liePrime : Lie g} (h : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) {Y} (hY : Y ∈ project2 𝔩) :
    intMatrixToReal2 γ.1 * Y * intMatrixToReal2 γ⁻¹.1 ∈ project2 liePrime :=
  realSpan_le_iff (P := (project2 liePrime).comap (LinearMap.mulRight ℝ (intMatrixToReal2 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 γ.1)))
    (fun A hA => by
      have := mem_real_span_iff_rho_add_central ((h A).1 hA)
      rwa [← rat_matrix_inv, toR_mul7, toR_mul7, toR_intCast2, toR_intCast2] at this) hY

theorem frame_conj_action_transport (h2 : GramDeterminantBounds) {γ : SubFamily g} {𝔩 liePrime : Lie g} (h : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) {t τ} (hτ : τ ∈ siegelProof g)
    (p : RationalSlTwoFrame 𝔩 t τ) : RationalSlTwoFrame liePrime (γ.1 * t * γ⁻¹.1) (act2 γ.1 τ) := by
  have hInvMul : intToRat γ⁻¹.1 * intToRat γ.1 = 1 := by rw [← rat_matrix_mul, inv_mul2, rat_matrix_one]
  have hMulInv := mul_eq_one_comm.1 hInvMul
  have hBoundedDup := intMatrixToReal_inv_mul γ
  simp only [HasBoundedDuplicationModel, ← rat_matrix_inv] at h
  rw [RationalSlTwoFrame, rat_matrix_mul, rat_matrix_mul, periodComplexStructure_action h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = intToRat γ.1 * A * intToRat γ⁻¹.1 := ⟨intToRat γ⁻¹.1 * A' * intToRat γ.1, by
    rw [mul_assoc, mul_assoc, hMulInv, mul_one, ← mul_assoc, hMulInv, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, hInvMul, one_mul, show ∀ x, x * intToRat γ⁻¹.1 * intToRat γ.1 = x from fun x => by
      rw [mul_assoc, hInvMul, mul_one]] using congrArg (fun x => intToRat γ⁻¹.1 * x * intToRat γ.1) e)
  rw [toR_mul7, toR_mul7, toR_intCast2, toR_intCast2]
  linear_combination (norm := noncomm_ring) intMatrixToReal2 γ.1 * (this + hcLe2 τ * hBoundedDup * toR A - toR A * hBoundedDup * hcLe2 τ) *
    intMatrixToReal2 γ⁻¹.1

theorem agreeOff (h1 : coefficientNorm2) (h5 : SpecialLieStructure) (hProdNonneg24 : MinimalLieDomainProperties) {𝔫 𝔷 : Lie g} {τ D v} (h : IsMinimalLie 𝔫 τ) (hz : TorsionMatrixCompatibility 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, IsInfinitesimallySymplectic Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ project2 𝔷) (p : IsCellProjection 𝔷 D v) :
    (D : ℝ) • hcLe2 τ - map_mem2 (intMatrixToReal2 v) (hcLe2 τ) ∈ project2 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨cartanForm_map_one, complement_mul_add, theta_structure_properties, -⟩ : (∀ Y, map_mem2 (intMatrixToReal2 v) Y ∈ project2 𝔷) ∧ (∀ Y ∈ project2 𝔷, map_mem2 (intMatrixToReal2 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (map_mem2 (intMatrixToReal2 v) Y * Z).trace = (Y * map_mem2 (intMatrixToReal2 v) Z).trace) ∧ _ := q D v p
  have m := hm (hcLe2 τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := symplectic_of_mem_realSpan h.1.2.1 a1
    rw [IsInfinitesimallySymplectic, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (mem_real_span_iff_rho_add_central hB)).1
  have k : ∀ Z ∈ project2 𝔷, (A * Z).trace = 0 := fun Z hDataZ => trace_mul_zero_of_mem_realSpan (fun B hB => by
    rw [trace_mul_comm]
    refine trace_mul_zero_of_mem_realSpan (fun C hC => ?_) a1
    rw [← toR_mul7, trace_to_real2, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((hProdNonneg24 g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← trace_commutator_mul2, hc a ha B hB, sub_self, zero_mul, trace_zero]) hDataZ
  have := q0 _ (sub_mem (cartanForm_map_one (hcLe2 τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z hDataZ => by
    rw [sub_mul, trace_sub, theta_structure_properties, complement_mul_add Z hDataZ, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z hDataZ, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem hEstimate13 (h1 : coefficientNorm2) (h2 : GramDeterminantBounds) (h3 : hCoordBounds) (h4 : LocalUniformization) (h5 : SpecialLieStructure) (hIntBound3 : SubvarietyBasicProperties) (hProdNonneg24 : MinimalLieDomainProperties) (h12 : LieDomainTransportByIsomorphism)
    (exists_lower_bound_of_four_places : placesFour) (hFrame7 : TraceBoundedConjugatesInSet) (smul_of_isIntegral : QuadraticProjectionBound) (d1 : ThetaStandardAndRational) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties) (hGLe4 : FactorNormBound) (ta : CentralizerConjugationBound) (tb : ProjectionFiberUnique) : hBetaLe5 :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := lieCenter (g := g) h1 h3 h4 d1 dvd_of_hat_eq_zero hGLe4 hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨hBoundLeft, H2⟩ := smul_of_isIntegral g c hc
  obtain ⟨c', hc', w⟩ := exists_lower_bound_of_four_places g c hc
  obtain ⟨transferConst, hTransfer⟩ := hFrame7 (SymplecticIndex g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 hBoundLeft) (max transferConst 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ (SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × SymplecticIndex g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, hSBound⟩ := count2 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : CoordinateFamily g) =>
    ∃ 𝔩, TorsionMatrixCompatibility 𝔩 p ∧ IsCellProjection 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      RationalSlTwoFrame 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • hcLe2 p - map_mem2 (intMatrixToReal2 (of fun i j => d (some (.inl (i, j))))) (hcLe2 τ) ∈ project2 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, hPSpec, hResidueMem, hQSpec⟩ ⟨liePrime, cartanForm_map_one, complement_mul_add, theta_structure_properties, -, hQAux⟩
    obtain rfl := le_antisymm (le_of_same_projection h3 h5 p1 cartanForm_map_one p2 complement_mul_add) (le_of_same_projection h3 h5 cartanForm_map_one p1 complement_mul_add p2)
    refine tb g 𝔩 _ q p cartanForm_map_one ⟨p1.1, ((project2 𝔩).smul_mem_iff hResidueMem).1 ?_⟩ theta_structure_properties hPSpec
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem hQSpec hQAux)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have hXNonneg11 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hYNonneg : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, hOneLeZ2, hDetNe22, hZSpec, hZAux, hDSpec⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, hvEq⟩ := ((h5 g 𝔷 τ hOneLeZ2).2.2.2.1 D).1 hZAux
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, powAct⟩ := a1 𝔫
  obtain ⟨-, a3, hMulLeftLe⟩ := a2 _ _ powAct
  have n' := (hMulLeftLe τ' hw.1).1 ((hIntBound3 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', b1, b2⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := frame_conj_action_transport h2 powAct hw.1 p
  refine hSBound (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, b2⟩, p', by simpa using hZAux.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := hDSpec.trans (pow_le_pow_right₀ x1 a.le_succ)
    have hSelfLePow := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans hSelfLePow)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 hOneLeZ2 hDetNe22 hw r' hvEq j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← kronecker_action_eq_mul_transpose, ← tensorAction_mul2, tensor_action_single_apply] at this
    · exact fin (b1 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ hXNonneg11 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := symplectic_of_mem_realSpan n'.2.1 (mem_real_span_iff_rho_add_central p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_intCast2] at s s'
      have e : (intMatrixToReal2 (γ.1 * t * γ⁻¹.1))ᵀ * extendModuli (act2 γ.1 τ') =
          -(extendModuli (act2 γ.1 τ') * intMatrixToReal2 (γ.1 * t * γ⁻¹.1)) := by
        rw [extendModuli]
        linear_combination (norm := noncomm_ring) -(s * hcLe2 (act2 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (hTransfer _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans hSelfLePow))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (extendModuli _), nonsing_inv_mul_cancel_left _ _ u,
          ← intMatrixToReal_mul3, trace_neg, ← toR_intCast2, trace_to_real2, intToRat_trace, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, inv_mul2, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, inv_mul2, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (extendModuli _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - map_mem2 (intMatrixToReal2 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [intMatrixToReal_mul3, tensorAction_mul2, show intMatrixToReal2 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (intMatrixToReal2 γ.1)
      (intMatrixToReal2 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, kronecker_action_eq_mul_transpose, transpose_transpose,
      periodComplexStructure_action h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine conj_mem_of_conjugate powAct ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (agreeOff h1 h5 hProdNonneg24 h hOneLeZ2 hDetNe22 hZSpec hvEq)

theorem kernel_level_poly_bound (h4 : LocalUniformization) (hIntBound3 : SubvarietyBasicProperties) (blockLie : BlockLieProducts) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties) (hGLe4 : FactorNormBound) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, IsReduced3 c τ₁ → TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ partner τ → τ₁ ∈ lieLocus 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
      KernelTestBounds τ₁ N₁ → ∃ N, KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := hGLe4 g c hc
  obtain ⟨b, Z⟩ := dvd_of_hat_eq_zero (SymplecticIndex g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((hIntBound3 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : IsAdmissibleExtension 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [IsInfinitesimallySymplectic, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (hcLe2 τ₁) (hcLe2 τ) ▸ sub_mem
      (lie_image_span_mono (liePrime := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((realSpan_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (lie_image_span_mono (liePrime := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have hXNonneg11 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hN1Nonneg : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x := by linarith
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have hPowNonneg := fun a => pow_nonneg (zero_le_one.trans x1) a
  have hSmallPow : ∀ {U : Set (MatrixFamily g ℚ)} {y : ℝ} {e a a' : ℕ}, ThetaMatrixArithmetic.Small2 U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → ThetaMatrixArithmetic.Small2 U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => hSmallPow (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) hXNonneg11
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := hSmallPow ((H 𝔨 τ₁ ((blockLie g τ₁).2.1 𝔨 a1).1).1 N₁ r d') hN1Nonneg
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have mulVec_eq_zero_of_det_ne_zero := hSmallPow ((Z _ (hPowNonneg _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (hPowNonneg _)
    (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have exists_lower_bound_of_four_places := hSmallPow ((Z _ (hPowNonneg _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert mulVec_eq_zero_of_det_ne_zero using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (hPowNonneg _) (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, b1, b2⟩ := (H 𝔥 τ ((blockLie g τ).2.1 𝔥 ad).1).2 _ (hPowNonneg _)
    ((Z _ (hPowNonneg _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) exists_lower_bound_of_four_places).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, b1⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (hcLe2 τ₁) (hcLe2 τ) ▸ add_mem
      (lie_image_span_mono hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ b2.trans (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg _) le_rfl κ)

theorem both_finiteness_of_orthogonality (gatherAt : AdaptedPolynomialBasis) (h2 : GramDeterminantBounds) (h4 : LocalUniformization) (hIntBound3 : SubvarietyBasicProperties) (blockLie : BlockLieProducts) (h12 : LieDomainTransportByIsomorphism) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties) (hComp11 : hTwoLeShift)
    (hGLe4 : FactorNormBound) : relationAxioms := fun g => by
  obtain ⟨c, hc, R⟩ := gatherAt g
  obtain ⟨κ, H⟩ := kernel_level_poly_bound (g := g) h4 hIntBound3 blockLie dvd_of_hat_eq_zero hGLe4 hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, powAct⟩ := a1 𝔫
  obtain ⟨-, a3, hMulLeftLe⟩ := a2 _ _ powAct
  obtain ⟨hTauSpec, -, -, hTauAux, -⟩ := hMulLeftLe τ n.1
  have u : IsUnit (intToRat γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, b1, b2⟩ := H 𝔩 _ _ X N₁ r (hTauSpec n) (fun A hA => by
    have e : intToRat γ.1 * ((intToRat γ.1)⁻¹ * (A * intToRat γ.1)) * (intToRat γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((powAct _).2 (e.symm ▸ hA)))) (hTauAux.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((hComp11 g γ τ₁).1 N₁ x)
  have := (hComp11 g γ⁻¹ _).1 N b1
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← rat_matrix_mul, inv_mul2, rat_matrix_one,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, b2⟩

end Siegel2.ThetaAndLieBounds.T
