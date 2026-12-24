/- Reading edition
Shows positive definite trace conjugates vanish only at zero, finds trace minimizers of
the Hodge metric on orbits, and combines structural hypotheses to prove points sharing a
frame coincide.
-/

import P.Siegel.M.MatrixCastAndRealSpan

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_point_of_complex_structure {Q : MatrixFamily g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ siegelProof g, hcLe2 τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have k1_2 := mul_nonsing_inv c u
  have k2 := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * k1_2 - c⁻¹ * h2 * c⁻¹ - k2 * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * k2
  · linear_combination (norm := noncomm_ring) (-e) * k2 * (e * c⁻¹) - h1 * c⁻¹ - b * k1_2
  · linear_combination (norm := noncomm_ring) d * k1_2 - h2 * c⁻¹

theorem abs_entry_le_trace_of_posSemidef {Q : MatrixFamily g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem eq_zero_of_trace_conj_posDef_eq_zero {Q Y : MatrixFamily g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem exists_hodge_trace_minimizer (h1 : coefficientNorm2) (𝔫 : Lie g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    ∃ τ₁ ∈ lieLocus 𝔫 τ, ∀ τ' ∈ lieLocus 𝔫 τ, (extendModuli τ₁).trace ≤ (extendModuli τ').trace := by
  let K : Set (MatrixFamily g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - hcLe2 τ ∈ project2 𝔫 ∧ Q.trace ≤ (extendModuli τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(extendModuli τ).trace) (b := (extendModuli τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((project2 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - hcLe2 τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((abs_entry_le_trace_of_posSemidef (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ lieLocus 𝔫 τ, (extendModuli τ').trace ≤ (extendModuli τ).trace → extendModuli τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [J_mul_hodgeMetric, ((h1 g).1 τ' h.1).1], by rw [J_mul_hodgeMetric]; exact h.2, h'⟩
  obtain ⟨Q, hQ, hTraceMin⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := exists_point_of_complex_structure (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show extendModuli τ₁ = Q by simp [extendModuli, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => hTraceMin (hm τ' h' h)) hQ.2.2.2.trans

theorem trace_nonneg_of_trace_minimal (h1 : coefficientNorm2) (h6 : SiegelCoordinateChart) (h7 : TangentSymplecticCorrespondence) (hTwoLeCube : MemSubvarietyIffCoordInSlice) {𝔫 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔫 τ)
    (hm : ∀ τ' ∈ lieLocus 𝔫 τ, (extendModuli τ).trace ≤ (extendModuli τ').trace) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔫)
    (ha : hcLe2 τ * Y + Y * hcLe2 τ = 0) : 0 ≤ (J (Fin g) ℝ * (hcLe2 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, hTauSpec⟩ := h6 g τ h.1
  obtain ⟨-, hExistsS, hTauCondition, hTauAux⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := hExistsS Y ha (symplectic_of_mem_realSpan h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ additional_joint_input_proof τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp hTauSpec fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have hLimitLower := ge_of_tendsto (((by fun_prop : Continuous fun A : MatrixFamily g ℝ =>
    (J (Fin g) ℝ * (hcLe2 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr hrZeroCond
    have d1 := hm _ ((hTwoLeCube g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((hTauAux 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (hTauCondition _ hr).1
    rw [show realSliceMatrix τ ((r : ℂ) • s) = r • Y by
      rw [← s2, realSliceMatrix, realSliceMatrix, residue_partition_sum_mem, residue_partition_sum_mem, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [extendModuli, Function.comp_apply] at d1 ⊢
    generalize hcLe2 (sliceToPoint τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = hcLe2 τ - r • (hcLe2 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) hrZeroCond)
  rw [mul_add, trace_add] at hLimitLower
  linarith

theorem zilber_pink_main (h1 : coefficientNorm2) (h3 : hCoordBounds) (h5 : SpecialLieStructure) (h6 : SiegelCoordinateChart) (h7 : TangentSymplecticCorrespondence) (hTwoLeCube : MemSubvarietyIffCoordInSlice) (hIntBound3 : SubvarietyBasicProperties) : HeightSizeComparisons :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, hTauWitness⟩ := exists_hodge_trace_minimizer h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (hIntBound3 g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at hTauWitness
  obtain ⟨hTauProp2, -, hStep53, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have k1_2 : ∀ Z ∈ project2 𝔫, (toR (intToRat t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z hDataZ => by
    have := trace_mul_zero_of_mem_realSpan (Z := toR _) (fun A hA => by rw [← toR_mul7, trace_to_real2, H A hA, Rat.cast_zero]) hDataZ
    rw [toR_sub3, toR_smul, intToRat_J, toR_J, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have hCommAnticommutes : ∀ B, hcLe2 τ₁ * (hcLe2 τ₁ * B - B * hcLe2 τ₁) + (hcLe2 τ₁ * B - B * hcLe2 τ₁) * hcLe2 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) hTauProp2 * B - B * hTauProp2
  have k2 : ∀ Y ∈ project2 𝔫, hcLe2 τ₁ * Y + Y * hcLe2 τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : hcLe2 τ₁ * (hcLe2 τ₁ * Y - Y * hcLe2 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) hTauProp2 * (Y + Y) - hcLe2 τ₁ * ha
    have c1 := trace_nonneg_of_trace_minimal h1 h6 h7 hTwoLeCube n1 hTauWitness (commutator_mem5 n1 hY) (hCommAnticommutes Y)
    have c2 := trace_nonneg_of_trace_minimal h1 h6 h7 hTwoLeCube n1 hTauWitness (neg_mem (commutator_mem5 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, hCommAnticommutes, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have hLower8 := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (commutator_mem5 n1 (mem_real_span_iff_rho_add_central ht)))
    fun Z hDataZ => by rw [trace_commutator_mul2, k1_2 _ (commutator_mem5 n1 hDataZ), k2 _ (commutator_mem5 n1 hDataZ) (hCommAnticommutes Z), mul_zero]
  replace hc := congrArg toR hc
  rw [toR_mul7, toR_mul7] at hc
  have hY := commutator_mem5 n1 (mem_real_span_iff_rho_add_central hA)
  have ha := hCommAnticommutes (toR A)
  have hCommIdentity : toR (intToRat t) * (hcLe2 τ₁ * toR A - toR A * hcLe2 τ₁) -
      (hcLe2 τ₁ * toR A - toR A * hcLe2 τ₁) * toR (intToRat t) = 0 := by
    linear_combination (norm := noncomm_ring) hLower8 * toR A - toR A * hLower8 - hcLe2 τ₁ * hc + hc * hcLe2 τ₁
  rw [← sub_eq_zero]
  generalize hcLe2 τ₁ * toR A - toR A * hcLe2 τ₁ = Y at hY ha hCommIdentity
  have hYConsequence := k1_2 _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (commutator_mem5 n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := symplectic_of_mem_realSpan n1.2.1 hY
  rw [← trace_commutator_mul2, hCommIdentity, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (hcLe2 τ₁ * Y - Y * hcLe2 τ₁) -
      (hcLe2 τ₁ * Y - Y * hcLe2 τ₁) * Y) = 4 • (Yᵀ * extendModuli τ₁ * Y) by
    rw [extendModuli]
    linear_combination (norm := noncomm_ring) 4 • (s * (hcLe2 τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at hYConsequence
  exact eq_zero_of_trace_conj_posDef_eq_zero hStep53 (by simpa [hX.ne'] using hYConsequence)

theorem unique_point_of_shared_frame (h1 : coefficientNorm2) (hAux42 : hCoordBounds) (h4 : LocalUniformization) (hAuxInput8 : SubvarietyBasicProperties) (hFinalInput7 : BlockLieProducts) : ProjectionFiberUnique :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (h4 g).2.2.2.1 {intToRat t}
  obtain ⟨hTauProp2, -, hFirstTauCondition, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨hStep53, -, hSecondTauCondition, -⟩ := (h1 g).1 τ₂ hw.1
  have k := commute_of_mem_realSpan (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((hOneLeZ2 A).1 hA.2 _ rfl)) ((realSpan_inf h4 𝔫 𝔷).ge
    ⟨hw.2, (dvd_of_hat_eq_zero _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((hFirstTauCondition.add hSecondTauCondition).isUnit.mul_left_cancel ?_)
  rw [extendModuli, extendModuli]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (hTauProp2 - hStep53 - k)

theorem all_statements_of_orthogonal_to_both (h1 : coefficientNorm2) (h4 : LocalUniformization) (hProdNonneg24 : MinimalLieDomainProperties) : StepDescentProperty := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (h4 g).2.2.2.1 {intToRat t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (hcLe2 τ₁) (hcLe2 τ) ▸ add_mem (lie_image_span_mono hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((hProdNonneg24 g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have k1_2 := (hm.trans e.ge).trans (k 𝔷 ((dvd_of_hat_eq_zero _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have k2 := commute_of_mem_realSpan (fun A hA => p.2 A hA ((hOneLeZ2 A).1 (k1_2 hA) _ rfl)) hY.1
  have hLower8 : hcLe2 τ₁ * Y + Y * hcLe2 τ₁ = 0 := hY.2
  have hTauProp2 := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) hTauProp2 * (Y + Y) - hcLe2 τ₁ * (k2 + hLower8)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end Siegel2.ThetaAndLieBounds.T
