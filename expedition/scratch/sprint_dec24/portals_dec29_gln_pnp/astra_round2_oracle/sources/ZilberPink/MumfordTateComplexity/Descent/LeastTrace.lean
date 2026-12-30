import ZilberPink.MumfordTateComplexity.Descent.RealSpans

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem surj {Q : Mat g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ siegel g, cx τ = J (Fin g) ℝ * Q := by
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
  have k1 := mul_nonsing_inv c u
  have k2 := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * k1 - c⁻¹ * h2 * c⁻¹ - k2 * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * k2
  · linear_combination (norm := noncomm_ring) (-e) * k2 * (e * c⁻¹) - h1 * c⁻¹ - b * k1
  · linear_combination (norm := noncomm_ring) d * k1 - h2 * c⁻¹

theorem ent_le {Q : Mat g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem eq_zero_of_trace_posDef_conj_eq_zero {Q Y : Mat g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem exmin (h1 : L1) (𝔫 : Lie g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    ∃ τ₁ ∈ ws 𝔫 τ, ∀ τ' ∈ ws 𝔫 τ, (qf τ₁).trace ≤ (qf τ').trace := by
  let K : Set (Mat g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - cx τ ∈ rs 𝔫 ∧ Q.trace ≤ (qf τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(qf τ).trace) (b := (qf τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((rs 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - cx τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((ent_le (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ ws 𝔫 τ, (qf τ').trace ≤ (qf τ).trace → qf τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [J_mul_qf_eq_cx, ((h1 g).1 τ' h.1).1], by rw [J_mul_qf_eq_cx]; exact h.2, h'⟩
  obtain ⟨Q, hQ, hmin⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := surj (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show qf τ₁ = Q by simp [qf, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => hmin (hm τ' h' h)) hQ.2.2.2.trans

theorem crit (h1 : L1) (h6 : L6) (h7 : L7) (h8 : L8) {𝔫 : Lie g} {τ : Pt g} (h : Nor 𝔫 τ)
    (hm : ∀ τ' ∈ ws 𝔫 τ, (qf τ).trace ≤ (qf τ').trace) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔫)
    (ha : cx τ * Y + Y * cx τ = 0) : 0 ≤ (J (Fin g) ℝ * (cx τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, a4⟩ := h6 g τ h.1
  obtain ⟨-, b1, b2, b3⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := b1 Y ha (isSp_of_mem_realSpan₂ h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ disc τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp a4 fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have c3 := ge_of_tendsto (((by fun_prop : Continuous fun A : Mat g ℝ =>
    (J (Fin g) ℝ * (cx τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr r0
    have d1 := hm _ ((h8 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((b3 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (b2 _ hr).1
    rw [show sliceRealPart τ ((r : ℂ) • s) = r • Y by
      rw [← s2, sliceRealPart, sliceRealPart, xi, xi, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [qf, Function.comp_apply] at d1 ⊢
    generalize cx (siegelChartInverse τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = cx τ - r • (cx τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) r0)
  rw [mul_add, trace_add] at c3
  linarith

theorem t1 (h1 : L1) (h3 : L3) (h5 : L5) (h6 : L6) (h7 : L7) (h8 : L8) (h9 : L9) : T1 :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, m2⟩ := exmin h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (h9 g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at m2
  obtain ⟨j1, -, j3, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have k1 : ∀ Z ∈ rs 𝔫, (toR (toQ t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z hZ => by
    have := trace_mul_eq_zero_of_mem_rs (Z := toR _) (fun A hA => by rw [← toR_mul, trace_toR₂, H A hA, Rat.cast_zero]) hZ
    rw [toR_sub, toR_smul, toQ_J, toR_J, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have an : ∀ B, cx τ₁ * (cx τ₁ * B - B * cx τ₁) + (cx τ₁ * B - B * cx τ₁) * cx τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) j1 * B - B * j1
  have k2 : ∀ Y ∈ rs 𝔫, cx τ₁ * Y + Y * cx τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : cx τ₁ * (cx τ₁ * Y - Y * cx τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) j1 * (Y + Y) - cx τ₁ * ha
    have c1 := crit h1 h6 h7 h8 n1 m2 (commutator_mem_realSpan n1 hY) (an Y)
    have c2 := crit h1 h6 h7 h8 n1 m2 (neg_mem (commutator_mem_realSpan n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, an, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have k3 := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (commutator_mem_realSpan n1 (toR_mem_rs₃ ht)))
    fun Z hZ => by rw [trace_bracket_mul_eq_trace_mul_bracket, k1 _ (commutator_mem_realSpan n1 hZ), k2 _ (commutator_mem_realSpan n1 hZ) (an Z), mul_zero]
  replace hc := congrArg toR hc
  rw [toR_mul, toR_mul] at hc
  have hY := commutator_mem_realSpan n1 (toR_mem_rs₃ hA)
  have ha := an (toR A)
  have k4 : toR (toQ t) * (cx τ₁ * toR A - toR A * cx τ₁) -
      (cx τ₁ * toR A - toR A * cx τ₁) * toR (toQ t) = 0 := by
    linear_combination (norm := noncomm_ring) k3 * toR A - toR A * k3 - cx τ₁ * hc + hc * cx τ₁
  rw [← sub_eq_zero]
  generalize cx τ₁ * toR A - toR A * cx τ₁ = Y at hY ha k4
  have k5 := k1 _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (commutator_mem_realSpan n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := isSp_of_mem_realSpan₂ n1.2.1 hY
  rw [← trace_bracket_mul_eq_trace_mul_bracket, k4, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (cx τ₁ * Y - Y * cx τ₁) -
      (cx τ₁ * Y - Y * cx τ₁) * Y) = 4 • (Yᵀ * qf τ₁ * Y) by
    rw [qf]
    linear_combination (norm := noncomm_ring) 4 • (s * (cx τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at k5
  exact eq_zero_of_trace_posDef_conj_eq_zero j3 (by simpa [hX.ne'] using k5)

theorem t3b (h1 : L1) (_h3 : L3) (h4 : L4) (_h9 : L9) (_h11 : SpecialDomainsAdmissible) : T3b :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, z1, z2⟩ := (h4 g).2.2.2.1 {toQ t}
  obtain ⟨j1, -, j2, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨j3, -, j4, -⟩ := (h1 g).1 τ₂ hw.1
  have k := commute_of_mem_rs (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((z1 A).1 hA.2 _ rfl)) ((realSpan_inf₃ h4 𝔫 𝔷).ge
    ⟨hw.2, (z2 _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((j2.add j4).isUnit.mul_left_cancel ?_)
  rw [qf, qf]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (j1 - j3 - k)

theorem t5 (h1 : L1) (h4 : L4) (h10 : TightHullExists) : T5 := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, z1, z2⟩ := (h4 g).2.2.2.1 {toQ t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (cx τ₁) (cx τ) ▸ add_mem (realSpan_mono₄ hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((h10 g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have k1 := (hm.trans e.ge).trans (k 𝔷 ((z2 _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have k2 := commute_of_mem_rs (fun A hA => p.2 A hA ((z1 A).1 (k1 hA) _ rfl)) hY.1
  have k3 : cx τ₁ * Y + Y * cx τ₁ = 0 := hY.2
  have j1 := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) j1 * (Y + Y) - cx τ₁ * (k2 + k3)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end SiegelZilberPink.MumfordTateComplexityBound.T
