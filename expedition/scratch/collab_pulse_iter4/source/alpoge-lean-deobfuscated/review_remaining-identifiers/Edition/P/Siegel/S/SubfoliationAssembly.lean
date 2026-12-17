/- Reading edition
Shows elements commuting with the Hodge matrix commute with the partner algebra, and
combines Lie domain hypotheses to derive destabilizing subfoliation statements and a later
assembled consequence.
-/

import P.Siegel.L.LieCentralizerBoundsAndConjugation

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem target_matches (h1 : coefficientNorm2) (h5 : SpecialLieStructure) (hIntBound3 : SubvarietyBasicProperties) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : TorsionMatrixCompatibility 𝔩 τ) (n' : TorsionMatrixCompatibility 𝔫 τ)
    (hw : lieLocus 𝔩 τ = lieLocus 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, hcLe2 τ * toR (A - B) = toR (A - B) * hcLe2 τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := exists_int_multiple A
  obtain ⟨B, b1, b2⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have hSmulMem : ((N : ℚ) * m)⁻¹ • intToRat B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ b1
  have hFirstCond := ((h1 g).1 τ n.1).1
  refine ⟨_, hSmulMem, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((hIntBound3 g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨commutator_mem5 n' (mem_real_span_iff_rho_add_central (sub_mem hA (h hSmulMem))), ?_⟩)) fun Z hZ => ?_)).symm⟩
  · generalize toR _ = C
    change hcLe2 τ * (hcLe2 τ * C - C * hcLe2 τ) + (hcLe2 τ * C - C * hcLe2 τ) * hcLe2 τ = 0
    linear_combination (norm := noncomm_ring) hFirstCond * C - C * hFirstCond
  · rw [trace_commutator_mul2]
    refine trace_mul_zero_of_mem_realSpan (fun Y hY => ?_) (commutator_mem5 n hZ)
    rw [← toR_mul7, trace_to_real2, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, b2 Y hY]

theorem commute_of_hodge_commute (h4 : LocalUniformization) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {C A} (hC : hcLe2 τ * toR C = toR C * hcLe2 τ)
    (hA : A ∈ partner τ) : A * C = C * A := by
  obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (h4 g).2.2.2.1 {C}
  exact (hOneLeZ2 A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((dvd_of_hat_eq_zero _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem hDoubleG (h1 : coefficientNorm2) (hEstimates7 : hCoordBounds) (h4 : LocalUniformization) (h5 : SpecialLieStructure) (hIntBound3 : SubvarietyBasicProperties) (hProdNonneg24 : MinimalLieDomainProperties) (blockLie : BlockLieProducts) : PeriodMatrixStructure :=
    fun g τ hτ => by
  obtain ⟨m1, hTauSpec⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((blockLie g τ).2.1 _ m1).1
  have hFirstCond := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (partner τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((hProdNonneg24 g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => target_matches h1 h5 hIntBound3 h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, hFinMod, hFinMod, show project2 𝔥 ⊓ anticommutingSubmodule τ = project2 (partner τ) ⊓ anticommutingSubmodule τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (lie_image_span_mono (hTauSpec 𝔥 a1.2.2)))]
    have k : hcLe2 τ * Y - Y * hcLe2 τ ∈ project2 (partner τ) := realSpan_le_iff (P := (project2 (partner τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => realSpan_le_iff (P := (project2 (partner τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := mem_real_span_iff_rho_add_central (a2 A hA B hB)
          rwa [toR_sub3, toR_mul7, toR_mul7] at this) hY.1) a1.2.2
    have ha : hcLe2 τ * Y + Y * hcLe2 τ = 0 := hY.2
    have := commutator_mem5 n k
    rw [show hcLe2 τ * (hcLe2 τ * Y - Y * hcLe2 τ) - (hcLe2 τ * Y - Y * hcLe2 τ) * hcLe2 τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (hFirstCond * Y) + Y * hFirstCond - 2 • (hcLe2 τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((project2 _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, hLowerBound, hMidSpec, hLastSpec⟩ := (hProdNonneg24 g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ hLowerBound
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, b1, b2⟩ := target_matches h1 h5 hIntBound3 l1 hLowerBound.1 n' hMidSpec hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) commute_of_hodge_commute h4 hτ b2 (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (hLastSpec hA) B b1

theorem hDoubleBound (h4 : LocalUniformization) (blockLie : BlockLieProducts) (d1 : ThetaStandardAndRational) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties) (hGLe4 : FactorNormBound) (hDoubleG : PeriodMatrixStructure) : TorsionLevelPolynomialBound := fun g c hc => by
  obtain ⟨κ, H⟩ := hGLe4 g c hc
  obtain ⟨b, Z⟩ := dvd_of_hat_eq_zero (SymplecticIndex g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, hFourth, hFifth⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX hrBound => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := hFourth (intStep (partner τ))
  obtain ⟨𝔷, hOneLeZ2, -⟩ := hFourth (intStep 𝔢)
  obtain ⟨m1, -⟩ := hFifth τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ hcLe2 τ * toR A = toR A * hcLe2 τ := fun A => (e1 A).trans
    ⟨fun h => (commute_of_mem_realSpan (fun B hB => by rw [← toR_mul7, h B hB, toR_mul7]) m1.2.2).symm,
      fun h B hB => (commute_of_hodge_commute h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (hOneLeZ2 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : IsAdmissibleExtension 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), lie_image_span_mono (liePrime := 𝔥) (fun A hA => by
      obtain ⟨B, b1, b2⟩ := (hDoubleG g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 b1)
      exact Submodule.mem_sup.2 ⟨B, b1, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 b2, (hOneLeZ2 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have hXNonneg := N.cast_nonneg.trans hX
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have hPowNonneg := fun a => pow_nonneg (zero_le_one.trans x1) a
  have hUBound : ∀ {U : Set (MatrixFamily g ℚ)} {y : ℝ} {a a' : ℕ}, ThetaMatrixArithmetic.Small2 U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → ThetaMatrixArithmetic.Small2 U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace hrBound : ThetaMatrixArithmetic.Small2 (intStep 𝔢) X := by
    convert hrBound using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -hcLe2 τ * toR A = toR A * -hcLe2 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : ThetaMatrixArithmetic.Small2 (intStep 𝔷) ((X + 2) ^ b) := by
    convert ((Z X hXNonneg).2.2 𝔢.toSubmodule ⊥ hrBound fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (hOneLeZ2 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : ThetaMatrixArithmetic.Small2 (intStep 𝔰) ((X + 2) ^ b) := by
    convert (Z X hXNonneg).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * intToRat _ + intToRat _ * A = 0
    rw [← zero_sub, intToRat_sub, intToRat_J, show intToRat (0 : MatrixFamily g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsInfinitesimallySymplectic]
  have hWeightBound := hUBound ((Z _ (hPowNonneg _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (hUBound (a := 1) hrBound hXNonneg (by linarith)
    (Nat.le_add_left 1 b)) (hUBound t1 (hPowNonneg _) le_rfl b.le_succ)).2.1 (by positivity) (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg _) le_rfl b)
    (Nat.le_add_right _ b)
  have zilber_pink_of_orthogonal_to_both := hUBound ((Z _ (hPowNonneg _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (hUBound t2 (hPowNonneg _) le_rfl
    (Nat.le_add_left b _)) hWeightBound).2.1 (by positivity) (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', b1, b2⟩ := (H 𝔥 τ ((blockLie g τ).2.1 𝔥 ad).1).2 _ (hPowNonneg _) ((Z _ (hPowNonneg _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (hUBound ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) zilber_pink_of_orthogonal_to_both).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, b1⟩, b2.trans (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg _) le_rfl κ)⟩

theorem shift (d1 : ThetaStandardAndRational) {M : ℕ} (hM : 0 < M) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (a : SymplecticIndex g → ℤ) :
    ∃ (c : LayeredIndex g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (exceptionRateNNReal τ fun i => (a i : ℚ) / M) = ζ * thetaConstantAtLevel M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hMPos : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : LayeredIndex g M) (m : SymplecticIndex g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ hMPos.ne')).2 (Int.emod_lt_of_pos _ hMPos)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hMPos.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ThetaMatrixArithmetic.logDeriv2 (-J (Fin g) ℤ) (ThetaMatrixArithmetic.augmentedCoords m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [ThetaMatrixArithmetic.logDeriv2, ThetaMatrixArithmetic.augmentedCoords, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : ThetaMatrixArithmetic.hIdem4 (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [ThetaMatrixArithmetic.hIdem4, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : ThetaMatrixArithmetic.twistedTranslate (-J (Fin g) ℤ) (ThetaMatrixArithmetic.augmentedCoords m) (realOrder τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      ThetaMatrixArithmetic.hIdem4 (z / M / 2) * thetaConstantAtLevel M τ c := by
    rw [ThetaMatrixArithmetic.twistedTranslate, hz, thetaConstantAtLevel, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [ThetaMatrixArithmetic.augmentedCoords, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.remaining_condition m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem zilber_pink_of_orthogonal_to_both (h2 : GramDeterminantBounds) (d1 : ThetaStandardAndRational) (f1 : ThetaMatrixArithmetic.pairedRowProduct) : ValuationMatrixBounds := fun g M c 𝒯 b hM => by
  classical
  have hMPos2 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (LayeredIndex g M → LayeredIndex g M)) ×ˢ
    Fintype.piFinset fun _ : LayeredIndex g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, hChoiceSpec⟩ := f1 k (LayeredIndex g M × LayeredIndex g M) (fun p => valueRatio M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * thetaConstantAtLevel M w.2 (w.1.1 p.2) / (w.1.2 p.1 * thetaConstantAtLevel M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, hKappa, v⟩ := m.val
      obtain ⟨π, ζ, hOneLeZ2, -, dvd_of_hat_eq_zero⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := dvd_of_hat_eq_zero τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff hMPos2.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 scaled_C_zero_add_beta_le_C_zero_aux using fun c : LayeredIndex g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (thetaConstantAtLevel M τ c) = κ / s * (ξ c / ζ (f c) * thetaConstantAtLevel M (act2 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using hOneLeZ2 (f c)
        rw [scaled_C_zero_add_beta_le_C_zero_aux] at this
        rw [s2, show σ (thetaConstantAtLevel M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), act2 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset hMPos2 _).2 (by rw [div_pow, x1, hOneLeZ2, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [valueRatio, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero hKappa s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => hChoiceSpec (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end Siegel2.ThetaAndLieBounds.T
