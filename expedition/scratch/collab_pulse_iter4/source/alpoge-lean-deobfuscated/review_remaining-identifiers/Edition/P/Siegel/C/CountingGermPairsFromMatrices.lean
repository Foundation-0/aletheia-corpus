/- Reading edition
Bounds vector norms through injective integer matrices and combines these estimates with
polynomial bounds from logarithmic descent to show large point sets contain a related pair
of germs.
-/

import P.Siegel.D.DefinableLinearCoordinateChange

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Siegel2.Count2.FiniteCoords

noncomputable section

open Filter Topology Matrix ModularFiniteness.F ModularFiniteness.PointCountReduction Siegel2.Count2.LatticeCoordinateRescaling

theorem norm_mulVec_le_entry_bound {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def hProdEq4 {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem ratioScalar_eq_mulVec {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : ratio_scalar_descends A s = hProdEq4 A *ᵥ s := rfl

theorem norm_le_of_injective_int_matrix {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, ratio_scalar_descends G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖ratio_scalar_descends G E‖ := by
  classical
  let gramFactor : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have hGramDetNeZero : (gramFactorᵀ * gramFactor).det ≠ 0 := by
    intro h0
    obtain ⟨v, hVNeZero, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (gramFactor *ᵥ v) ⬝ᵥ (gramFactor *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply hVNeZero
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (hProdEq4 G)ᵀ * hProdEq4 G with hH
  have hDetCast : H.det = (((gramFactorᵀ * gramFactor).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, hProdEq4, gramFactor, Matrix.mul_apply]
  have hOneLeDetNorm : 1 ≤ ‖H.det‖ := by
    rw [hDetCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hGramDetNeZero
  have hEntryNormLeX : ∀ k i, ‖hProdEq4 G k i‖ ≤ x := fun k i => by
    simpa [hProdEq4, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have hHEntryNormLeY : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, hProdEq4 G k i * hProdEq4 G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖hProdEq4 G k i * hProdEq4 G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (hEntryNormLeX k i) (hEntryNormLeX k j) (norm_nonneg _) (by linarith)
      _ = Fintype.card κ * x ^ 2 := by simp [sq]
      _ ≤ y := by nlinarith
  have hadj : ∀ i j, ‖H.adjugate i j‖ ≤ ℓ.factorial * y ^ ℓ := by
    intro i j
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (A := H.updateRow j (Pi.single i 1))
      (abv := NormedField.toAbsoluteValue ℂ) (x := y) (fun a b => by
        show ‖H.updateRow j (Pi.single i 1) a b‖ ≤ y
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simpa using hy1
          · simp only [norm_zero]
            linarith
        · exact hHEntryNormLeY a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((hProdEq4 G)ᵀ *ᵥ ratio_scalar_descends G E) := by
    rw [ratioScalar_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have b1 := norm_mulVec_le_entry_bound H.adjugate _ (by positivity) hadj ((hProdEq4 G)ᵀ *ᵥ ratio_scalar_descends G E)
  have b2 := norm_mulVec_le_entry_bound (hProdEq4 G)ᵀ x (by linarith) (fun i k => hEntryNormLeX k i) (ratio_scalar_descends G E)
  rw [← e, norm_smul, Fintype.card_fin] at b1
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) hOneLeDetNorm
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖ratio_scalar_descends G E‖) :=
        b1.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem exists_polynomial_lower_bound (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, ratio_scalar_descends A (ratMatrixLinearMap κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖ratio_scalar_descends A (ratMatrixLinearMap κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have hCastBNeZero : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hk' : ∀ j i, (k (j, i) : ℂ) = ((b : ℤ) : ℂ) * (κ' j i : ℂ) := by
    intro j i
    have := hk (j, i)
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    exact_mod_cast this
  set s : ℝ := 1 + ∑ p, |(k p : ℝ)| with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ∑ p, |(k p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * s ^ (2 * ℓ + 1) *
    ‖((b : ℤ) : ℂ)‖, 2 * ℓ + 1, by positivity, fun A T hT hA hinj E => ?_⟩
  let G : κ → Fin ℓ → ℤ := fun a i => ∑ j, A a j * k (j, i)
  have hG : ∀ E, ratio_scalar_descends G E = ((b : ℤ) : ℂ) • ratio_scalar_descends A (ratMatrixLinearMap κ' E) := by
    intro E
    funext a
    simp only [ratio_scalar_descends, G, rational_linear_map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := norm_le_of_injective_int_matrix G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
    intro a i
    simp only [G, Int.cast_sum, Int.cast_mul]
    calc |∑ j, (A a j : ℝ) * (k (j, i) : ℝ)| ≤ ∑ j, |(A a j : ℝ) * (k (j, i) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (∑ i', |(k (j, i') : ℝ)|) * T := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun i' => |(k (j, i') : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hA a j) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ p, |(k p : ℝ)|) * T := by rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ s * T := by nlinarith) (fun E hE => hinj E (by
    rw [hG] at hE
    exact (smul_eq_zero.1 hE).resolve_left hCastBNeZero)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem exists_linear_complement_split {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
    ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)),
      ∀ E, ∃ t : ℂ, t • e = E - ρ (B E) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {e})
  rw [finrank_span_singleton he, Module.finrank_fin_fun] at h1
  let φ : ((Fin (r + 1) → ℂ) ⧸ Submodule.span ℂ {e}) ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨ρ, hρ⟩ := (φ.toLinearMap.comp (Submodule.mkQ _)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (φ.surjective.comp (Submodule.mkQ_surjective _)))
  refine ⟨φ.toLinearMap.comp (Submodule.mkQ _), ρ, fun E => Submodule.mem_span_singleton.1 ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  apply φ.injective
  have := LinearMap.congr_fun hρ ((φ.toLinearMap.comp (Submodule.mkQ _)) E)
  rw [map_sub, map_sub, map_zero, sub_eq_zero]
  exact this.symm

theorem scaled_composition_eq {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem norm_inv_smul_le_one {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem one_add_sum_pos_and_le {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem count_false_of_zero_resolution {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : SetSequence K 0)
    (HasLocalFactorNetwork : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : IsLinearizable T S HasLocalFactorNetwork False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => one_add_sum_pos_and_le (S m) (fun x => ‖ratMatrixLinearMap μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖ratMatrixLinearMap μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖ratMatrixLinearMap μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact norm_inv_smul_le_one _ _ (hb m).1 ((hb m).2 x hx)
  · rw [scaled_composition_eq _ _ _ (hb m).1]
    simpa using h

theorem count_of_bounded_matrices {K : ℕ} {ι L Slot4 : Type} [Fintype Slot4] (T : ℕ → ℝ) (hT : ModularFiniteness.GL.baseMultiplicity T) (S : SetSequence K 0)
    (HasLocalFactorNetwork : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → Slot4 → Fin K → ℤ)
    (hA : ∀ᶠ m in PointCountHypotheses, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, ratio_scalar_descends (A m) s = 0 → IsTranslationBound (HasLocalFactorNetwork m) d ζ → IsTranslationBound (HasLocalFactorNetwork m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖ratio_scalar_descends (A m) x.1‖ ≤ T m) : IsLinearizable T S HasLocalFactorNetwork True := by
  classical
  intro s' ℓ μ μ' κ κ' hForms ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, ratio_scalar_descends (A m) (ratMatrixLinearMap κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := exists_polynomial_lower_bound Slot4 κ'
    have hTPowPos : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (ratMatrixLinearMap κ)‖ with hN
    have hNNonneg : 0 ≤ N := norm_nonneg _
    refine ⟨ℓ, fun m => ((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • LinearMap.id,
      fun m => ((T m ^ (n + 3) : ℝ) : ℂ) • LinearMap.id, le_rfl, ?_,
      Eventually.of_forall fun m d ζ E h => ?_, fun _ _ => ⟨((n + 3 : ℕ) : ℝ),
        Eventually.of_forall fun m E => ?_⟩⟩
    · filter_upwards [h, hA, hC, hT.1.eventually_ge_atTop (c * (2 + K * (N * (2 * |C|))))]
        with m h1 h2 ⟨c0, h3⟩ h4
      by_cases hn : (S m).Nonempty
      swap
      · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩
      obtain ⟨x', hx'⟩ := hn
      refine ⟨_, fun x hx => by
        rw [← map_sub _ (ratMatrixLinearMap μ' x.1) (ratMatrixLinearMap μ' x'.1)]
        refine norm_inv_smul_le_one _ _ (hTPowPos m) ?_
        have hOneLeT19 := hT.2 m
        have hTNonneg : 0 ≤ T m := by linarith
        have hFormDiffBound := hb (A m) (T m) hOneLeT19 h2.1 h1 (ratMatrixLinearMap μ' x.1 - ratMatrixLinearMap μ' x'.1)
        have e : ratio_scalar_descends (A m) (ratMatrixLinearMap κ' (ratMatrixLinearMap μ' x.1 - ratMatrixLinearMap μ' x'.1)) = ratio_scalar_descends (A m) x.1 - ratio_scalar_descends (A m) x'.1 -
            hProdEq4 (A m) *ᵥ ratMatrixLinearMap κ (ratMatrixLinearMap μ x.1 - c0 - (ratMatrixLinearMap μ x'.1 - c0)) := by
          simp only [ratioScalar_eq_mulVec, ← Matrix.mulVec_sub]
          congr 1
          have e1 := hForms x.1
          have e2 := hForms x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have b1 : ‖ratMatrixLinearMap μ x.1 - c0 - (ratMatrixLinearMap μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hTNonneg]
        have b2 : ‖ratMatrixLinearMap κ (ratMatrixLinearMap μ x.1 - c0 - (ratMatrixLinearMap μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (ratMatrixLinearMap κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left b1 hNNonneg)
        have hNormBound39 := (norm_mulVec_le_entry_bound (hProdEq4 (A m)) (T m) hTNonneg (fun k j => by
          simpa [hProdEq4, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left b2 (by positivity))
        rw [Fintype.card_fin] at hNormBound39
        have hNormLe33 : ‖ratio_scalar_descends (A m) (ratMatrixLinearMap κ' (ratMatrixLinearMap μ' x.1 - ratMatrixLinearMap μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) hNormBound39)
          nlinarith
        calc ‖ratMatrixLinearMap μ' x.1 - ratMatrixLinearMap μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              hFormDiffBound.trans (mul_le_mul_of_nonneg_left hNormLe33 (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [scaled_composition_eq _ _ _ (hTPowPos m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hTPowPos m),
        mul_inv_cancel_left₀ (hTPowPos m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, ratio_scalar_descends (A m) (ratMatrixLinearMap κ' E) = 0 → E = 0) →
        ∀ E, ratio_scalar_descends (A m) (ratMatrixLinearMap κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, ratio_scalar_descends (A m) (ratMatrixLinearMap κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, hNotConsequent⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := exists_linear_complement_split e hNotConsequent
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, ratioScalar_eq_mulVec, Matrix.mulVec_smul, ← ratioScalar_eq_mulVec, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => one_add_sum_pos_and_le (S m) (fun x => ‖B m (ratMatrixLinearMap μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (ratMatrixLinearMap μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (ratMatrixLinearMap μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact norm_inv_smul_le_one _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [scaled_composition_eq _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem polynomial_bound_from_log_descent : ModularFiniteness.PointCountReduction.PolynomialBoundOfLogDescent :=
  reductionImpliesMain ModularFiniteness.GL.ModularMainReduction.exists_subdatum_maximal_loc_rank FrameTransferLemmas.coordinatesTransferProperties_holds FrameTransferLemmas.characterGivesNewLocDirection_holds FrameTransferLemmas.shifted_bound
    ReductionStepProofs.no_bad_subdatum_holds ReductionStepProofs.subdatum_pullback_holds ReductionStepProofs.polynomial_relations_on_subdatum_holds FrameTransferLemmas.coordRelationPullsBack_holds
    FrameTransferLemmas.concentrationGivesNewLocDirection_holds ReductionStepProofs.relationRankStepFromTools_holds ReductionStepProofs.local_uniformization

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (CellAssignment : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev hSqLeCube : ImportedModel where
  K := K
  ι := ι
  L := L
  UniformPowerComparison m d ζ := DefiningMatrices F (a m) ζ ∧ IsTranslationBound (R m) d ζ
  TaggedIndex m d ζ := ζ ∈ CellAssignment m ∧ (∃ p' ∈ CellAssignment m, d = v m p') ∧ IsTranslationBound (R m) (hBoxCompat d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def specializedRelations2 (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (hBoxCompat (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev FrobeniusNorm (d : ℕ → ι → ℤ) : ImportedModel where
  K := K
  ι := Empty
  L := Empty
  UniformPowerComparison m d' ζ := DefiningMatrices F (a m) ζ ∧ IsTranslationBound (specializedRelations2 R d m) d' ζ
  TaggedIndex m _ ζ := (hSqLeCube F CellAssignment v a R).TaggedIndex m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem specialized_relations_iff (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    IsTranslationBound (specializedRelations2 R d m) d' ζ ↔ IsTranslationBound (R m) (hBoxCompat (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [specializedRelations2, FrameTransferLemmas.eval_bind1]
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (hBoxCompat (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (hBoxCompat (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem eval_eq_zero_iff2 (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((hSqLeCube F CellAssignment v a R).R l m ζ) = 0) ↔ IsTranslationBound (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [FrameTransferLemmas.eval_bind1]
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem false_of_isRegularResolution_containsSpecialLinear [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (hUpperHalf : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (expMap '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : ModularFiniteness.GL.baseMultiplicity T)
    (hDegBound22 : ∀ m l, (R m l).totalDegree ≤ δ)
    (hEventualSet : ∀ m, ∀ p ∈ CellAssignment m, p ∈ 𝔉 ∧ DefiningMatrices F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ CellAssignment m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, ratio_scalar_descends A s = 0 → IsTranslationBound (R m) (hBoxCompat (v m p')) ζ → IsTranslationBound (R m) (hBoxCompat (v m p')) (ζ + s)) ∧
      ∀ p ∈ CellAssignment m, IsTranslationBound (R m) (hBoxCompat (v m p')) p → ‖ratio_scalar_descends A p‖ ≤ T m)
    (S : SetSequence K 0) (g : IntegerMatrixFamily (hSqLeCube F CellAssignment v a R)) (hR : D.IsRegularResolution (hSqLeCube F CellAssignment v a R) S g) (hB : EventuallyPowerLowerBound T S) :
    False := by
  classical
  refine D.dual_apply_sum_mul_eval (hSqLeCube F CellAssignment v a R) T ⟨fun m d ζ h => (eval_eq_zero_iff2 F CellAssignment v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (eval_eq_zero_iff2 F CellAssignment v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', Frame2, h1, h2, h3, -⟩ := exists_reduced_definable_family (hSqLeCube F CellAssignment v a R) T S g hT hB hM F a 𝔉 c R δ hUpperHalf hF
      hDegBound22 (fun _ _ _ => Iff.rfl) (on_mono hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(hEventualSet m _ h1).1, ⟨(hEventualSet m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (hEventualSet m _ hp').2.2) False (count_false_of_zero_resolution T S R) Pm δ' hd hP
    exact ⟨S', Frame2, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ CellAssignment m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, ratio_scalar_descends A s = 0 → IsTranslationBound (R m) (hBoxCompat (d m)) ζ → IsTranslationBound (R m) (hBoxCompat (d m)) (ζ + s)) ∧
        ∀ p ∈ CellAssignment m, IsTranslationBound (R m) (hBoxCompat (d m)) p → ‖ratio_scalar_descends A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ CellAssignment m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine polynomial_bound_from_log_descent (FrobeniusNorm F CellAssignment v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ ModularFiniteness.AlgIndependence.unimodular_chart_bound_holds ModularFiniteness.B.Base2.prime_count_bound
      ModularFiniteness.F.CharacterToolkit.pigeonholeLargeSubfamily_holds ModularFiniteness.F.CharacterToolkit.coveringLargeSubfamily_holds ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', Frame2, h1, h2, h3, h4⟩ := exists_reduced_definable_family (FrobeniusNorm F CellAssignment v a R d) T S g hT hB hM F a 𝔉 c
        (specializedRelations2 R d) δ hUpperHalf hF (fun m l => (FrameTransferLemmas.total_degree_bind1_le _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (hDegBound22 m l)) (fun _ _ _ => Iff.rfl) (on_mono hR fun m x h =>
          ⟨(hEventualSet m _ h.1.1).1, ⟨(hEventualSet m _ h.1.1).2.1, (specialized_relations_iff R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (count_of_bounded_matrices T hT S _ A (by
          filter_upwards [hR, ReductionStepProofs.eventually_nonempty_of_large hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (specialized_relations_iff R d m _ _).2 (a2 s ζ hs ((specialized_relations_iff R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', Frame2, h1, h2, h3.inj, h3.base, h3.filtration3, h3.definable, h3.embedding2, h3.firstMem,
        h3.decompMem, h3.egInjective, h3.applyEq, h3.cardLe3, h3.coeff_operator_eigen_eq, h3.finrank_add_eq, h3.linearComboNotMem, h3.rankLe,
        h3.separated2, h4 trivial, h3.encode, h3.torsion_card_eq_of_base_change⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (hSqLeCube F CellAssignment v a R).TaggedIndex m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, b2, hNormBound39, hNormLe33, hZetaSpec, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => hBoxCompat (d m), ζ,
        analyticAt_const, b2, hNormBound39, rfl, hNormLe33,
        hZetaSpec.mono fun s hs => ⟨hs.1, (specialized_relations_iff R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (hBoxCompat (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => hBoxCompat (d m) e + 1)) h0
      simp at h1

end

end

end Siegel2.Count2.FiniteCoords

namespace Siegel2.Count2

open Filter Topology ModularFiniteness.F ModularFiniteness.PointCountReduction

theorem exists_related_germ_pair : GermCountingHypothesis := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c hUpperHalf hF ε hε
  classical
  by_contra hNonzero
  have key := fun m : ℕ => not_exists.1 hNonzero (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T CellAssignment v a R hOneLeT19 hDegBound22 hEventualSet hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : SetSequence K 0 := fun m => (CellAssignment m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine FiniteCoords.false_of_isRegularResolution_containsSpecialLinear F CellAssignment v a R κ 𝔉 c δ hUpperHalf hF T' ?_ hDegBound22
    (fun m p hp => ⟨(hEventualSet m p hp).1, (hEventualSet m p hp).2.1, fun e => ((hEventualSet m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (hOneLeT19 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) PointCountHypotheses atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (hEventualSet m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [ModularChartConstruction.eventually_one_le] with m hm
    have hcard : (S m).card = (CellAssignment m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hOneLeTPowEps : 1 ≤ T m ^ ε := Real.one_le_rpow (hOneLeT19 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) hOneLeTPowEps
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (hOneLeT19 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end Siegel2.Count2
