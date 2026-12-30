import ZilberPink.Siegel.PointCounting.ChartFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelZilberPink.Count.SiegelChartCount

noncomputable section

open Filter Topology Matrix ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount SiegelZilberPink.Count.SiegelChartFrame

theorem mulVec_bound {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x)
    (hA : ∀ i j, ‖A i j‖ ≤ x) (v : n → ℂ) : ‖A *ᵥ v‖ ≤ Fintype.card n * x * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, x * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hx
    _ = _ := by simp [mul_assoc]

def cM {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) : Matrix κ (Fin K) ℂ := Matrix.of fun a j => (A a j : ℂ)

theorem lin_eq {K : ℕ} {κ : Type} (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : lin A s = cM A *ᵥ s := rfl

theorem int_bound {κ : Type} [Fintype κ] {ℓ : ℕ} (G : κ → Fin ℓ → ℤ) (x : ℝ) (hx : 1 ≤ x)
    (hG : ∀ k i, |(G k i : ℝ)| ≤ x) (hinj : ∀ E, lin G E = 0 → E = 0) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ℓ.factorial * (Fintype.card κ + 1) ^ ℓ * Fintype.card κ) * x ^ (2 * ℓ + 1) *
      ‖lin G E‖ := by
  classical
  let Gz : Matrix κ (Fin ℓ) ℤ := Matrix.of G
  have hdet : (Gzᵀ * Gz).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (Gz *ᵥ v) ⬝ᵥ (Gz *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hz,
        dotProduct_zero]
    have h2 := dotProduct_self_eq_zero.1 h1
    have h3 := hinj (fun i => (v i : ℂ)) (by
      funext k
      have : ∑ j, G k j * v j = 0 := congrFun h2 k
      show ∑ j, (G k j : ℂ) * (v j : ℂ) = 0
      exact_mod_cast this)
    apply hv
    funext i
    have : (v i : ℂ) = 0 := congrFun h3 i
    exact_mod_cast this
  set H : Matrix (Fin ℓ) (Fin ℓ) ℂ := (cM G)ᵀ * cM G with hH
  have hHd : H.det = (((Gzᵀ * Gz).det : ℤ) : ℂ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [hH, cM, Gz, Matrix.mul_apply]
  have hd1 : 1 ≤ ‖H.det‖ := by
    rw [hHd, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hdet
  have hGc : ∀ k i, ‖cM G k i‖ ≤ x := fun k i => by
    simpa [cM, Complex.norm_intCast] using hG k i
  set y : ℝ := (Fintype.card κ + 1) * x ^ 2 with hy
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hc0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hy1 : 1 ≤ y := by nlinarith
  have hHe : ∀ i j, ‖H i j‖ ≤ y := by
    intro i j
    calc ‖H i j‖ = ‖∑ k, cM G k i * cM G k j‖ := by simp [hH, Matrix.mul_apply]
      _ ≤ ∑ k, ‖cM G k i * cM G k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, x * x := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (hGc k i) (hGc k j) (norm_nonneg _) (by linarith)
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
        · exact hHe a b)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have e : H.det • E = H.adjugate *ᵥ ((cM G)ᵀ *ᵥ lin G E) := by
    rw [lin_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hH,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have b1 := mulVec_bound H.adjugate _ (by positivity) hadj ((cM G)ᵀ *ᵥ lin G E)
  have b2 := mulVec_bound (cM G)ᵀ x (by linarith) (fun i k => hGc k i) (lin G E)
  rw [← e, norm_smul, Fintype.card_fin] at b1
  calc ‖E‖ ≤ ‖H.det‖ * ‖E‖ := le_mul_of_one_le_left (norm_nonneg _) hd1
    _ ≤ ℓ * (ℓ.factorial * y ^ ℓ) * (Fintype.card κ * x * ‖lin G E‖) :=
        b1.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
    _ = _ := by rw [hy, mul_pow, ← pow_mul]; ring

theorem rat_bound (κ : Type) [Fintype κ] {K ℓ : ℕ} (κ' : Fin K → Fin ℓ → ℚ) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ (A : κ → Fin K → ℤ) (T : ℝ), 1 ≤ T → (∀ k j, |(A k j : ℝ)| ≤ T) →
      (∀ E, lin A (ql κ' E) = 0 → E = 0) → ∀ E, ‖E‖ ≤ c * T ^ n * ‖lin A (ql κ' E)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin K × Fin ℓ => κ' p.1 p.2)
  choose k hk using hb
  have hb0 : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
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
  have hG : ∀ E, lin G E = ((b : ℤ) : ℂ) • lin A (ql κ' E) := by
    intro E
    funext a
    simp only [lin, G, coordinate_linear_map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hk',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h := int_bound G (s * T) (one_le_mul_of_one_le_of_one_le hs1 hT) (by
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
    exact (smul_eq_zero.1 hE).resolve_left hb0)) E
  rw [hG, norm_smul, mul_pow] at h
  refine h.trans_eq (by ring)

theorem line_proj {r : ℕ} (e : Fin (r + 1) → ℂ) (he : e ≠ 0) :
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

theorem scale_id {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (B : E →ₗ[ℂ] F) (ρ : F →ₗ[ℂ] E) (b : ℝ) (hb : 0 < b) (x : E) :
    ((b : ℂ) • ρ) (((b : ℂ)⁻¹ • B) x) = ρ (B x) := by
  have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem scale_le {r : ℕ} (w : Fin r → ℂ) (b : ℝ) (hb : 0 < b) (h : ‖w‖ ≤ b) :
    ‖(b : ℂ)⁻¹ • w‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    inv_mul_le_iff₀ hb, mul_one]
  exact h

theorem le_size {α : Type} (S : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 < 1 + ∑ x ∈ S, f x ∧ ∀ x ∈ S, f x ≤ 1 + ∑ x ∈ S, f x := by
  have h0 : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg fun x _ => hf x
  exact ⟨by linarith, fun x hx => by
    linarith [Finset.single_le_sum (f := f) (fun x _ => hf x) hx]⟩

theorem links_one {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : Seq K 0)
    (Rp : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) : Links T S Rp False := by
  intro s' ℓ μ μ' κ κ' _ _
  have hb := fun m => le_size (S m) (fun x => ‖ql μ' x.1‖) fun _ => norm_nonneg _
  refine ⟨ℓ, fun m => ((1 + ∑ x ∈ S m, ‖ql μ' x.1‖ : ℝ) : ℂ)⁻¹ • LinearMap.id,
    fun m => ((1 + ∑ x ∈ S m, ‖ql μ' x.1‖ : ℝ) : ℂ) • LinearMap.id, le_rfl,
    Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩,
    Eventually.of_forall fun m d ζ E h => ?_, fun h => h.elim⟩
  · rw [sub_zero]
    exact scale_le _ _ (hb m).1 ((hb m).2 x hx)
  · rw [scale_id _ _ _ (hb m).1]
    simpa using h

theorem links_two {K : ℕ} {ι L κ₀ : Type} [Fintype κ₀] (T : ℕ → ℝ) (hT : ZilberPinkModular.GL.TT T) (S : Seq K 0)
    (Rp : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ) (A : ℕ → κ₀ → Fin K → ℤ)
    (hA : ∀ᶠ m in Hy, (∀ k j, |(A m k j : ℝ)| ≤ T m) ∧
      (∀ d s ζ, lin (A m) s = 0 → Rel (Rp m) d ζ → Rel (Rp m) d (ζ + s)) ∧
      ∀ x ∈ S m, ‖lin (A m) x.1‖ ≤ T m) : Links T S Rp True := by
  classical
  intro s' ℓ μ μ' κ κ' hdec ⟨C, hC⟩
  rcases (hyperfilter ℕ).em (fun m => ∀ E, lin (A m) (ql κ' E) = 0 → E = 0) with h | h
  · obtain ⟨c, n, hc, hb⟩ := rat_bound κ₀ κ'
    have hTp : ∀ m, 0 < T m ^ (n + 3) := fun m => pow_pos (by linarith [hT.2 m]) _
    set N := ‖LinearMap.toContinuousLinearMap (ql κ)‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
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
        rw [← map_sub _ (ql μ' x.1) (ql μ' x'.1)]
        refine scale_le _ _ (hTp m) ?_
        have hT1 := hT.2 m
        have hT0 : 0 ≤ T m := by linarith
        have b0 := hb (A m) (T m) hT1 h2.1 h1 (ql μ' x.1 - ql μ' x'.1)
        have e : lin (A m) (ql κ' (ql μ' x.1 - ql μ' x'.1)) = lin (A m) x.1 - lin (A m) x'.1 -
            cM (A m) *ᵥ ql κ (ql μ x.1 - c0 - (ql μ x'.1 - c0)) := by
          simp only [lin_eq, ← Matrix.mulVec_sub]
          congr 1
          have e1 := hdec x.1
          have e2 := hdec x'.1
          simp only [map_sub]
          rw [← eq_sub_iff_add_eq'] at e1 e2
          rw [e1, e2]
          abel
        have b1 : ‖ql μ x.1 - c0 - (ql μ x'.1 - c0)‖ ≤ 2 * |C| * T m := by
          have := (norm_sub_le _ _).trans (add_le_add (h3 x hx) (h3 x' hx'))
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hT0]
        have b2 : ‖ql κ (ql μ x.1 - c0 - (ql μ x'.1 - c0))‖ ≤ N * (2 * |C| * T m) :=
          ((LinearMap.toContinuousLinearMap (ql κ)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left b1 hN0)
        have b3 := (mulVec_bound (cM (A m)) (T m) hT0 (fun k j => by
          simpa [cM, Complex.norm_intCast] using h2.1 k j) _).trans
          (mul_le_mul_of_nonneg_left b2 (by positivity))
        rw [Fintype.card_fin] at b3
        have b4 : ‖lin (A m) (ql κ' (ql μ' x.1 - ql μ' x'.1))‖ ≤
            (2 + K * (N * (2 * |C|))) * T m ^ 2 := by
          rw [e]
          have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h2.2.2 x hx) (h2.2.2 x' hx'))) b3)
          nlinarith
        calc ‖ql μ' x.1 - ql μ' x'.1‖ ≤ c * T m ^ n * ((2 + K * (N * (2 * |C|))) * T m ^ 2) :=
              b0.trans (mul_le_mul_of_nonneg_left b4 (by positivity))
          _ = c * (2 + K * (N * (2 * |C|))) * T m ^ (n + 2) := by ring
          _ ≤ T m * T m ^ (n + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = T m ^ (n + 3) := by ring⟩
    · rw [scale_id _ _ _ (hTp m)]
      simpa using h
    · rw [Real.rpow_natCast]
      show ‖E‖ ≤ _ * ‖((T m ^ (n + 3) : ℝ) : ℂ)⁻¹ • E‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hTp m),
        mul_inv_cancel_left₀ (hTp m).ne']
  · obtain _ | r := ℓ
    · obtain ⟨m, hm⟩ := h.exists
      exact absurd (fun E _ => Subsingleton.elim _ _) hm
    have key : ∀ m, ∃ (B : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin r → ℂ))
        (ρ : (Fin r → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ)), (¬ ∀ E, lin (A m) (ql κ' E) = 0 → E = 0) →
        ∀ E, lin (A m) (ql κ' (E - ρ (B E))) = 0 := by
      intro m
      by_cases hm : ∀ E, lin (A m) (ql κ' E) = 0 → E = 0
      · exact ⟨0, 0, fun h => absurd hm h⟩
      obtain ⟨e, he⟩ := not_forall.1 hm
      obtain ⟨he1, he2⟩ := Classical.not_imp.1 he
      obtain ⟨B, ρ, hB⟩ := line_proj e he2
      refine ⟨B, ρ, fun _ E => ?_⟩
      obtain ⟨t, ht⟩ := hB E
      rw [← ht, map_smul, lin_eq, Matrix.mulVec_smul, ← lin_eq, he1, smul_zero]
    choose B ρ hB using key
    have hb := fun m => le_size (S m) (fun x => ‖B m (ql μ' x.1)‖) fun _ => norm_nonneg _
    refine ⟨r, fun m => ((1 + ∑ x ∈ S m, ‖B m (ql μ' x.1)‖ : ℝ) : ℂ)⁻¹ • B m,
      fun m => ((1 + ∑ x ∈ S m, ‖B m (ql μ' x.1)‖ : ℝ) : ℂ) • ρ m, Nat.le_succ r,
      Eventually.of_forall fun m => ⟨0, fun x hx => ?_⟩, ?_, fun _ h => absurd h (by omega)⟩
    · rw [sub_zero]
      exact scale_le _ _ (hb m).1 ((hb m).2 x hx)
    · filter_upwards [h, hA] with m h1 h2 d ζ E h3
      rw [scale_id _ _ _ (hb m).1]
      exact h2.2.1 _ _ _ (hB m h1 E) h3

theorem desc_holds₂ : ZilberPinkModular.MixedModularTorusCount.AbstractDescent₂ :=
  DescentImplication ZilberPinkModular.GL.StartMax.bigHasMaximalBigSubset_holds DescUses.G3p_holds DescUses.G3w_holds DescUses.G4_holds
    DescLower.modelConstantOnArc_holds DescLower.L1b_holds DescLower.L1c_holds DescUses.L2u_holds
    DescUses.L3u_holds DescLower.relationOrConstantChoiceOfTower_holds DescLower.L4_holds

section
variable {K : ℕ} {ι L α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
  (F : α → (Fin K → ℂ) → ℂ) (Sg : ℕ → Finset (Fin K → ℂ)) (v : ℕ → (Fin K → ℂ) → ι → ℤ)
  (a : ℕ → β → α → ℂ) (R : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)

abbrev M1 : Model where
  K := K
  ι := ι
  L := L
  Rl m d ζ := ExponentialLinearRelations F (a m) ζ ∧ Rel (R m) d ζ
  Gd m d ζ := ζ ∈ Sg m ∧ (∃ p' ∈ Sg m, d = v m p') ∧ Rel (R m) (cZ d) ζ
  R l m ζ := MvPolynomial.bind₁ (Sum.elim MvPolynomial.X fun j => MvPolynomial.C (ζ j)) (R m l)

def FixedDataRelation (d : ℕ → ι → ℤ) (m : ℕ) (l : L) : MvPolynomial (Empty ⊕ Fin K) ℂ :=
  MvPolynomial.bind₁ (Sum.elim (fun e => MvPolynomial.C (cZ (d m) e))
    fun j => MvPolynomial.X (Sum.inr j)) (R m l)

abbrev M0 (d : ℕ → ι → ℤ) : Model where
  K := K
  ι := Empty
  L := Empty
  Rl m d' ζ := ExponentialLinearRelations F (a m) ζ ∧ Rel (FixedDataRelation R d m) d' ζ
  Gd m _ ζ := (M1 F Sg v a R).Gd m (d m) ζ
  R l _ _ := l.elim

omit [Fintype ι] [DecidableEq ι] in
theorem rel_fix (d : ℕ → ι → ℤ) (m : ℕ) (d' : Empty → ℂ) (ζ : Fin K → ℂ) :
    Rel (FixedDataRelation R d m) d' ζ ↔ Rel (R m) (cZ (d m)) ζ := by
  refine forall_congr' fun l => ?_
  rw [FixedDataRelation, DescUses.eval_bind₁'']
  have : (fun i => MvPolynomial.eval (Sum.elim d' ζ) (Sum.elim (fun e => MvPolynomial.C (cZ (d m) e))
      (fun j => MvPolynomial.X (Sum.inr j)) i)) = Sum.elim (cZ (d m)) ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem rel_one (m : ℕ) (d : ι → ℂ) (ζ : Fin K → ℂ) :
    (∀ l, MvPolynomial.eval d ((M1 F Sg v a R).R l m ζ) = 0) ↔ Rel (R m) d ζ := by
  refine forall_congr' fun l => ?_
  show MvPolynomial.eval d (MvPolynomial.bind₁ _ (R m l)) = 0 ↔ _
  rw [DescUses.eval_bind₁'']
  have : (fun i => MvPolynomial.eval d (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (ζ j)) i)) =
      Sum.elim d ζ := by
    funext i
    rcases i with e | j <;> simp
  rw [this]

theorem core [Fintype L] [Fintype β] (κ : Type) [Fintype κ] (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (δ : ℕ)
    (h𝔉 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (qe '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q) (T : ℕ → ℝ) (hT : ZilberPinkModular.GL.TT T)
    (hdeg : ∀ m l, (R m l).totalDegree ≤ δ)
    (hpt : ∀ m, ∀ p ∈ Sg m, p ∈ 𝔉 ∧ ExponentialLinearRelations F (a m) p ∧ ∀ e, |(v m p e : ℝ)| ≤ T m)
    (hA : ∀ m, ∀ p' ∈ Sg m, ∃ A : κ → Fin K → ℤ, (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
      (∀ s ζ, lin A s = 0 → Rel (R m) (cZ (v m p')) ζ → Rel (R m) (cZ (v m p')) (ζ + s)) ∧
      ∀ p ∈ Sg m, Rel (R m) (cZ (v m p')) p → ‖lin A p‖ ≤ T m)
    (S : Seq K 0) (g : Chc (M1 F Sg v a R)) (hR : D.Run (M1 F Sg v a R) S g) (hB : Big T S) :
    False := by
  classical
  refine D.desc (M1 F Sg v a R) T ⟨fun m d ζ h => (rel_one F Sg v a R m d ζ).2 h.2,
    fun m d d' ζ ζ' h h' hr => ⟨h.1, h'.2.1, (rel_one F Sg v a R m _ ζ).1 hr⟩⟩ ?_ ?_ S g hT hR hB
  · intro S g _ hR hB hM Pm δ' hd hP
    obtain ⟨S', Fr, h1, h2, h3, -⟩ := frame_core (M1 F Sg v a R) T S g hT hB hM F a 𝔉 c R δ h𝔉 hF
      hdeg (fun _ _ _ => Iff.rfl) (on_mono hR fun m x h => by
        obtain ⟨⟨h1, ⟨p', hp', h2⟩, h3⟩, -⟩ := h
        refine ⟨(hpt m _ h1).1, ⟨(hpt m _ h1).2.1, h3⟩, ?_⟩
        rw [h2]
        exact (hpt m _ hp').2.2) False (links_one T S R) Pm δ' hd hP
    exact ⟨S', Fr, h1, h2, h3⟩
  · intro S g hR hB hC
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ι → ℤ, ∀ᶠ m in Hy, ∀ x ∈ S m, g m x = d m := Filter.Eventually.choice hC
    have key : ∀ m, ∃ A : κ → Fin K → ℤ, (∃ p' ∈ Sg m, d m = v m p') →
        (∀ k j, |(A k j : ℝ)| ≤ T m) ∧
        (∀ s ζ, lin A s = 0 → Rel (R m) (cZ (d m)) ζ → Rel (R m) (cZ (d m)) (ζ + s)) ∧
        ∀ p ∈ Sg m, Rel (R m) (cZ (d m)) p → ‖lin A p‖ ≤ T m := by
      intro m
      by_cases h : ∃ p' ∈ Sg m, d m = v m p'
      · obtain ⟨p', hp', e⟩ := h
        obtain ⟨A, hA'⟩ := hA m p' hp'
        exact ⟨A, fun _ => e ▸ hA'⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose A hA' using key
    refine desc_holds₂ (M0 F Sg v a R d) T ⟨fun l => l.elim, fun _ _ _ _ l => l.elim,
      fun _ _ _ _ _ h _ _ => h⟩ ZilberPinkModular.Final.towerConstruction_holds ZilberPinkModular.B.Common.commonPrimesBound_holds
      ZilberPinkModular.F.PigeonholeHelpers.pigeonholeFinite_holds ZilberPinkModular.F.PigeonholeHelpers.pigeonholeCover_holds ?_ S (fun _ _ e => e.elim) hT ?_ hB
    · intro S g _ hR hB hM Pm δ' hd hP
      obtain ⟨S', Fr, h1, h2, h3, h4⟩ := frame_core (M0 F Sg v a R d) T S g hT hB hM F a 𝔉 c
        (FixedDataRelation R d) δ h𝔉 hF (fun m l => (DescUses.totalDegree_bind₁_le' _ (by
          rintro (e | j)
          · simp
          · simp) _).trans (hdeg m l)) (fun _ _ _ => Iff.rfl) (on_mono hR fun m x h =>
          ⟨(hpt m _ h.1.1).1, ⟨(hpt m _ h.1.1).2.1, (rel_fix R d m _ _).2 h.1.2.2⟩,
            fun e => e.elim⟩) True (links_two T hT S _ A (by
          filter_upwards [hR, DescLower.big_nonempty hT hB] with m h1 ⟨x, hx⟩
          obtain ⟨a1, a2, a3⟩ := hA' m (h1 x hx).1.2.1
          refine ⟨a1, fun d' s ζ hs h => (rel_fix R d m _ _).2 (a2 s ζ hs ((rel_fix R d m _ _).1 h)),
            fun y hy => a3 _ (h1 y hy).1.1 (h1 y hy).1.2.2⟩)) Pm δ' hd hP
      exact ⟨S', Fr, h1, h2, h3.inj, h3.base, h3.gen_inF, h3.gen_zero, h3.gen_poly, h3.g_at,
        h3.z_at, h3.indexMap_injective, h3.g_aff, h3.zeta_aff, h3.E_eq, h3.ell_eq, h3.Mp_indep, h3.ℓ1_le,
        h3.h_const, h4 trivial, h3.encode, h3.rigid⟩
    · filter_upwards [hR, hd] with m h1 h2 x hx
      have h3 : (M1 F Sg v a R).Gd m (d m) x.1 := h2 x hx ▸ (h1 x hx).1
      refine ⟨h3, fun ⟨d', ζ, _, b2, b3, b4, b5, _⟩ => (h1 x hx).2 ⟨d m, h3, fun _ => cZ (d m), ζ,
        analyticAt_const, b2, b3, rfl, b4,
        b5.mono fun s hs => ⟨hs.1, (rel_fix R d m _ _).1 hs.2⟩, fun e e' => ?_⟩⟩
      refine ⟨MvPolynomial.X 0 - MvPolynomial.C (cZ (d m) e), ?_, Eventually.of_forall fun s => by simp⟩
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => cZ (d m) e + 1)) h0
      simp at h1

end

end

end SiegelZilberPink.Count.SiegelChartCount

namespace SiegelZilberPink.Count

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount

theorem chartCountUniform_holds : ChartCountUniform := by
  intro K δ ι L κ α β _ _ _ _ _ F 𝔉 c h𝔉 hF ε hε
  classical
  by_contra hne
  have key := fun m : ℕ => not_exists.1 hne (m : ℝ)
  simp only [not_forall, exists_prop] at key
  choose T Sg v a R hT1 hdeg hpt hA hc hno using key
  let T' : ℕ → ℝ := fun m => max (T m) m
  have hle : ∀ m, T m ≤ T' m := fun m => le_max_left _ _
  let S : Seq K 0 := fun m => (Sg m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  refine SiegelChartCount.core F Sg v a R κ 𝔉 c δ h𝔉 hF T' ?_ hdeg
    (fun m p hp => ⟨(hpt m p hp).1, (hpt m p hp).2.1, fun e => ((hpt m p hp).2.2.2 e).trans (hle m)⟩)
    (fun m p' hp' => ?_) S (fun m x => v m x.1) ?_ ?_
  · refine ⟨?_, fun m => le_trans (hT1 m) (hle m)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) Hy atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · obtain ⟨A, h1, h2, h3⟩ := hA m p' hp'
    exact ⟨A, fun k j => (h1 k j).trans (hle m), h2, fun p hp h => (h3 p hp h).trans (hle m)⟩
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨hz, ⟨z, hz, rfl⟩, (hpt m z hz).2.2.1⟩, ?_⟩
    rintro ⟨d₀, ⟨-, ⟨p', hp', rfl⟩, -⟩, hG⟩
    exact hno m ⟨z, hz, p', hp', hG⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [PilaWilkieClassClosure.ev_ge_one'] with m hm
    have hcard : (S m).card = (Sg m).card :=
      Finset.card_image_of_injective _ (fun z w hzw => congrArg Prod.fst hzw)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hTe : 1 ≤ T m ^ ε := Real.one_le_rpow (hT1 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) hTe
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (hT1 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

end SiegelZilberPink.Count
