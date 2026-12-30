import ZilberPink.Siegel.GaloisAction.MarkingsIsogenyKey
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem inv_smul_preserves_form_of_similitude {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • mc A)ᵀ * mc Ω * ((D : ℂ)⁻¹ • mc A) = mc Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mc_T, ← map_mul, ← map_mul, hA, mc_smul,
    smul_smul, smul_smul]
  convert one_smul ℂ (mc Ω); push_cast; field_simp
theorem symplectic_inverse_formula (h : Form Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * mc Ω * a = mc Ω) :
    (-(mc Ω * aᵀ * mc Ω)) * a = 1 ∧ a * (-(mc Ω * aᵀ * mc Ω)) = 1 := by
  have : (-(mc Ω * aᵀ * mc Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (mc Ω), mul_assoc (mc Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem mc_inj {A B : Matrix ι ι ℤ} (h : mc A = mc B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem key {χ₁ χ₂ χ₁' χ₂' : (ι → ℤ) → ℂ} {J₁ J₂ J₁' J₂' : Matrix ι ι ℝ} {Θ₁ Θ₂ Θ₁' Θ₂' : (ι → ℂ) → ℂ}
    {u₁ u₂ : ℕ → Matrix ι ι ℤ} (D₁ : Datum Ω χ₁ J₁ Θ₁) (D₂ : Datum Ω χ₂ J₂ Θ₂) (D₁' : Datum Ω χ₁' J₁' Θ₁')
    (D₂' : Datum Ω χ₂' J₂' Θ₂') (h₁ : ThetaDataMarking Ω σ Θ₁ Θ₁' u₁) (h₂ : ThetaDataMarking Ω σ Θ₂ Θ₂' u₂)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hJ : mr A * J₁ = J₂ * mr A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → MatrixCongruentMod N (u₂ N * A) (B * u₁ N)) ∧
      mr B * J₁' = J₂' * mr B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := inv_smul_preserves_form_of_similitude hD hA
  set a := (D : ℂ)⁻¹ • mc A with had
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨i1, i2⟩ := symplectic_inverse_formula hF ha
  have ha'd : -(mc Ω * aᵀ * mc Ω) = (D : ℂ)⁻¹ • mc A' := by
    simp [had, hA', mc_T]
  rw [ha'd] at i1 i2
  have hAA : A * A' = ((D : ℤ) ^ 2) • 1 := mc_inj (by
    rw [map_mul, mc_smul, map_one, ← i2, had, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • mc A' with ha'd'
  have ha' : a'ᵀ * mc Ω * a' = mc Ω := by
    calc a'ᵀ * mc Ω * a' = (a * a')ᵀ * mc Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [i2]; simp
  have hJa : a * rc J₁ = rc J₂ * a := by
    rw [had, smul_mul_assoc, mul_smul_comm, ← complexify_realMatrixOfInt, ← map_mul, ← map_mul, hJ]
  have hJa' : a' * rc J₂ = rc J₁ * a' := by
    rw [← mul_one (a' * _), ← i2, ← mul_assoc, mul_assoc a', ← hJa, ← mul_assoc, i1, one_mul]
  have hp := D₂.proj (comp_mulVec_mem_functionSpace ha' hJa' D₁.hol) (fun h => D₁.ne (funext fun y => by
      simpa [i1] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ cz (((2 * D : ℕ) : ℤ) • m) = cz (A' *ᵥ m + A' *ᵥ m) := by
      rw [cz_zsmul, ha'd', mulVec_smul, smul_mulVec, smul_smul, mc_mulVec_cz, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [L_comp ha', this, D₁.law, D₁.chi_two, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := rel_span (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : IsRationalVector₂ (a' *ᵥ x) := by rw [ha'd', smul_mulVec]; exact (hx.mul _).div hD
    convert h₁.rel_L D₁' hq using 2
    rw [L_comp ha', mulVec_mulVec, i1, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.inv D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.inv D₂'
  obtain ⟨κ, hκ, hv⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => u₂ N * A * w₁ N
  have coh : ∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod N (b N) (b N') := fun N N' h h' => cg_iff.2 (by
    simp only [b, map_mul, cg_iff.1 (h₂.coh N N' h h'), cg_iff.1 (m₁.coh N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ IntegralVectors ι →
      κ * Θ₂' (mc (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 c3 t ht => by
    have hDt : (N : ℂ) • (D : ℂ) • t ∈ IntegralVectors ι := by rw [smul_comm]; exact natCast_smul_mem_integralVectors D ht
    have e1 := (hrel N N' c1 c2 c3 _ (smul_intMatrix_mulVec_mem_integralVectors (w₁ N') hDt)).1
    obtain ⟨v, hv', e⟩ := (cg_iff.2 (by simpa using (hw₁ N' c2).2) : MatrixCongruentMod N' (u₁ N' * w₁ N') 1).exists_mulVec_eq_add_smul_of_congruent c3 hDt
    rw [mulVec_mulVec _ (mc (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 c3 _ hDt).2 v hv'] at e1
    have e2 := hv N N' c2 c3 _ (smul_intMatrix_mulVec_mem_integralVectors A (smul_intMatrix_mulVec_mem_integralVectors (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, had, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have hGc := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.cont coh (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (smul_mem_integralVectors_of_dvd (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.law_abs (IsRationalVector₂.mul ⟨N, hN, ht⟩ _).rr (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.div hD).div hD
      refine ⟨_, IsRationalVector₂.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : MatrixCongruentMod n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := cg_iff.2 (by
        rw [map_mul, ← cg_iff.1 (coh n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (rho n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (rho n A), ← map_mul _ A, hAA, rho_smul,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, hv, e⟩ := this.vec (e := 1) (N := n) (by simp) hz
      rw [mc_smul, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert hv using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → MatrixCongruentMod N (u₂ N * A) (B * u₁ N) := fun N hN => cg_iff.2 (by
    rw [map_mul _ B, cg_iff.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := cg_all fun N hN => cg_iff.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := ex_div_eq hN (e₁.symm.trans e₂)
    rw [cg_iff, map_mul, map_mul, rho_T, rho_smul] at c₁ c₂
    have c₃ := congrArg (rho N) hA
    rw [map_mul, map_mul, rho_T, rho_smul] at c₃ ⊢
    rw [cg_iff.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize rho N (u₁ N) = U at *
    generalize rho N (u₂ N) = V at *
    generalize rho N (w₁ N) = W at *
    generalize rho N A = X at *
    generalize rho N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := inv_smul_preserves_form_of_similitude hD hBs
  set β := (D : ℂ)⁻¹ • mc B with hβd
  have hall : ∀ y, κ * Θ₂' (β *ᵥ y) = G y := by
    refine Ent.ident ((ent_const κ).mul (by simpa using D₂'.hol.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.div hD
    have ht' := smul_mem_integralVectors_of_dvd (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, hv, e⟩ := (hB _ c).exists_mulVec_eq_add_smul_of_congruent dvd_rfl ht'
    rw [hβd, smul_mulVec, ← mulVec_smul, e, D₂'.per (smul_intMatrix_mulVec_mem_integralVectors _ ht') hv,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have horth : ∀ p q, om Ω (mc B *ᵥ (rc J₁' *ᵥ p + I • p)) (rc J₂' *ᵥ q + I • q) = 0 := fun p q => by
    refine two hF D₂'.ne (fun c y => ?_) (D₂'.hol.2 _ (eig_col D₂'.sq q))
    set v := (c * D) • (rc J₁' *ᵥ p + I • p) with hvd
    have e1 : c • mc B *ᵥ (rc J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [hβd, hvd, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(mc Ω * βᵀ * mc Ω) *ᵥ y, by rw [mulVec_mulVec, (symplectic_inverse_formula hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [hvd, mulVec_smul, eig_col D₁'.sq, smul_comm]) z
    rw [← hall, ← hall, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, bilinearForm_mulVec_mulVec, hβ]; rfl
  have hΩ : mr Ω * mr Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (mr B * J₁')ᵀ * mr Ω + (mr B)ᵀ * (mr Ω * J₂') = 0 := by
    ext i j
    have := congrArg im (horth (cr (Pi.single i 1)) (cr (Pi.single j 1)))
    rw [← complexify_realMatrixOfInt B, mulVec_add, mulVec_smul] at this
    simp only [rc_mulVec_cr, om_add_left₂, om_add_right₂, bilinearForm_smul_left, om_smul_right₂, om, ← complexify_realMatrixOfInt Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, cr, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * mr Ω) h3
  simp only [mul_assoc, hΩ, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ Θ' Θ'' : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem intMatrixCastReal_zsmul (n : ℤ) (X : Matrix ι ι ℤ) : mr (n • X) = (n : ℝ) • mr X := by
  ext i j; rw [realMatrixOfInt_apply, Matrix.smul_apply, Matrix.smul_apply, realMatrixOfInt_apply]; simp
theorem isUnit_mr_of_det_ne_zero {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (mr S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, mr, ← RingHom.map_det]; simpa using h
theorem key_exists_integral_intertwiner (D₁ : Datum Ω χ J Θ) (D₁' : Datum Ω χ' J' Θ') (h : ThetaDataMarking Ω σ Θ Θ' u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (hJ : mr t * J = J * mr t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → MatrixCongruentMod N (u N * (Δ • t)) (T * u N)) ∧ mr T * J' = J' * mr T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have hAQ : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have cP : mr P * J = J * mr P := by simp only [hP, map_add, intMatrixCastReal_zsmul, map_one, add_mul, mul_add, hJ]; simp
  have cQ : mr Q * J = J * mr Q := by simp only [hQ, map_sub, intMatrixCastReal_zsmul, map_one, sub_mul, mul_sub, hJ]; simp
  obtain ⟨B, -, hB, hBJ⟩ := key D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((isUnit_mr_of_det_ne_zero hδ).mul_right_cancel (by
      rw [mul_assoc, ← cQ, ← mul_assoc, mul_assoc J, ← map_mul, hAQ, intMatrixCastReal_zsmul, smul_mul_assoc, mul_smul_comm, cP]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (rho N (u N) * ((c : ZMod N) • 1 + rho N t)) =
      rho N B * rho N (u N) * ((c : ZMod N) • 1 - rho N t) := fun N hN => by
    have e1 := congrArg (rho N) hAQ
    have e2 := cg_iff.1 (hB N hN)
    simp only [map_mul, rho_smul, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have hSr : ∀ N, rho N S = ((D : ℤ) : ZMod N) • 1 + rho N B := fun N => by rw [hS, map_add, rho_smul, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.inv D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := int_all fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : rho N S * (rho N (u N) * ((c : ZMod N) • 1 - rho N t)) = ((2 * c * D : ℤ) : ZMod N) • rho N (u N) := by
        rw [hSr, add_mul, ← mul_assoc (rho N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * rho N (w N)).det) e1
      have e3 : (rho N S).det = 0 := by rw [rho, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, e3, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => cg_iff.2 ?_, (isUnit_mr_of_det_ne_zero hΔ).mul_left_cancel ?_⟩
  · have e1 : rho N S * (rho N (u N) * rho N t) = rho N (c • (B - (D : ℤ) • 1)) * rho N (u N) := by
      have := hE N hN
      simp only [hSr, rho_smul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, rho_smul,
      rho_smul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : mr S * J' = J' * mr S := by simp only [hS, map_add, intMatrixCastReal_zsmul, map_one, add_mul, mul_add, hBJ]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS, mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, intMatrixCastReal_zsmul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      hBJ]
theorem ThetaDataMarking.prod (h : ThetaDataMarking Ω σ Θ Θ' u) : ThetaDataMarking (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => Θ' (y ∘ .inl) * Θ' (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, hv⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.coh N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (mc (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = mc (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, mc_apply]
    have e2 : (mc (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = mc (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, mc_apply]
    rw [map_mul, e1, e2, hv N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      hv N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem key_end (D₁ : Datum Ω χ J Θ) (D₁' : Datum Ω χ' J' Θ') (h : ThetaDataMarking Ω σ Θ Θ' u) {φ : Matrix ι ι ℤ}
    (hJ : mr φ * J = J * mr φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → MatrixCongruentMod N (u N * (Δ • φ)) (T * u N)) ∧ mr T * J' = J' * mr T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, mr (fromBlocks a b c d) = fromBlocks (mr a) (mr b) (mr c) (mr d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have hΩ : mr Ω * mr Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * mr Ω = -(mr Ω * Jᵀ) := by
    have := congrArg (fun X => mr Ω * X * mr Ω) a1
    simp only [← mul_assoc, hΩ, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (mr Ω), hΩ] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := key_exists_integral_intertwiner D₁.prod D₁'.prod h.prod (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have b1 : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.skew, mul_assoc, D₁.form.sq]
      have b2 : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, b1, b2, fromBlocks_zero]) (by
      have b1 : mr (Ω * φᵀ * Ω) * J = J * mr (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, mr_transpose, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (mr Ω), mul_assoc (mr Ω) Jᵀ, ← transpose_mul, ← transpose_mul, hJ]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, b1, hJ])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem ThetaDataMarking.trans {σ' : ℂ ≃+* ℂ} (h : ThetaDataMarking Ω σ Θ Θ' u) (h' : ThetaDataMarking Ω σ' Θ' Θ'' u') :
    ThetaDataMarking Ω (σ.trans σ') Θ Θ'' fun N => u' N * u N := by
  obtain ⟨κ, hκ, hv⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => cg_iff.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, cg_iff.1 (h.coh N N' a b), cg_iff.1 (h'.coh N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, sig_pow a', Int.cast_mul, mul_div_assoc]
    · simp only [cg_iff, map_mul, rho_T, rho_smul, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (rho N Ω), ← mul_assoc (rho N (u' N))ᵀ, ← mul_assoc (rho N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, hv N N' a b y hy, map_mul, hv' N N' a b _ (smul_intMatrix_mulVec_mem_integralVectors _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem exists_theta_eq_mul_comp_of_symplectic (D₁ : Datum Ω χ J Θ) (D₁' : Datum Ω χ' J' Θ') {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (hJ : mr γ * J = J' * mr γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * Θ' (mc γ *ᵥ y) := by
  have ha : (mc γ)ᵀ * mc Ω * mc γ = mc Ω := by rw [← mc_T, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (comp_mulVec_mem_functionSpace ha (by rw [← complexify_realMatrixOfInt, ← map_mul, ← map_mul, hJ]) D₁'.hol) fun m =>
    funext fun y => by rw [L_comp ha, mc_mulVec_cz, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (symplectic_inverse_formula D₁.form ha).2, -mul_neg] using congrFun hc ((-(mc Ω * (mc γ)ᵀ * mc Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show Θ' (mc γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem chi_of_comp (D₁ : Datum Ω χ J Θ) (D₁' : Datum Ω χ' J' Θ') {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, IsRationalVector₂ y → Θ y = κ * Θ' (mc γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (mc γ)ᵀ * mc Ω * mc γ = mc Ω := by rw [← mc_T, ← map_mul, ← map_mul, hγ]
  have h' := D₁.hol.1.ident ((ent_const κ).mul (by simpa using D₁'.hol.1.comp (mc γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + cz m)
  rw [mulVec_add, mc_mulVec_cz, D₁.theta_add_intVector, D₁'.theta_add_intVector, ← mc_mulVec_cz, bilinearForm_mulVec_mulVec, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (ex_ne _) (mul_right_cancel₀ hy this)).symm
theorem thetaDataMarking_refl {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * Θ' (mc γ *ᵥ y)) :
    ThetaDataMarking Ω (RingEquiv.refl ℂ) Θ Θ' fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => cg_iff.2 rfl, fun N _ => ⟨1, by simp, cg_iff.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end SiegelZilberPink.ThetaGaloisAction
