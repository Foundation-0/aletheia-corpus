import ZilberPink.Siegel.GaloisAction.IsogeniesEndomorphismsKey
import ZilberPink.Siegel.GaloisAction.ThetaSeries
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex
variable {g : ℕ}

theorem th_div (τ : Pt g) (m : SymplecticIndex g → ℤ) (N : ℕ) : (th τ fun i => (m i : ℚ) / N) = thC τ ((N : ℂ)⁻¹ • cz m) := by
  rw [th_eq]; congr 1; ext i; simp [cz_apply_eq_intCast, div_eq_inv_mul]
theorem mark_iff {σ : ℂ ≃+* ℂ} {τ τ' : Pt g} {u : ℕ → Mat g ℤ} :
    Mark σ τ τ' u ↔ τ ∈ siegel g ∧ τ' ∈ siegel g ∧ ThetaDataMarking (J (Fin g) ℤ) σ (thC τ) (thC τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.coh, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.coh, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, hv⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := hv N N' a b m
    rwa [th_div, th_div, ← mc_mulVec_cz, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, hv⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [th_div, th_div, ← mc_mulVec_cz, ← mulVec_smul]
    exact hv N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact cz_mem_integralVectors m)
theorem toR_toQ (A : Mat g ℤ) : toR (toQ A) = mr A := by ext i j; simp [toR, toQ, realMatrixOfInt_apply]
theorem ratMatrixToReal_smul (c : ℚ) (A : Mat g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := by ext i j; simp [toQ, mul_apply]
theorem toQ_smul (c : ℤ) (A : Mat g ℤ) : toQ (c • A) = (c : ℚ) • toQ A := by
  ext i j; rw [toQ, toQ, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem toQ_T (A : Mat g ℤ) : toQ Aᵀ = (toQ A)ᵀ := rfl
theorem toQ_J : toQ (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, toQ, one_apply]
theorem toQ_inj {A B : Mat g ℤ} (h : toQ A = toQ B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem clear_den (α : Mat g ℚ) : ∃ (D : ℕ) (A : Mat g ℤ), 0 < D ∧ toQ A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem isUnit_det_ratMatrixToReal_of_symplectic {α : Mat g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem ratAction_mem_siegel_and_intertwines_complexStructure (l2 : L2) {α : Mat g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : Pt g} (hτ : τ ∈ siegel g) :
    rationalSiegelAction α τ ∈ siegel g ∧ toR α * cx τ = cx (rationalSiegelAction α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((l2 g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (isUnit_det_ratMatrixToReal_of_symplectic h)]⟩
theorem complexStructure_act_int (l2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g ∧ mr γ.1 * cx τ = cx (act γ.1 τ) * mr γ.1 := by
  rw [(l2 g).1, ← toR_toQ]; exact ratAction_mem_siegel_and_intertwines_complexStructure l2 ((l2 g).2.1 γ).1 hτ
theorem th_act (l1 : L1) (l2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) (hχ : ∀ m, chi (γ.1 *ᵥ m) = chi m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, thC τ y = κ * thC (act γ.1 τ) (mc γ.1 *ᵥ y) :=
  exists_theta_eq_mul_comp_of_symplectic (datum l1 hτ) (datum l1 (complexStructure_act_int l2 γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (complexStructure_act_int l2 γ hτ).2
theorem chi_cong (l1 : L1) {γ : Mat g ℤ} {N : ℕ} (h : Cong (2 * N) γ 1 ∨ Cong (2 * N) γ (-1)) (m : SymplecticIndex g → ℤ) :
    chi (γ *ᵥ m) = chi m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : MatrixCongruentMod 2 γ 1 := by
    rcases h with h | h
    · exact MatrixCongruentMod.of_dvd h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (MatrixCongruentMod.of_dvd h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : Mat g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : Mat g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (datum l1 hτ).chi_mod]
theorem mark_act (l1 : L1) (l2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) (hχ : ∀ m, chi (γ.1 *ᵥ m) = chi m) :
    Mark (RingEquiv.refl ℂ) τ (act γ.1 τ) fun _ => γ.1 :=
  mark_iff.2 ⟨hτ, (complexStructure_act_int l2 γ hτ).1, thetaDataMarking_refl (SymplecticGroup.mem_iff'.1 γ.2) (th_act l1 l2 γ hτ hχ)⟩

theorem galoisMarkingComposition_holds_of_lemmas (l1 : L1) (l2 : L2) : GaloisMarkingComposition := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => mark_iff.2 ⟨h.src, h'.tgt, (mark_iff.1 h).2.2.trans (mark_iff.1 h').2.2⟩,
    fun γ _ hτ h => mark_act l1 l2 γ hτ (chi_cong l1 (N := 2) h)⟩
theorem galoisMarkingSymplecticCompat_holds_of_lemmas (l1 : L1) (l2 : L2) : GaloisMarkingSymplecticCompat := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := clear_den α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, b1, b2, b3⟩ := key (datum l1 h.src) (datum l1 h'.src) (datum l1 h.tgt) (datum l1 h'.tgt)
    (mark_iff.1 h).2.2 (mark_iff.1 h').2.2 (A := A) hD (toQ_inj (by
      rw [toQ_mul, toQ_mul, toQ_T, toQ_smul, toQ_J, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← toR_toQ, hA, ratMatrixToReal_smul, smul_mul_assoc, mul_smul_comm, (ratAction_mem_siegel_and_intertwines_complexStructure l2 hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • toQ B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← toQ_J, ← toQ_T,
      ← toQ_mul, ← toQ_mul, b1, toQ_smul, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := ratAction_mem_siegel_and_intertwines_complexStructure l2 hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, b2⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (isUnit_det_ratMatrixToReal_of_symplectic hβ)).mul_right_cancel ?_
  rw [← c2, ratMatrixToReal_smul, toR_toQ, smul_mul_assoc, mul_smul_comm, b3]
theorem gal3 (l1 : L1) : GaloisMarkingInverse := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (mark_iff.1 h).2.2.inv (datum l1 h.tgt)
    exact ⟨w, mark_iff.2 ⟨h.tgt, h.src, a⟩, fun N hN => cg_iff.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := clear_den φ
    obtain ⟨Δ, T, a, b, c⟩ := key_end (datum l1 h.src) (datum l1 h.tgt) (mark_iff.1 h).2.2 (φ := A) (by
      rw [← toR_toQ, hA, ratMatrixToReal_smul, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • toQ (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => cg_iff.2 ?_⟩, ?_⟩
    · rw [toQ_smul, toQ_smul, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, rho_smul, rho_smul N Δ (T * _), cg_iff.1 (b N hN)]
    · rw [ratMatrixToReal_smul, toR_toQ, intMatrixCastReal_zsmul]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end SiegelZilberPink.ThetaGaloisAction
