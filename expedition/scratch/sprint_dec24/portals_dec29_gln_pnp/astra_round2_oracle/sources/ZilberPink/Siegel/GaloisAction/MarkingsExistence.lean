import ZilberPink.Siegel.GaloisAction.TransformationLaw
import ZilberPink.Siegel.GaloisAction.ThetaConstantRelations
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def ThetaPointConjugateUpToTwist : Prop := ∀ g, Lev fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegel g, ∃ τ' ∈ siegel g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : SymplecticIndex g → ℤ, σ (th τ fun i => (y i : ℚ) / L) =
      κ * th τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : Mat g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem sig_dvd {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := sig_pow h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem diagonalTwist_mul (a b : ℤ) : dg g a * dg g b = dg g (a * b) := by simp [dg, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem Cg_dg_of_cast_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : MatrixCongruentMod N (dg g a) (dg g b) := by
  have : rho N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = rho N (b • 1) := by rw [rho_smul, rho_smul, h]
  rw [cg_iff]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem transpose_diagonalTwist_mul_J_mul (k : ℤ) : (dg g k)ᵀ * J (Fin g) ℤ * dg g k = k • J (Fin g) ℤ := by
  simp [dg, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem diagonalBlock_mul_congruent_one {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : MatrixCongruentMod N (dg g k * dg g k') 1 := by
  rw [diagonalTwist_mul, ← diagonalTwist_one]
  have := sig_pow h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact Cg_dg_of_cast_eq (ex_div_eq hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem complexTheta_neg (τ : Pt g) (y : SymplecticIndex g → ℂ) : thC τ (-y) = thC τ y := by
  rw [thC, thC, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem thetaNull_eq_complexTheta (M : ℕ) (τ : Pt g) (c : LevelCharacteristic g M) : thetaNull₂ M τ c = thC τ ((M : ℂ)⁻¹ • cz fun i => (c i : ℕ)) := by
  rw [← th_div, thetaNull₂]; simp
theorem lev_mem {M : ℕ} (hM : 0 < M) (m : SymplecticIndex g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • cz m ∈ IntegralVectors (SymplecticIndex g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact cz_mem_integralVectors m

theorem gal1 (l1 : L1) (l2 : L2) (hB : ThetaBaseExists) (hC : ThetaPointConjugateUpToTwist) : GaloisMarkingExists := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have hLL : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have hLL2 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hLL h) 2)
  have hL1 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => sig_root σ (hL2 n)
  have : ∀ n, ∃ t ∈ siegel g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ IntegralVectors (SymplecticIndex g) →
      σ (thC τ y) = s * thC t (mc (dg g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [th_div, th_div, ← mc_mulVec_cz, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs hv using this
  have : ∀ n, ∃ δ : Mat g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ MatrixCongruentMod (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, thC (t (n + 1)) y = κ * thC (t n) (mc δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := sig_root σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ IntegralVectors (SymplecticIndex g) → σ (thC τ (mc (dg g k') *ᵥ z)) = s m * thC (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (diagonalBlock_mul_congruent_one (hL2 n) (sig_dvd (hL2 m) (hLL2 hm) (hk m)) hk').exists_mulVec_eq_add_smul_of_congruent dvd_rfl hz
        rw [hv m _ (smul_intMatrix_mulVec_mem_integralVectors _ (smul_mem_integralVectors_of_dvd (hLL hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (datum l1 (ht m)).per hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, thetaNull_eq_complexTheta, thetaNull_eq_complexTheta, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (lev_mem (hL n) _), a (n + 1) n.le_succ _ (lev_mem (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := th_act l1 l2 γ (ht (n + 1)) (chi_cong l1 (B.cong γ hγ))
    rw [← e] at h
    have hsp := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.cong γ hγ with c | c
    · exact ⟨γ.1, hsp, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using hsp, cg_iff.2 (by rw [map_neg, cg_iff.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, complexTheta_neg, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → Mat g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have P1 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, thC (t n) y = c * thC (t 0) (mc (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → Mat g ℤ := fun n => P n * dg g (k n)
  have v1 : ∀ a b, a ≤ b → MatrixCongruentMod (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : rho (2 * Lv a) (P a) = rho (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, cg_iff.1 ((d2 b).of_dvd (Nat.mul_dvd_mul_left 2 (hLL h))), map_one, mul_one]
    have h2 := (Cg_dg_of_cast_eq (g := g) (ex_div_eq (hL2 a) ((hk a).symm.trans (sig_dvd (hL2 b) (hLL2 h) (hk b))))).of_dvd (hL1 a)
    rw [cg_iff, map_mul, map_mul, h1, cg_iff.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ IntegralVectors (SymplecticIndex g) → σ (thC τ y) = s 0 * thC (t 0) (mc (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := P1 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ IntegralVectors (SymplecticIndex g) → σ (thC τ y) = s n * c * thC (t 0) (mc (v n) *ᵥ y) := fun y hy => by
      rw [hv n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.chi τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [thetaNull_eq_complexTheta, ← map_ne_zero σ] at h0
    have hy := lev_mem hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).exists_mulVec_eq_add_smul_of_congruent (N := M) (by simp [Lv]) hy
    have a1 := hv 0 _ (smul_mem_integralVectors_of_dvd (hML 0) hy)
    have a2 := a _ (smul_mem_integralVectors_of_dvd (hML n) hy)
    rw [← one_mul (dg g (k 0)), ← P0, e, (datum l1 (ht 0)).per (smul_intMatrix_mulVec_mem_integralVectors _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let ix : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have i1 : ∀ N, 0 < N → N ∣ 2 * Lv (ix N) := fun N hN => by
    simp only [ix]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (ix N), mark_iff.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (ix N),
    sig_dvd (hL2 _) ((i1 N hN).trans (hL1 _)) (hk _), cg_iff.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (smul_mem_integralVectors_of_dvd ?_ hy)⟩, k 0, by simp [ix, v, P0, dg], ?_⟩
  · rcases le_total (ix N) (ix N') with h | h
    · exact (v1 _ _ h).of_dvd (i1 N (Nat.pos_of_dvd_of_pos b a))
    · exact cg_iff.2 (cg_iff.1 ((v1 _ _ h).of_dvd (b.trans (i1 N' a)))).symm
  · calc _ = (dg g (k (ix N)))ᵀ * ((P (ix N))ᵀ * J (Fin g) ℤ * P (ix N)) * dg g (k (ix N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(P1 _).1, transpose_diagonalTwist_mul_J_mul]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (i1 N' a)))
  · have := sig_dvd (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (hL1 0)) (hk 0)
    exact_mod_cast this

theorem exists_marking_congruent_mod (l1 : L1) (l2 : L2) (h1 : GaloisMarkingExists) (τ τ' : Pt g) (u : ℕ → Mat g ℤ) (h : Mark σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : Pt g) (hτ₁ : τ₁ ∈ siegel g) : ∃ τ₁' u₁, Mark σ τ₁ τ₁' u₁ ∧ Cong N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, b1, b2, b3⟩ := key (datum l1 h.src) (datum l1 h.src) (datum l1 m.tgt) (datum l1 h.tgt)
    (mark_iff.1 m).2.2 (mark_iff.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace b1 : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using b1
  obtain ⟨w, mw, hw⟩ := (mark_iff.1 m).2.2.inv (datum l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (mw.trans (mark_iff.1 h).2.2).val
  have hχ := chi_of_comp (datum l1 m.tgt) (datum l1 h.tgt) b1 (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : MatrixCongruentMod (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := cg_iff.2 (by
      rw [map_mul, ← mul_one (u _), cg_iff.1 (b2 _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, ez⟩ := this.exists_mulVec_eq_add_smul_of_congruent dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [ez, (datum l1 h.tgt).per (smul_intMatrix_mulVec_mem_integralVectors _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (galoisMarkingComposition_holds_of_lemmas l1 l2 g).1 _ _ _ _ _ _ _ m₁ (mark_act l1 l2 ⟨B, SymplecticGroup.mem_iff'.2 b1⟩ m₁.tgt hχ),
    cg_iff.2 ?_⟩
  have a := (Cg_dg_of_cast_eq (g := g) (ex_div_eq hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).of_dvd hd
  rw [← mul_one (u N), cg_iff.1 (b2 N hN), map_mul, map_mul, cg_iff.1 (m.coh N _ hM2 hd), cg_iff.1 (m₁.coh N _ hM2 hd),
    e, e₁]
  exact congrArg _ (cg_iff.1 a)

theorem th_shift (τ : Pt g) (y : SymplecticIndex g → ℚ) (m : SymplecticIndex g → ℤ) : th τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * th τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + cz m := by ext i; simp [cz_apply_eq_intCast]
  rw [th_eq, th_eq, this, complexTheta_add_intVector, chi, ← ex_add, om_J_eq_dotProduct]
  congr 2
  simp only [dotProduct, cz_apply_eq_intCast, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem th_levels (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (thForms M : Set (Pt g → ℂ)) ⊆ thForms M' ∧ stab g M' ≤ stab g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : LevelCharacteristic g M → LevelCharacteristic g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, thetaNull₂ (M * e) τ ∘ φ = thetaNull₂ M τ := fun τ => by
    ext c; simp only [thetaNull₂, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end SiegelZilberPink.ThetaGaloisAction
