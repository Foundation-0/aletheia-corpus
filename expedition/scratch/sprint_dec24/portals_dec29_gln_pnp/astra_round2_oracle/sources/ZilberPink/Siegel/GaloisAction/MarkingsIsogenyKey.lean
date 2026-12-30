import ZilberPink.Siegel.GaloisAction.ThetaDatum
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def MatrixCongruentMod (N : ℕ) (A B : Matrix ι ι ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def rho (N : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem rho_apply (N : ℕ) (X : Matrix ι ι ℤ) (i j : ι) : rho N X i j = X i j := rfl
theorem rho_T (N : ℕ) (X : Matrix ι ι ℤ) : rho N Xᵀ = (rho N X)ᵀ := rfl
theorem rho_smul (N : ℕ) (n : ℤ) (X : Matrix ι ι ℤ) : rho N (n • X) = (n : ZMod N) • rho N X := by
  ext i j; rw [rho_apply, Matrix.smul_apply, Matrix.smul_apply, rho_apply]; simp
theorem cg_iff {N : ℕ} {A B : Matrix ι ι ℤ} : MatrixCongruentMod N A B ↔ rho N A = rho N B := by
  simp only [MatrixCongruentMod, ← Matrix.ext_iff, rho_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem MatrixCongruentMod.of_dvd {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : MatrixCongruentMod N' A B) (hd : N ∣ N') : MatrixCongruentMod N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)
theorem MatrixCongruentMod.vec {N N' e : ℕ} {A B : Matrix ι ι ℤ} (h : MatrixCongruentMod N' A B) (hd : e * N ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ IntegralVectors ι) : ∃ v ∈ IntegralVectors ι, mc A *ᵥ y = mc B *ᵥ y + (e : ℂ) • v := by
  choose K hK using h.of_dvd hd
  have : A = B + ((e * N : ℕ) : ℤ) • Matrix.of K := by
    ext i j; have := hK i j; rw [Matrix.sub_apply] at this; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]; linarith
  refine ⟨_, smul_intMatrix_mulVec_mem_integralVectors (Matrix.of K) hy, ?_⟩
  rw [this, map_add, mc_smul, add_mulVec, smul_mulVec, smul_smul]; push_cast; rfl
theorem MatrixCongruentMod.exists_mulVec_eq_add_smul_of_congruent {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : MatrixCongruentMod N' A B) (hd : 2 * N ^ 2 ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ IntegralVectors ι) : ∃ v ∈ IntegralVectors ι, mc A *ᵥ y = mc B *ᵥ y + (2 * N : ℂ) • v := by
  simpa using h.vec (e := 2 * N) (by rwa [mul_assoc, ← sq]) hy
theorem int_all {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h (a.natAbs + 1) (by omega)) (by push_cast; omega)
omit [Fintype ι] [DecidableEq ι] in
theorem cg_all {A B : Matrix ι ι ℤ} (h : ∀ N, 0 < N → MatrixCongruentMod N A B) : A = B := by
  ext i j; exact sub_eq_zero.1 (int_all fun N hN => h N hN i j)

theorem sig_root (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : 0 < N) : ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := isPrimitiveRoot_exp N hN.ne'
  have e : ex (1 / N) = exp (2 * Real.pi * I / N) := by unfold ex; congr 1; ring
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / N))) (by rw [← map_pow, e, h.pow_eq_one, map_one])
  exact ⟨i, by rw [← hi, ← e, ← zpow_natCast, ← ex_zpow]; congr 1; ring⟩
theorem sig_pow {σ : ℂ ≃+* ℂ} {a b : ℂ} (h : σ (ex a) = ex b) (j : ℤ) : σ (ex (j * a)) = ex (j * b) := by
  rw [ex_zpow, ex_zpow, map_zpow₀, h]
theorem ex_div_eq {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : ex (a / N) = ex (b / N)) : (a : ZMod N) = b := by
  obtain ⟨n, hn⟩ := ex_eq h
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : a = b + n * N := by
    have : (a : ℂ) = b + n * N := by field_simp at hn; linear_combination hn
    exact_mod_cast this
  simp [h2]

structure ThetaDataMarking (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ Θ' : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop where
  coh : ∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ MatrixCongruentMod N ((u N)ᵀ * Ω * u N) (k • Ω)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ IntegralVectors ι →
    σ (Θ y) = κ * Θ' (mc (u N') *ᵥ y)

variable {Ω : Matrix ι ι ℤ} {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ Θ' : (ι → ℂ) → ℂ} {σ : ℂ ≃+* ℂ}
  {u : ℕ → Matrix ι ι ℤ}

theorem ThetaDataMarking.inv (h : ThetaDataMarking Ω σ Θ Θ' u) (D : Datum Ω χ' J' Θ') :
    ∃ w, ThetaDataMarking Ω σ.symm Θ' Θ w ∧ ∀ N, 0 < N → rho N (w N) * rho N (u N) = 1 ∧ rho N (u N) * rho N (w N) = 1 := by
  have : ∀ N, ∃ w, 0 < N → rho N w * rho N (u N) = 1 ∧ rho N (u N) * rho N w = 1 ∧
      ∃ k : ℤ, σ.symm (ex (1 / N)) = ex (k / N) ∧ MatrixCongruentMod N (wᵀ * Ω * w) (k • Ω) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    obtain ⟨k, hk, hu⟩ := h.mul N hN
    obtain ⟨k', hk'⟩ := sig_root σ.symm hN
    have hkk : (k' : ZMod N) * k = 1 := by
      have := sig_pow hk k'
      rw [mul_one_div, ← hk', RingEquiv.apply_symm_apply] at this
      have := ex_div_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
      push_cast at this; exact this.symm
    rw [cg_iff, map_mul, map_mul, rho_T, rho_smul] at hu
    have hΩ : rho N Ω * rho N Ω = -1 := by rw [← map_mul, D.form.sq]; simp
    have h1 : rho N ((-k') • (Ω * ((u N)ᵀ * Ω))) * rho N (u N) = 1 := by
      rw [rho_smul, map_mul, map_mul, rho_T, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, hΩ, smul_smul]
      simp [hkk]
    refine ⟨_, fun _ => ⟨h1, mul_eq_one_comm.1 h1, k', hk', ?_⟩⟩
    replace h1 := mul_eq_one_comm.1 h1
    rw [cg_iff, map_mul, map_mul, rho_T, rho_smul N k']
    generalize rho N ((-k') • (Ω * ((u N)ᵀ * Ω))) = W at h1 ⊢
    calc Wᵀ * rho N Ω * W = (k' : ZMod N) • (Wᵀ * ((k : ZMod N) • rho N Ω) * W) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, hkk, one_smul]
      _ = (k' : ZMod N) • ((rho N (u N) * W)ᵀ * rho N Ω * (rho N (u N) * W)) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  choose w hw using this
  obtain ⟨κ, hκ, hv⟩ := h.val
  refine ⟨w, ⟨fun N N' hN' hd => ?_, fun N hN => (hw N hN).2.2, σ.symm κ⁻¹, by simpa using hκ,
    fun N N' hN' hd y hy => ?_⟩, fun N hN => ⟨(hw N hN).1, (hw N hN).2.1⟩⟩
  · have hN := Nat.pos_of_dvd_of_pos hd hN'
    have h1 : MatrixCongruentMod N' (u N' * w N') 1 := cg_iff.2 (by simpa using (hw N' hN').2.1)
    have h2 := cg_iff.1 (h1.of_dvd hd)
    rw [map_mul, map_one, ← cg_iff.1 (h.coh N N' hN' hd)] at h2
    rw [cg_iff, ← mul_one (rho N (w N)), ← h2, ← mul_assoc, (hw N hN).1, one_mul]
  · have h1 : MatrixCongruentMod N' (u N' * w N') 1 := cg_iff.2 (by simpa using (hw N' hN').2.1)
    obtain ⟨v, hv', e⟩ := h1.exists_mulVec_eq_add_smul_of_congruent hd hy
    have := hv N N' hN' hd _ (smul_intMatrix_mulVec_mem_integralVectors (w N') hy)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec, D.per hy hv'] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]

theorem ThetaDataMarking.conj_exp_neg_half_bilinearForm_eq (h : ThetaDataMarking Ω σ Θ Θ' u) {N N' : ℕ} (hN' : 0 < N') (hd : 2 * N ^ 2 ∣ N') {x y : ι → ℂ}
    (hx : (N : ℂ) • x ∈ IntegralVectors ι) (hy : (N : ℂ) • y ∈ IntegralVectors ι) :
    σ (ex (-om Ω x y / 2)) = ex (-om Ω (mc (u N') *ᵥ x) (mc (u N') *ᵥ y) / 2) := by
  obtain ⟨k, hk, hu⟩ := h.mul N' hN'
  obtain ⟨v, hv, e⟩ := hu.exists_mulVec_eq_add_smul_of_congruent hd hy
  obtain ⟨n, hn⟩ := exists_int_bilinearForm_of_mem_integralVectors Ω hx hy
  obtain ⟨n', hn'⟩ := exists_int_bilinearForm_of_mem_integralVectors 1 hx hv
  obtain ⟨c, hc⟩ := hd
  have h0 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc' : (N' : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [bilinearForm_smul_left, om_smul_right₂] at hn
  have h1 : -om Ω x y / 2 = (-(n * c) : ℤ) * (1 / N' : ℂ) := by
    push_cast; field_simp; rw [hc', ← hn]; ring
  rw [h1, sig_pow hk, bilinearForm_mulVec_mulVec, ← mc_T, ← map_mul, ← map_mul, e, mc_smul, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  refine ex_congr n' ?_
  simp only [om, map_one, one_mulVec, smul_dotProduct, smul_eq_mul] at hn' h1 ⊢
  linear_combination -k * h1 + hn'

def Rel (Ω : Matrix ι ι ℤ) (J' : Matrix ι ι ℝ) (σ : ℂ ≃+* ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f' ∈ HolomorphicForComplexStructure Ω J', ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ IntegralVectors ι →
    σ (f y) = f' (mc (u N') *ᵥ y) ∧ ∀ v ∈ IntegralVectors ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem ThetaDataMarking.rel_L (h : ThetaDataMarking Ω σ Θ Θ' u) (D : Datum Ω χ' J' Θ') {x : ι → ℂ} (hx : IsRationalVector₂ x) :
    Rel Ω J' σ u (L Ω x Θ) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨κ, -, hv⟩ := h.val
  have hx' := smul_intMatrix_mulVec_mem_integralVectors (u (2 * d ^ 2)) hx
  refine ⟨κ • L Ω (mc (u (2 * d ^ 2)) *ᵥ x) Θ', Submodule.smul_mem _ _ (translationOperator_mem_functionSpace D.form D.hol _), d, hd,
    fun N N' h1 h2 h3 y hy => ⟨?_, fun v hv => ?_⟩⟩
  · obtain ⟨v, hv', e⟩ := (h.coh _ N' h2 ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h1 2)).trans h3)).exists_mulVec_eq_add_smul_of_congruent dvd_rfl hx
    obtain ⟨n, hn⟩ := exists_int_bilinearForm_of_mem_integralVectors Ω hv' (smul_intMatrix_mulVec_mem_integralVectors (u N') hx)
    rw [L_apply, map_mul, h.conj_exp_neg_half_bilinearForm_eq h2 h3 (smul_mem_integralVectors_of_dvd h1 hx) hy,
      hv N N' h2 h3 _ (by rw [smul_add]; exact add_mem hy (smul_mem_integralVectors_of_dvd h1 hx)), Pi.smul_apply, L_apply, e, ← add_assoc,
      mul_smul, D.law2 (natCast_smul_mem_integralVectors d hv'), ← mul_assoc (ex _) (ex _), ← ex_add, mulVec_add, smul_eq_mul, mul_left_comm]
    congr 2
    refine (ex_congr n ?_).symm
    simp only [om_add_left₂, om_add_right₂, bilinearForm_smul_left, om_smul_right₂] at hn ⊢
    linear_combination hn
  · obtain ⟨n, hn⟩ := exists_int_bilinearForm_of_mem_integralVectors Ω (smul_mem_integralVectors_of_dvd h1 hx') hv
    rw [Pi.smul_apply, Pi.smul_apply, L_apply, L_apply, add_right_comm,
      D.per (by rw [smul_add]; exact add_mem hy (smul_mem_integralVectors_of_dvd h1 hx')) hv]
    congr 2
    refine (ex_congr n ?_).symm
    simp only [om_add_right₂, bilinearForm_smul_left, om_smul_right₂] at hn ⊢
    linear_combination hn
theorem rel_span {S : Set ((ι → ℂ) → ℂ)} (T : (ι → ℂ) → ι → ℂ) (hS : ∀ f ∈ S, Rel Ω J' σ u fun y => f (T y))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ Submodule.span ℂ S) : Rel Ω J' σ u fun y => f (T y) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => exact ⟨0, zero_mem _, 1, one_pos, by simp⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', add_mem hf' hg', N₀ * N₁, by positivity, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' ((Dvd.intro _ rfl).trans a) b c y hy
    obtain ⟨p', q'⟩ := h' N N' ((Dvd.intro_left _ rfl).trans a) b c y hy
    exact ⟨by simp only [Pi.add_apply, map_add, p, p'], fun v hv => by simp only [Pi.add_apply, q v hv, q' v hv]⟩
  | smul c f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ c • f', Submodule.smul_mem _ _ hf', N₀, h0, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' a b c y hy
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul, p], fun v hv => by simp only [Pi.smul_apply, q v hv]⟩

def MarkingGraph (b : ℕ → Matrix ι ι ℤ) (t t' : ι → ℂ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N, 0 < N → N₀ ∣ N → t' - mc (b N) *ᵥ t ∈ IntegralVectors ι
theorem MarkingGraph.add {b : ℕ → Matrix ι ι ℤ} {s s' t t' : ι → ℂ} (h : MarkingGraph b s s') (h' : MarkingGraph b t t') :
    MarkingGraph b (s + t) (s' + t') := by
  obtain ⟨N₀, h0, h⟩ := h
  obtain ⟨N₁, h1, h'⟩ := h'
  refine ⟨N₀ * N₁, by positivity, fun N hN a => ?_⟩
  convert add_mem (h N hN ((Dvd.intro _ rfl).trans a)) (h' N hN ((Dvd.intro_left _ rfl).trans a)) using 1
  rw [mulVec_add]; abel
theorem small_rep (a : ℤ) {N : ℕ} (hN : 0 < N) : ∃ r : ℤ, (N : ℤ) ∣ r - a ∧ 2 * |r| ≤ N := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  have h3 := Int.emod_add_mul_ediv a N
  by_cases h : 2 * (a % N) ≤ N
  · exact ⟨a % N, ⟨-(a / N), by linarith⟩, by rwa [abs_of_nonneg h1]⟩
  · exact ⟨a % N - N, ⟨-(a / N) - 1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

theorem Datum.cont (D : Datum Ω χ J Θ) {b : ℕ → Matrix ι ι ℤ} (coh : ∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod N (b N) (b N'))
    {G : (ι → ℂ) → ℝ} (hG : Continuous G) (H : ∀ t t', IsRationalVector₂ t → IsRationalVector₂ t' → MarkingGraph b t t' → ‖Θ t'‖ = G t)
    (onto : ∀ t', IsRationalVector₂ t' → ∃ t, IsRationalVector₂ t ∧ MarkingGraph b t t') : ∃ B, ∀ N, 0 < N → MatrixCongruentMod N B (b N) := by
  suffices h : ∀ i j, ∃ r : ℤ, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ r - b N i j by
    choose B hB using h
    exact ⟨Matrix.of B, fun N hN i j => hB i j N hN⟩
  intro i j
  have A : ∃ K : ℕ, ∀ (N s : ℕ) (z : ι → ℤ), 0 < N → s * (K + 1) ≤ N → (∀ i, (N : ℤ) ∣ z i - b N i j * s) →
      (∀ i, 2 * |z i| ≤ N) → ∀ i, 4 * |z i| < N := by
    by_contra! h
    choose N s z hN hs hz hz' l hl using h
    have hNr : ∀ K, (0 : ℝ) < N K := fun K => by exact_mod_cast hN K
    let p : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • cz (z K)
    let t : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • cz (Pi.single j (s K))
    have hpq : ∀ K, IsRationalVector₂ (p K) := fun K => (QQ_of_mem_ZZ (cz_mem_integralVectors _)).div (hN K)
    have htq : ∀ K, IsRationalVector₂ (t K) := fun K => (QQ_of_mem_ZZ (cz_mem_integralVectors _)).div (hN K)
    have hpn : ∀ K i, ‖p K i‖ = ((|z K i| : ℤ) : ℝ) / N K := fun K i => by
      simp [p, cz_apply_eq_intCast, div_eq_inv_mul]
    have hp1 : ∀ K, p K ∈ Metric.closedBall (0 : ι → ℂ) (1 / 2) := fun K => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (2 : ℝ) * ((|z K i| : ℤ) : ℝ) ≤ N K := by exact_mod_cast hz' K i
      rw [hpn, div_le_iff₀ (hNr K)]; linarith
    have hp2 : ∀ K, 1 / 4 ≤ ‖p K‖ := fun K => by
      refine le_trans ?_ (norm_le_pi_norm _ (l K))
      have : (N K : ℝ) ≤ 4 * ((|z K (l K)| : ℤ) : ℝ) := by exact_mod_cast hl K
      rw [hpn, le_div_iff₀ (hNr K)]; linarith
    have hgr : ∀ K, MarkingGraph b (t K) (p K) := fun K => by
      have h0 : (N K : ℂ) ≠ 0 := by exact_mod_cast (hN K).ne'
      refine ⟨N K, hN K, fun N' hN' hd => ?_⟩
      obtain ⟨v, hv, e⟩ := (coh _ _ hN' hd).vec (e := 1) (N := N K) (by simp) (y := t K)
        (by simp only [t, smul_inv_smul₀ h0]; exact cz_mem_integralVectors _)
      choose k hk using hz K
      have : p K - mc (b (N K)) *ᵥ t K = cz k := by
        simp only [p, t]
        rw [mulVec_smul, mc_mulVec_cz, ← smul_sub, ← map_sub, inv_smul_eq_iff₀ h0, ← Int.cast_natCast (R := ℂ) (N K), ← cz_zsmul]
        congr 1; ext i; simpa using hk i
      convert add_mem (cz_mem_integralVectors k) hv using 1
      rw [← this, e, Nat.cast_one, one_smul]; abel
    have ht : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : (s K : ℝ) * (K + 1) ≤ N K := by exact_mod_cast hs K
      have h2 : (s K : ℝ) / N K ≤ 1 / (K + 1) := by rw [div_le_div_iff₀ (hNr K) (by positivity)]; linarith
      by_cases h : i = j
      · subst h; simpa [t, cz_apply_eq_intCast, div_eq_inv_mul] using h2
      · simp [t, cz_apply_eq_intCast, h]; positivity
    obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) (1 / 2)).tendsto_subseq hp1
    have hq2 : 1 / 4 ≤ ‖q‖ := ge_of_tendsto' hlim.norm fun K => hp2 _
    have hqr : IsRealVector₂ q := fun i =>
      tendsto_nhds_unique ((continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hlim i))
        (tendsto_const_nhds.congr fun K => ((hpq (φ K)).rr i).symm)
    have hq0 : q = 0 := by
      ext i
      obtain ⟨n, hn⟩ := D.integral_of_norm_translation_invariant hqr (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := onto y hy
        have h1 := ((D.hol.1.1.tendsto _).comp (hlim.const_add y)).norm
        have h2 := (hG.tendsto _).comp ((ht.comp hφ.tendsto_atTop).const_add x)
        rw [add_zero, ← H _ _ hx hy hxy] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun K =>
          (H _ _ (hx.add (htq _)) (hy.add (hpq _)) (hxy.add (hgr _))).symm)) i
      have h1 := (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 hq)
      rw [hn, norm_intCast] at h1
      have h2 : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [hn, Int.abs_lt_one_iff.1 h2]; simp
    rw [hq0, norm_zero] at hq2; linarith
  obtain ⟨K, A⟩ := A
  have B : ∀ N : ℕ, 0 < N → ∃ r ∈ Finset.Icc (-(K : ℤ)) K, (N : ℤ) ∣ r - b N i j := fun N hN => by
    have hN' : 0 < N * (K + 1) := by positivity
    choose r hr hr' using fun i => small_rep (b (N * (K + 1)) i j) hN'
    have : ∀ s : ℕ, s ≤ N → ∀ i, 4 * (|r i| * s) < (N * (K + 1) : ℕ) := fun s => by
      induction s with
      | zero => intro _ i; simpa using hN
      | succ s ih =>
        intro hs i
        have := A _ (s + 1) (fun i => r i * (s + 1 : ℕ)) hN' (Nat.mul_le_mul_right _ hs)
          (fun i => by rw [← sub_mul]; exact (hr i).mul_right _) (fun i => by
            have h1 := ih (by omega) i
            have h2 := hr' i
            have h3 := abs_nonneg (r i)
            rw [abs_mul, Nat.abs_cast, Nat.cast_succ s]
            rcases s.eq_zero_or_pos with rfl | h
            · simpa using h2
            · have : (1 : ℤ) ≤ s := by exact_mod_cast h
              nlinarith) i
        rwa [abs_mul, Nat.abs_cast] at this
    have h1 := this N le_rfl i
    have h0 : (0 : ℤ) < N := by exact_mod_cast hN
    have h2 : |r i| ≤ K := by
      push_cast at h1
      by_contra! h
      nlinarith [abs_nonneg (r i)]
    refine ⟨r i, Finset.mem_Icc.2 (abs_le.1 h2), ?_⟩
    have h3 := coh N _ hN' (Dvd.intro _ rfl) i j
    have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro (K + 1) rfl : N ∣ _)).trans (hr i)
    have := dvd_sub h4 h3
    rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  by_contra! h
  choose N hN hN' using h
  have hp : 0 < ∏ r ∈ Finset.Icc (-(K : ℤ)) K, N r := Finset.prod_pos fun r _ => hN r
  obtain ⟨r, hr, h⟩ := B _ hp
  have hd := Finset.dvd_prod_of_mem N hr
  apply hN' r
  have := dvd_sub ((Int.natCast_dvd_natCast.2 hd).trans h) (coh _ _ hp hd i j)
  rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this

end SiegelZilberPink.ThetaGaloisAction
