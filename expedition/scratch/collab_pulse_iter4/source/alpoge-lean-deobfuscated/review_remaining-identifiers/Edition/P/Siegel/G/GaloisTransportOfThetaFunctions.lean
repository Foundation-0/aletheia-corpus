/- Reading edition
Develops congruence of integer matrices modulo N, Galois action on roots of unity, and a
structure recording how a field automorphism transports one theta function to another
through compatible integral matrices, including inverses and spans.
-/

import P.Siegel.T.ThetaDatumCharactersAndProducts
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sameValueAt (N : ℕ) (A B : Matrix ι ι ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def rho2 (N : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem reduceMod_apply (N : ℕ) (X : Matrix ι ι ℤ) (i j : ι) : rho2 N X i j = X i j := rfl
theorem reduceMod_transpose (N : ℕ) (X : Matrix ι ι ℤ) : rho2 N Xᵀ = (rho2 N X)ᵀ := rfl
theorem reduceMod_smul (N : ℕ) (n : ℤ) (X : Matrix ι ι ℤ) : rho2 N (n • X) = (n : ZMod N) • rho2 N X := by
  ext i j; rw [reduceMod_apply, Matrix.smul_apply, Matrix.smul_apply, reduceMod_apply]; simp
theorem congr_iff_limMatrix_eq {N : ℕ} {A B : Matrix ι ι ℤ} : sameValueAt N A B ↔ rho2 N A = rho2 N B := by
  simp only [sameValueAt, ← Matrix.ext_iff, reduceMod_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero]
omit [Fintype ι] [DecidableEq ι] in
theorem sameValueAt.of_dvd3 {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : sameValueAt N' A B) (hd : N ∣ N') : sameValueAt N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)
theorem sameValueAt.mul_vec_eq_of_cm_fixed_torsion {N N' e : ℕ} {A B : Matrix ι ι ℤ} (h : sameValueAt N' A B) (hd : e * N ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ integerLattice4 ι) : ∃ v ∈ integerLattice4 ι, hMem8 A *ᵥ y = hMem8 B *ᵥ y + (e : ℂ) • v := by
  choose K hK using h.of_dvd3 hd
  have : A = B + ((e * N : ℕ) : ℤ) • Matrix.of K := by
    ext i j; have := hK i j; rw [Matrix.sub_apply] at this; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply]; linarith
  refine ⟨_, smul_mulVec_mem_lattice (Matrix.of K) hy, ?_⟩
  rw [this, map_add, complexMatrix_smul, add_mulVec, smul_mulVec, smul_smul]; push_cast; rfl
theorem sameValueAt.mulVec_shift_two_mul_level {N N' : ℕ} {A B : Matrix ι ι ℤ} (h : sameValueAt N' A B) (hd : 2 * N ^ 2 ∣ N') {y : ι → ℂ}
    (hy : (N : ℂ) • y ∈ integerLattice4 ι) : ∃ v ∈ integerLattice4 ι, hMem8 A *ᵥ y = hMem8 B *ᵥ y + (2 * N : ℂ) • v := by
  simpa using h.mul_vec_eq_of_cm_fixed_torsion (e := 2 * N) (by rwa [mul_assoc, ← sq]) hy
theorem eq_zero_of_forall_dvd {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h (a.natAbs + 1) (by omega)) (by push_cast; omega)
omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_forall_congruent {A B : Matrix ι ι ℤ} (h : ∀ N, 0 < N → sameValueAt N A B) : A = B := by
  ext i j; exact sub_eq_zero.1 (eq_zero_of_forall_dvd fun N hN => h N hN i j)

theorem exists_galois_root_power (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : 0 < N) : ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := isPrimitiveRoot_exp N hN.ne'
  have e : ex (1 / N) = exp (2 * Real.pi * I / N) := by unfold ex; congr 1; ring
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / N))) (by rw [← map_pow, e, h.pow_eq_one, map_one])
  exact ⟨i, by rw [← hi, ← e, ← zpow_natCast, ← ex_int_mul2]; congr 1; ring⟩
theorem galois_exp_zmul {σ : ℂ ≃+* ℂ} {a b : ℂ} (h : σ (ex a) = ex b) (j : ℤ) : σ (ex (j * a)) = ex (j * b) := by
  rw [ex_int_mul2, ex_int_mul2, map_zpow₀, h]
theorem intCast_eq_of_exp_div_eq {N : ℕ} (hN : 0 < N) {a b : ℤ} (h : ex (a / N) = ex (b / N)) : (a : ZMod N) = b := by
  obtain ⟨n, hn⟩ := ex_eq_exp_value h
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : a = b + n * N := by
    have : (a : ℂ) = b + n * N := by field_simp at hn; linear_combination hn
    exact_mod_cast this
  simp [h2]

structure GaloisThetaTransport (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ thetaTwo2 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop where
  action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧ sameValueAt N ((u N)ᵀ * Ω * u N) (k • Ω)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ integerLattice4 ι →
    σ (Θ y) = κ * thetaTwo2 (hMem8 (u N') *ᵥ y)

variable {Ω : Matrix ι ι ℤ} {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} {σ : ℂ ≃+* ℂ}
  {u : ℕ → Matrix ι ι ℤ}

theorem GaloisThetaTransport.inv2 (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (D : ActionCompatibilityData Ω χ' J' thetaTwo2) :
    ∃ w, GaloisThetaTransport Ω σ.symm thetaTwo2 Θ w ∧ ∀ N, 0 < N → rho2 N (w N) * rho2 N (u N) = 1 ∧ rho2 N (u N) * rho2 N (w N) = 1 := by
  have : ∀ N, ∃ w, 0 < N → rho2 N w * rho2 N (u N) = 1 ∧ rho2 N (u N) * rho2 N w = 1 ∧
      ∃ k : ℤ, σ.symm (ex (1 / N)) = ex (k / N) ∧ sameValueAt N (wᵀ * Ω * w) (k • Ω) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    obtain ⟨k, hk, hu⟩ := h.mul N hN
    obtain ⟨k', hk'⟩ := exists_galois_root_power σ.symm hN
    have hInvMul : (k' : ZMod N) * k = 1 := by
      have := galois_exp_zmul hk k'
      rw [mul_one_div, ← hk', RingEquiv.apply_symm_apply] at this
      have := intCast_eq_of_exp_div_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
      push_cast at this; exact this.symm
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, reduceMod_transpose, reduceMod_smul] at hu
    have hSqNegOne : rho2 N Ω * rho2 N Ω = -1 := by rw [← map_mul, D.form.sq]; simp
    have h1 : rho2 N ((-k') • (Ω * ((u N)ᵀ * Ω))) * rho2 N (u N) = 1 := by
      rw [reduceMod_smul, map_mul, map_mul, reduceMod_transpose, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, hSqNegOne, smul_smul]
      simp [hInvMul]
    refine ⟨_, fun _ => ⟨h1, mul_eq_one_comm.1 h1, k', hk', ?_⟩⟩
    replace h1 := mul_eq_one_comm.1 h1
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, reduceMod_transpose, reduceMod_smul N k']
    generalize rho2 N ((-k') • (Ω * ((u N)ᵀ * Ω))) = W at h1 ⊢
    calc Wᵀ * rho2 N Ω * W = (k' : ZMod N) • (Wᵀ * ((k : ZMod N) • rho2 N Ω) * W) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, hInvMul, one_smul]
      _ = (k' : ZMod N) • ((rho2 N (u N) * W)ᵀ * rho2 N Ω * (rho2 N (u N) * W)) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  choose w hw using this
  obtain ⟨κ, hκ, hWitness⟩ := h.val
  refine ⟨w, ⟨fun N N' hN' hd => ?_, fun N hN => (hw N hN).2.2, σ.symm κ⁻¹, by simpa using hκ,
    fun N N' hN' hd y hy => ?_⟩, fun N hN => ⟨(hw N hN).1, (hw N hN).2.1⟩⟩
  · have hN := Nat.pos_of_dvd_of_pos hd hN'
    have h1 : sameValueAt N' (u N' * w N') 1 := congr_iff_limMatrix_eq.2 (by simpa using (hw N' hN').2.1)
    have h2 := congr_iff_limMatrix_eq.1 (h1.of_dvd3 hd)
    rw [map_mul, map_one, ← congr_iff_limMatrix_eq.1 (h.action_entry_compatible N N' hN' hd)] at h2
    rw [congr_iff_limMatrix_eq, ← mul_one (rho2 N (w N)), ← h2, ← mul_assoc, (hw N hN).1, one_mul]
  · have h1 : sameValueAt N' (u N' * w N') 1 := congr_iff_limMatrix_eq.2 (by simpa using (hw N' hN').2.1)
    obtain ⟨v, hv', e⟩ := h1.mulVec_shift_two_mul_level hd hy
    have := hWitness N N' hN' hd _ (smul_mulVec_mem_lattice (w N') hy)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec, D.remaining_condition hy hv'] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]

theorem GaloisThetaTransport.galois_exp_pairing (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) {N N' : ℕ} (hN' : 0 < N') (hd : 2 * N ^ 2 ∣ N') {x y : ι → ℂ}
    (hx : (N : ℂ) • x ∈ integerLattice4 ι) (hy : (N : ℂ) • y ∈ integerLattice4 ι) :
    σ (ex (-logDeriv2 Ω x y / 2)) = ex (-logDeriv2 Ω (hMem8 (u N') *ᵥ x) (hMem8 (u N') *ᵥ y) / 2) := by
  obtain ⟨k, hk, hu⟩ := h.mul N' hN'
  obtain ⟨v, hWitness, e⟩ := hu.mulVec_shift_two_mul_level hd hy
  obtain ⟨n, hn⟩ := form_lattice_eq_int Ω hx hy
  obtain ⟨n', hn'⟩ := form_lattice_eq_int 1 hx hWitness
  obtain ⟨c, hc⟩ := hd
  have h0 : (N' : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc' : (N' : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [form_smul_left, form_smul_right] at hn
  have h1 : -logDeriv2 Ω x y / 2 = (-(n * c) : ℤ) * (1 / N' : ℂ) := by
    push_cast; field_simp; rw [hc', ← hn]; ring
  rw [h1, galois_exp_zmul hk, form_mulVec_mulVec, ← intToComplex_transpose, ← map_mul, ← map_mul, e, complexMatrix_smul, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  refine ex_add_int2 n' ?_
  simp only [logDeriv2, map_one, one_mulVec, smul_dotProduct, smul_eq_mul] at hn' h1 ⊢
  linear_combination -k * h1 + hn'

def IsTranslationBound (Ω : Matrix ι ι ℤ) (J' : Matrix ι ι ℝ) (σ : ℂ ≃+* ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f' ∈ polarizedHolomorphicSubmodule Ω J', ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ integerLattice4 ι →
    σ (f y) = f' (hMem8 (u N') *ᵥ y) ∧ ∀ v ∈ integerLattice4 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem GaloisThetaTransport.isTranslationBound_translate (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (D : ActionCompatibilityData Ω χ' J' thetaTwo2) {x : ι → ℂ} (hx : IsTorsionPoint x) :
    IsTranslationBound Ω J' σ u (L Ω x Θ) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨κ, -, hWitness⟩ := h.val
  have hx' := smul_mulVec_mem_lattice (u (2 * d ^ 2)) hx
  refine ⟨κ • L Ω (hMem8 (u (2 * d ^ 2)) *ᵥ x) thetaTwo2, Submodule.smul_mem _ _ (translate_mem_thetaSpace D.form D.holomorphic _), d, hd,
    fun N N' h1 h2 h3 y hy => ⟨?_, fun v hWitness => ?_⟩⟩
  · obtain ⟨v, hv', e⟩ := (h.action_entry_compatible _ N' h2 ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h1 2)).trans h3)).mulVec_shift_two_mul_level dvd_rfl hx
    obtain ⟨n, hn⟩ := form_lattice_eq_int Ω hv' (smul_mulVec_mem_lattice (u N') hx)
    rw [translate_apply, map_mul, h.galois_exp_pairing h2 h3 (smul_mem_lattice_of_dvd2 h1 hx) hy,
      hWitness N N' h2 h3 _ (by rw [smul_add]; exact add_mem hy (smul_mem_lattice_of_dvd2 h1 hx)), Pi.smul_apply, translate_apply, e, ← add_assoc,
      mul_smul, D.theta_add_two_smul_lattice (nsmul_mem_lattice d hv'), ← mul_assoc (ex _) (ex _), ← ex_add, mulVec_add, smul_eq_mul, mul_left_comm]
    congr 2
    refine (ex_add_int2 n ?_).symm
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right] at hn ⊢
    linear_combination hn
  · obtain ⟨n, hn⟩ := form_lattice_eq_int Ω (smul_mem_lattice_of_dvd2 h1 hx') hWitness
    rw [Pi.smul_apply, Pi.smul_apply, translate_apply, translate_apply, add_right_comm,
      D.remaining_condition (by rw [smul_add]; exact add_mem hy (smul_mem_lattice_of_dvd2 h1 hx')) hWitness]
    congr 2
    refine (ex_add_int2 n ?_).symm
    simp only [form_add_right, form_smul_left, form_smul_right] at hn ⊢
    linear_combination hn
theorem span_preserves_translation_bound {S : Set ((ι → ℂ) → ℂ)} (T : (ι → ℂ) → ι → ℂ) (hS : ∀ f ∈ S, IsTranslationBound Ω J' σ u fun y => f (T y))
    {f : (ι → ℂ) → ℂ} (hf : f ∈ Submodule.span ℂ S) : IsTranslationBound Ω J' σ u fun y => f (T y) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact hS f h
  | zero => exact ⟨0, zero_mem _, 1, one_pos, by simp⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', add_mem hf' hg', N₀ * N₁, by positivity, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' ((Dvd.intro _ rfl).trans a) b c y hy
    obtain ⟨p', q'⟩ := h' N N' ((Dvd.intro_left _ rfl).trans a) b c y hy
    exact ⟨by simp only [Pi.add_apply, map_add, p, p'], fun v hWitness => by simp only [Pi.add_apply, q v hWitness, q' v hWitness]⟩
  | smul c f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ c • f', Submodule.smul_mem _ _ hf', N₀, h0, fun N N' a b c y hy => ?_⟩
    obtain ⟨p, q⟩ := h N N' a b c y hy
    exact ⟨by simp only [Pi.smul_apply, smul_eq_mul, map_mul, p], fun v hWitness => by simp only [Pi.smul_apply, q v hWitness]⟩

def AgreesModLatticeOnMultiples (b : ℕ → Matrix ι ι ℤ) (t t' : ι → ℂ) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N, 0 < N → N₀ ∣ N → t' - hMem8 (b N) *ᵥ t ∈ integerLattice4 ι
theorem AgreesModLatticeOnMultiples.add {b : ℕ → Matrix ι ι ℤ} {s s' t t' : ι → ℂ} (h : AgreesModLatticeOnMultiples b s s') (h' : AgreesModLatticeOnMultiples b t t') :
    AgreesModLatticeOnMultiples b (s + t) (s' + t') := by
  obtain ⟨N₀, h0, h⟩ := h
  obtain ⟨N₁, h1, h'⟩ := h'
  refine ⟨N₀ * N₁, by positivity, fun N hN a => ?_⟩
  convert add_mem (h N hN ((Dvd.intro _ rfl).trans a)) (h' N hN ((Dvd.intro_left _ rfl).trans a)) using 1
  rw [mulVec_add]; abel
theorem exists_balanced_residue (a : ℤ) {N : ℕ} (hN : 0 < N) : ∃ r : ℤ, (N : ℤ) ∣ r - a ∧ 2 * |r| ≤ N := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  have h3 := Int.emod_add_mul_ediv a N
  by_cases h : 2 * (a % N) ≤ N
  · exact ⟨a % N, ⟨-(a / N), by linarith⟩, by rwa [abs_of_nonneg h1]⟩
  · exact ⟨a % N - N, ⟨-(a / N) - 1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩

theorem ActionCompatibilityData.continuous_level_four_map (D : ActionCompatibilityData Ω χ J Θ) {b : ℕ → Matrix ι ι ℤ} (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (b N) (b N'))
    {G : (ι → ℂ) → ℝ} (hG : Continuous G) (H : ∀ t t', IsTorsionPoint t → IsTorsionPoint t' → AgreesModLatticeOnMultiples b t t' → ‖Θ t'‖ = G t)
    (jet_block_map_eq_top : ∀ t', IsTorsionPoint t' → ∃ t, IsTorsionPoint t ∧ AgreesModLatticeOnMultiples b t t') : ∃ B, ∀ N, 0 < N → sameValueAt N B (b N) := by
  suffices h : ∀ i j, ∃ r : ℤ, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ r - b N i j by
    choose B hB using h
    exact ⟨Matrix.of B, fun N hN i j => hB i j N hN⟩
  intro i j
  have A : ∃ K : ℕ, ∀ (N s : ℕ) (z : ι → ℤ), 0 < N → s * (K + 1) ≤ N → (∀ i, (N : ℤ) ∣ z i - b N i j * s) →
      (∀ i, 2 * |z i| ≤ N) → ∀ i, 4 * |z i| < N := by
    by_contra! h
    choose N s z hN hs hz hz' l hl using h
    have hNPos : ∀ K, (0 : ℝ) < N K := fun K => by exact_mod_cast hN K
    let p : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • matrixCentralizer (z K)
    let t : ℕ → ι → ℂ := fun K => (N K : ℂ)⁻¹ • matrixCentralizer (Pi.single j (s K))
    have hpq : ∀ K, IsTorsionPoint (p K) := fun K => (isRational_of_mem_lattice (cast_mem_lattice _)).isBetweenAt_of_affine (hN K)
    have hT : ∀ K, IsTorsionPoint (t K) := fun K => (isRational_of_mem_lattice (cast_mem_lattice _)).isBetweenAt_of_affine (hN K)
    have hpn : ∀ K i, ‖p K i‖ = ((|z K i| : ℤ) : ℝ) / N K := fun K i => by
      simp [p, intVecToComplex_apply, div_eq_inv_mul]
    have hp1 : ∀ K, p K ∈ Metric.closedBall (0 : ι → ℂ) (1 / 2) := fun K => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have : (2 : ℝ) * ((|z K i| : ℤ) : ℝ) ≤ N K := by exact_mod_cast hz' K i
      rw [hpn, div_le_iff₀ (hNPos K)]; linarith
    have hp2 : ∀ K, 1 / 4 ≤ ‖p K‖ := fun K => by
      refine le_trans ?_ (norm_le_pi_norm _ (l K))
      have : (N K : ℝ) ≤ 4 * ((|z K (l K)| : ℤ) : ℝ) := by exact_mod_cast hl K
      rw [hpn, le_div_iff₀ (hNPos K)]; linarith
    have hgr : ∀ K, AgreesModLatticeOnMultiples b (t K) (p K) := fun K => by
      have h0 : (N K : ℂ) ≠ 0 := by exact_mod_cast (hN K).ne'
      refine ⟨N K, hN K, fun N' hN' hd => ?_⟩
      obtain ⟨v, hWitness, e⟩ := (action_entry_compatible _ _ hN' hd).mul_vec_eq_of_cm_fixed_torsion (e := 1) (N := N K) (by simp) (y := t K)
        (by simp only [t, smul_inv_smul₀ h0]; exact cast_mem_lattice _)
      choose k hk using hz K
      have : p K - hMem8 (b (N K)) *ᵥ t K = matrixCentralizer k := by
        simp only [p, t]
        rw [mulVec_smul, intToComplex_mulVec_cast, ← smul_sub, ← map_sub, inv_smul_eq_iff₀ h0, ← Int.cast_natCast (R := ℂ) (N K), ← intVecToComplex_zsmul]
        congr 1; ext i; simpa using hk i
      convert add_mem (cast_mem_lattice k) hWitness using 1
      rw [← this, e, Nat.cast_one, one_smul]; abel
    have ht : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : (s K : ℝ) * (K + 1) ≤ N K := by exact_mod_cast hs K
      have h2 : (s K : ℝ) / N K ≤ 1 / (K + 1) := by rw [div_le_div_iff₀ (hNPos K) (by positivity)]; linarith
      by_cases h : i = j
      · subst h; simpa [t, intVecToComplex_apply, div_eq_inv_mul] using h2
      · simp [t, intVecToComplex_apply, h]; positivity
    obtain ⟨q, hq, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) (1 / 2)).tendsto_subseq hp1
    have hNormGe : 1 / 4 ≤ ‖q‖ := ge_of_tendsto' hlim.norm fun K => hp2 _
    have hqr : IsRealValued q := fun i =>
      tendsto_nhds_unique ((continuous_im.tendsto _).comp (tendsto_pi_nhds.1 hlim i))
        (tendsto_const_nhds.congr fun K => ((hpq (φ K)).taggedConsistencyRows i).symm)
    have hQZero : q = 0 := by
      ext i
      obtain ⟨n, hn⟩ := D.real_period_integral hqr (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := jet_block_map_eq_top y hy
        have h1 := ((D.holomorphic.1.1.tendsto _).comp (hlim.const_add y)).norm
        have h2 := (hG.tendsto _).comp ((ht.comp hφ.tendsto_atTop).const_add x)
        rw [add_zero, ← H _ _ hx hy hxy] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun K =>
          (H _ _ (hx.add (hT _)) (hy.add (hpq _)) (hxy.add (hgr _))).symm)) i
      have h1 := (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 hq)
      rw [hn, norm_intCast] at h1
      have h2 : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [hn, Int.abs_lt_one_iff.1 h2]; simp
    rw [hQZero, norm_zero] at hNormGe; linarith
  obtain ⟨K, A⟩ := A
  have B : ∀ N : ℕ, 0 < N → ∃ r ∈ Finset.Icc (-(K : ℤ)) K, (N : ℤ) ∣ r - b N i j := fun N hN => by
    have hN' : 0 < N * (K + 1) := by positivity
    choose r hr hr' using fun i => exists_balanced_residue (b (N * (K + 1)) i j) hN'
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
    have h3 := action_entry_compatible N _ hN' (Dvd.intro _ rfl) i j
    have h4 := (Int.natCast_dvd_natCast.2 (Dvd.intro (K + 1) rfl : N ∣ _)).trans (hr i)
    have := dvd_sub h4 h3
    rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  by_contra! h
  choose N hN hN' using h
  have hp : 0 < ∏ r ∈ Finset.Icc (-(K : ℤ)) K, N r := Finset.prod_pos fun r _ => hN r
  obtain ⟨r, hr, h⟩ := B _ hp
  have hd := Finset.dvd_prod_of_mem N hr
  apply hN' r
  have := dvd_sub ((Int.natCast_dvd_natCast.2 hd).trans h) (action_entry_compatible _ _ hp hd i j)
  rwa [Matrix.sub_apply, sub_sub_sub_cancel_right] at this

end Siegel2.GaloisActionOnDomainPoints
