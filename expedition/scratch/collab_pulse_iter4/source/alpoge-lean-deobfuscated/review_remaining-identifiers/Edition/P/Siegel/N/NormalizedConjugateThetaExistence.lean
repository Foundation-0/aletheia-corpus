/- Reading edition
Uses diagonal similitude matrices diag(k·1,1) to normalize Galois conjugates of theta
values, proves congruence and inverse facts, theta evenness and integer translation laws,
and lifts conjugate data to every level.
-/

import P.Siegel.G.GaloisLiftsOfSiegelThetaValues
import P.Siegel.G.GaloisConjugateFourierExpansions
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def DiagonalGaloisThetaExistence : Prop := ∀ g, EventuallyOnPositiveMultiples fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegelProof g, ∃ τ' ∈ siegelProof g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : SymplecticIndex g → ℤ, σ (exceptionRateNNReal τ fun i => (y i : ℚ) / L) =
      κ * exceptionRateNNReal τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : MatrixFamily g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem galois_root_of_dvd {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := galois_exp_zmul h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem scalarBlock_mul (a b : ℤ) : degree4 g a * degree4 g b = degree4 g (a * b) := by simp [degree4, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem congruent_degree_of_zmod_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : sameValueAt N (degree4 g a) (degree4 g b) := by
  have : rho2 N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = rho2 N (b • 1) := by rw [reduceMod_smul, reduceMod_smul, h]
  rw [congr_iff_limMatrix_eq]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem degree_symplectic_similitude (k : ℤ) : (degree4 g k)ᵀ * J (Fin g) ℤ * degree4 g k = k • J (Fin g) ℤ := by
  simp [degree4, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem degree_mul_inverse_congruent_one {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : sameValueAt N (degree4 g k * degree4 g k') 1 := by
  rw [scalarBlock_mul, ← scalarBlock_one]
  have := galois_exp_zmul h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact congruent_degree_of_zmod_eq (intCast_eq_of_exp_div_eq hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem theta_neg (τ : CoordinateFamily g) (y : SymplecticIndex g → ℂ) : complexEquality τ (-y) = complexEquality τ y := by
  rw [complexEquality, complexEquality, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem theta_eq_phase_mul_constant (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) : thetaConstantAtLevel M τ c = complexEquality τ ((M : ℂ)⁻¹ • matrixCentralizer fun i => (c i : ℕ)) := by
  rw [← theta_rational_eq2, thetaConstantAtLevel]; simp
theorem natCast_smul_inv_mem {M : ℕ} (hM : 0 < M) (m : SymplecticIndex g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • matrixCentralizer m ∈ integerLattice4 (SymplecticIndex g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact cast_mem_lattice m

theorem normalized_theta_galois_existence (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hB : ThetaBaseExistence) (hC : DiagonalGaloisThetaExistence) : NormalizedThetaGaloisExistence := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have hLevelDvd2 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have hTwiceLevelSqDvd : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hLevelDvd2 h) 2)
  have hTwiceLevelDvdSq : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => exists_galois_root_power σ (hL2 n)
  have : ∀ n, ∃ t ∈ siegelProof g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ integerLattice4 (SymplecticIndex g) →
      σ (complexEquality τ y) = s * complexEquality t (hMem8 (degree4 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [theta_rational_eq2, theta_rational_eq2, ← intToComplex_mulVec_cast, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs hWitness using this
  have : ∀ n, ∃ δ : MatrixFamily g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ sameValueAt (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, complexEquality (t (n + 1)) y = κ * complexEquality (t n) (hMem8 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := exists_galois_root_power σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ integerLattice4 (SymplecticIndex g) → σ (complexEquality τ (hMem8 (degree4 g k') *ᵥ z)) = s m * complexEquality (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (degree_mul_inverse_congruent_one (hL2 n) (galois_root_of_dvd (hL2 m) (hTwiceLevelSqDvd hm) (hk m)) hk').mulVec_shift_two_mul_level dvd_rfl hz
        rw [hWitness m _ (smul_mulVec_mem_lattice _ (smul_mem_lattice_of_dvd2 (hLevelDvd2 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (theta_datum l1 (ht m)).remaining_condition hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, theta_eq_phase_mul_constant, theta_eq_phase_mul_constant, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (natCast_smul_inv_mem (hL n) _), a (n + 1) n.le_succ _ (natCast_smul_inv_mem (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := theta_transform_exists_scalar l1 routing_lower_bound γ (ht (n + 1)) (ratIndicator_invariant_of_level_two l1 (B.hLiftCongr γ hγ))
    rw [← e] at h
    have hGammaSymplectic := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.hLiftCongr γ hγ with c | c
    · exact ⟨γ.1, hGammaSymplectic, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using hGammaSymplectic, congr_iff_limMatrix_eq.2 (by rw [map_neg, congr_iff_limMatrix_eq.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, theta_neg, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → MatrixFamily g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have hSymplecticTransform : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, complexEquality (t n) y = c * complexEquality (t 0) (hMem8 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → MatrixFamily g ℤ := fun n => P n * degree4 g (k n)
  have v1 : ∀ a b, a ≤ b → sameValueAt (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : rho2 (2 * Lv a) (P a) = rho2 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, congr_iff_limMatrix_eq.1 ((d2 b).of_dvd3 (Nat.mul_dvd_mul_left 2 (hLevelDvd2 h))), map_one, mul_one]
    have h2 := (congruent_degree_of_zmod_eq (g := g) (intCast_eq_of_exp_div_eq (hL2 a) ((hk a).symm.trans (galois_root_of_dvd (hL2 b) (hTwiceLevelSqDvd h) (hk b))))).of_dvd3 (hTwiceLevelDvdSq a)
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, h1, congr_iff_limMatrix_eq.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ integerLattice4 (SymplecticIndex g) → σ (complexEquality τ y) = s 0 * complexEquality (t 0) (hMem8 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := hSymplecticTransform n
    have a : ∀ y, (Lv n : ℂ) • y ∈ integerLattice4 (SymplecticIndex g) → σ (complexEquality τ y) = s n * c * complexEquality (t 0) (hMem8 (v n) *ᵥ y) := fun y hy => by
      rw [hWitness n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.ratIndicator τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [theta_eq_phase_mul_constant, ← map_ne_zero σ] at h0
    have hy := natCast_smul_inv_mem hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).mulVec_shift_two_mul_level (N := M) (by simp [Lv]) hy
    have a1 := hWitness 0 _ (smul_mem_lattice_of_dvd2 (hML 0) hy)
    have a2 := a _ (smul_mem_lattice_of_dvd2 (hML n) hy)
    rw [← one_mul (degree4 g (k 0)), ← P0, e, (theta_datum l1 (ht 0)).remaining_condition (smul_mulVec_mem_lattice _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let levelIndex : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have hDvdTwiceLevel : ∀ N, 0 < N → N ∣ 2 * Lv (levelIndex N) := fun N hN => by
    simp only [levelIndex]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (levelIndex N), compatibleLift_iff_transport.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (levelIndex N),
    galois_root_of_dvd (hL2 _) ((hDvdTwiceLevel N hN).trans (hTwiceLevelDvdSq _)) (hk _), congr_iff_limMatrix_eq.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (smul_mem_lattice_of_dvd2 ?_ hy)⟩, k 0, by simp [levelIndex, v, P0, degree4], ?_⟩
  · rcases le_total (levelIndex N) (levelIndex N') with h | h
    · exact (v1 _ _ h).of_dvd3 (hDvdTwiceLevel N (Nat.pos_of_dvd_of_pos b a))
    · exact congr_iff_limMatrix_eq.2 (congr_iff_limMatrix_eq.1 ((v1 _ _ h).of_dvd3 (b.trans (hDvdTwiceLevel N' a)))).symm
  · calc _ = (degree4 g (k (levelIndex N)))ᵀ * ((P (levelIndex N))ᵀ * J (Fin g) ℤ * P (levelIndex N)) * degree4 g (k (levelIndex N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(hSymplecticTransform _).1, degree_symplectic_similitude]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (hDvdTwiceLevel N' a)))
  · have := galois_root_of_dvd (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (hTwiceLevelDvdSq 0)) (hk 0)
    exact_mod_cast this

theorem exists_lift_at_every_level (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (h1 : NormalizedThetaGaloisExistence) (τ τ' : CoordinateFamily g) (u : ℕ → MatrixFamily g ℤ) (h : GaloisCompatibleData σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : CoordinateFamily g) (hτ₁ : τ₁ ∈ siegelProof g) : ∃ τ₁' u₁, GaloisCompatibleData σ τ₁ τ₁' u₁ ∧ CongruentMod N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, hScaledSizeBound, hTagCapacityBound, hFirstIndexCardBound⟩ := change_support_weight_bound (theta_datum l1 h.src) (theta_datum l1 h.src) (theta_datum l1 m.tgt) (theta_datum l1 h.tgt)
    (compatibleLift_iff_transport.1 m).2.2 (compatibleLift_iff_transport.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace hScaledSizeBound : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using hScaledSizeBound
  obtain ⟨w, hWMem, hw⟩ := (compatibleLift_iff_transport.1 m).2.2.inv2 (theta_datum l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (hWMem.trans (compatibleLift_iff_transport.1 h).2.2).val
  have hχ := char_compat_of_theta_eq (theta_datum l1 m.tgt) (theta_datum l1 h.tgt) hScaledSizeBound (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : sameValueAt (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := congr_iff_limMatrix_eq.2 (by
      rw [map_mul, ← mul_one (u _), congr_iff_limMatrix_eq.1 (hTagCapacityBound _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, hZSpec⟩ := this.mulVec_shift_two_mul_level dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [hZSpec, (theta_datum l1 h.tgt).remaining_condition (smul_mulVec_mem_lattice _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (galois_composition_and_level_four l1 routing_lower_bound g).1 _ _ _ _ _ _ _ m₁ (compatibleLift_of_integral_action l1 routing_lower_bound ⟨B, SymplecticGroup.mem_iff'.2 hScaledSizeBound⟩ m₁.tgt hχ),
    congr_iff_limMatrix_eq.2 ?_⟩
  have a := (congruent_degree_of_zmod_eq (g := g) (intCast_eq_of_exp_div_eq hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).of_dvd3 hd
  rw [← mul_one (u N), congr_iff_limMatrix_eq.1 (hTagCapacityBound N hN), map_mul, map_mul, congr_iff_limMatrix_eq.1 (m.action_entry_compatible N _ hM2 hd), congr_iff_limMatrix_eq.1 (m₁.action_entry_compatible N _ hM2 hd),
    e, e₁]
  exact congrArg _ (congr_iff_limMatrix_eq.1 a)

theorem thetaValue_add_int (τ : CoordinateFamily g) (y : SymplecticIndex g → ℚ) (m : SymplecticIndex g → ℤ) : exceptionRateNNReal τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * exceptionRateNNReal τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + matrixCentralizer m := by ext i; simp [intVecToComplex_apply]
  rw [epsilon_eq_first_offset_mul_ratio, epsilon_eq_first_offset_mul_ratio, this, theta_add_lattice_shift2, ratIndicator, ← ex_add, pairing_J_eq]
  congr 2
  simp only [dotProduct, intVecToComplex_apply, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem thetaForms_mono_of_dvd (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (thetaForms M : Set (CoordinateFamily g → ℂ)) ⊆ thetaForms M' ∧ diagonal_equalizer_stable g M' ≤ diagonal_equalizer_stable g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : LayeredIndex g M → LayeredIndex g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, thetaConstantAtLevel (M * e) τ ∘ φ = thetaConstantAtLevel M τ := fun τ => by
    ext c; simp only [thetaConstantAtLevel, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end Siegel2.GaloisActionOnDomainPoints
