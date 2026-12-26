/- Reading edition
Relates integer matrix congruences to reduction modulo N, expresses theta values at
rational characteristics through scaled integer shifts, and proves positivity and
congruence invariance of symplectic trace forms.
-/

import P.Siegel.A.ArithmeticActionLemmas
import P.AdditionalResults.R.RationalHullOfComplexStructure

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex ThetaMatrixArithmetic
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev gatherAt (N : ℕ) : MatrixFamily g ℤ →+* MatrixFamily g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem congr_iff_reduce_eq {N : ℕ} {A B : MatrixFamily g ℤ} : Siegel2.CongruentMod N A B ↔ gatherAt N A = gatherAt N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem matrix_congr_of_dvd {N N' : ℕ} {A B : MatrixFamily g ℤ} (d : N ∣ N') (h : Siegel2.CongruentMod N' A B) : Siegel2.CongruentMod N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem ex_int_div (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem pairing_ex_pow (E : MatrixFamily g ℤ) (N : ℕ) (a b : SymplecticIndex g → ℤ) :
    hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : logDeriv2 E (survives N a) (survives N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [logDeriv2, survives, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← ex_int_div, this, hIdem4, ex]
  congr 2
  push_cast
  ring

theorem shift_survives_zero_eq_self (E : MatrixFamily g ℤ) (N : ℕ) (θ : (SymplecticIndex g → ℝ) → ℂ) : twistedTranslate E (survives N 0) θ = θ := by
  ext p
  simp [twistedTranslate, show survives N (0 : SymplecticIndex g → ℤ) = 0 from funext fun i => by simp [survives], logDeriv2, hIdem4]

theorem theta_rational_eq_shifted (d : ThetaStandardAndRational) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (N : ℕ) (a : SymplecticIndex g → ℤ) :
    (exceptionRateNNReal τ fun i => (a i : ℚ) / N) = realOrder τ (survives N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [survives]

theorem theta_level_eq_shifted (d : ThetaStandardAndRational) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (M : ℕ) (c : LayeredIndex g M) :
    thetaConstantAtLevel M τ c = realOrder τ (survives M fun i => (c i : ℕ)) := by
  rw [← theta_rational_eq_shifted d h, thetaConstantAtLevel]
  simp

theorem hComp10 (minLie : MinimalLieDomainProperties) (powAct : GaloisTransportOfLieDomains) (d : ThetaStandardAndRational) : ValuationFieldModels := by
  intro g σ τ u N mk hPos13
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [shift_survives_zero_eq_self, ← theta_rational_eq_shifted d mk.src, ← theta_rational_eq_shifted d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := matrix_congr_iff_exists_smul.1 h2
    have z := isPrimitiveRoot_ex_inv (n := 2 * N ^ 2) (by positivity)
    rw [pairing_ex_pow, pairing_ex_pow, map_zpow₀, h1, ex_int_div, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨auxData, t, hSpec, fr, -, le, -⟩ := (powAct g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : auxData = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((minLie g auxData τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact hSpec N hPos13

theorem complex_rho_grade_one_blocks (base : ThetaBaseExistence) (a1 : NormalizedThetaGaloisExistence) (hMulLeftLe : GaloisCompositionAndLevelFourAction) (d : ThetaStandardAndRational) (c2 : LevelFourPeriodicVectorsFixed) : hOneLe11 := by
  intro g
  refine frobeniusData_mono (frobeniusData_and2 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨baseData, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot_ex_inv (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_mem_subfield hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : Siegel2.CongruentMod (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, hKappaNe, h⟩ := mk.val
  replace h : ∀ c, σ (thetaConstantAtLevel M τ c) = κ * thetaConstantAtLevel M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [shift_survives_zero_eq_self] at p
    rw [theta_level_eq_shifted d hk.1, theta_level_eq_shifted d mk.tgt, ← theta_rational_eq_shifted d hk.1, h M _ (by positivity) dvd_rfl, theta_rational_eq_shifted d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := matrix_congr_iff_exists_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, reduce2, reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, hTSpec⟩ := B.ratIndicator τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 hTSpec c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaConstantAtLevel M τ c₀ / σ (thetaConstantAtLevel M τ c₀), div_ne_zero (mul_ne_zero hKappaNe n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [valueRatio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hParity := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (baseData.mul_left 2)) (matrix_congr_of_dvd (baseData.mul_left 2))
  have hFourDvd : 4 ∣ 2 * M ^ 2 := (baseData.pow two_ne_zero).mul_left 2
  have u4 := (congr_iff_reduce_eq.1 (mk.action_entry_compatible 4 _ (by positivity) hFourDvd)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd hFourDvd u1))
  refine ⟨_, (hMulLeftLe g).1 σ _ _ _ _ _ _ mk ((hMulLeftLe g).2 γ τ' mk.tgt hParity), ?_⟩
  simpa only [congr_iff_reduce_eq, map_mul, u4, map_one, mul_one] using hParity

theorem first_joint_of_inputs {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem exists_integral_conjugate_of_congruences {u u' : ℕ → MatrixFamily g ℤ} (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → Siegel2.CongruentMod N (u N) (u N'))
    (hInverse5 : ∀ N, 0 < N → Siegel2.CongruentMod N (u' N * u N) 1) {ψ : MatrixFamily g ℤ} {φ : MatrixFamily g ℚ} (h : IsRationallyIntertwined u u (intToRat ψ) φ) :
    ∃ ψ', intToRat ψ' = φ ∧ ∀ N, 0 < N → Siegel2.CongruentMod N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, hDPos, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := intMatrixToRat_injective (hA.trans (intMatrixToRat_zsmul D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := congr_iff_reduce_eq.1 (h D hDPos)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((congr_iff_reduce_eq.1 (hInverse5 D hDPos)).trans (map_one _)))
    have c : gatherAt D ((D : ℤ) • ψ) = gatherAt D 0 := congr_iff_reduce_eq.1 (matrix_congr_iff_exists_smul.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using matrix_congr_iff_exists_smul.1 (congr_iff_reduce_eq.2 (show gatherAt D B = gatherAt D 0 by
      rw [← mul_one (gatherAt D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((intMatrixToRat_zsmul D m).symm.trans hB), fun N hPos13 => ?_⟩
  rw [congr_iff_reduce_eq, map_mul, map_mul, congr_iff_reduce_eq.1 (action_entry_compatible N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← congr_iff_reduce_eq]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem neg_trace_symplectic_pos (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {x : MatrixFamily g ℤ} (c : hcLe2 τ * realMatrix (queryKey x) = realMatrix (queryKey x) * hcLe2 τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := trace_congr_posDef_pos2 p p.inv fun h : realMatrix (queryKey x) = 0 => hx (intMatrixToRat_injective (ratMatrixToReal_injective (h.trans (map_zero (ratMatrixToRealHom.comp intMatrixToRatHom)).symm)))
  have iq : (extendModuli τ)⁻¹ = -(hcLe2 τ * J _ ℝ) := inv_eq_right_inv (by
    rw [extendModuli, neg_mul_neg, mul_assoc, ← mul_assoc (hcLe2 τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have hRealMatrix : realMatrix (queryKey (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [realMatrix, queryKey, J, one_apply] <;> split_ifs <;> simp
  rw [iq, extendModuli, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (realMatrix _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (hcLe2 τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← hRealMatrix,
    show (realMatrix (queryKey x))ᵀ = realMatrix (queryKey xᵀ) from rfl, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, ← intMatrixToRat_mul, ← intMatrixToRat_mul, ← intMatrixToRat_mul, trace_ratMatrixToReal,
    trace_intMatrixToRat, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem int_eq_of_forall_zmod_eq {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem symplectic_trace_congr {n : ℕ} {k : ℤ} {u v x x' y y' : MatrixFamily g ℤ} (hk : Siegel2.CongruentMod n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (hWitness : Siegel2.CongruentMod n (v * u) 1) (hx : Siegel2.CongruentMod n (u * x) (x' * u)) (hy : Siegel2.CongruentMod n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : MatrixFamily g ℤ, ((x.trace : ℤ) : ZMod n) = (gatherAt n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : MatrixFamily g ℤ, gatherAt n xᵀ = (gatherAt n x)ᵀ := fun _ => rfl
  simp only [congr_iff_reduce_eq, t, r, map_mul, map_zsmul, map_one] at hk hWitness hx hy ⊢
  exact first_joint_of_inputs (by rw [← map_mul, J_squared, map_neg, map_one]) hk hWitness hx hy

theorem complex_rho_grade_two_blocks (l1 : coefficientNorm2) (a3 : GaloisInverseAndCommutantTransport) (hAtZero3 : hFirstFamily) : HodgeDecomposition := by
  intro g σ τ u mk h4 N hPos13 ψ hψ
  obtain ⟨⟨u', -, hInverse5⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (MatrixFamily g ℤ) := ((Subring.centralizer {hcLe2 τ}).comap (ratMatrixToRealHom.comp intMatrixToRatHom)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ hcLe2 τ * realMatrix (queryKey x) = realMatrix (queryKey x) * hcLe2 τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → Siegel2.CongruentMod N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := exists_integral_conjugate_of_congruences mk.action_entry_compatible hInverse5 l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := hAtZero3 A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N hPos13
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact neg_trace_symplectic_pos l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine int_eq_of_forall_zmod_eq fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact symplectic_trace_congr hk (hInverse5 n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := matrix_congr_iff_exists_smul.1 (congr_iff_reduce_eq.2 (show gatherAt 4 (ρ x).1 = gatherAt 4 x.1 by
      have := congr_iff_reduce_eq.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, congr_iff_reduce_eq.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show realMatrix (queryKey (4 • m)) = 4 • realMatrix (queryKey m) from map_nsmul (ratMatrixToRealHom.comp intMatrixToRatHom) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end Siegel2.ThetaAndLieBounds
