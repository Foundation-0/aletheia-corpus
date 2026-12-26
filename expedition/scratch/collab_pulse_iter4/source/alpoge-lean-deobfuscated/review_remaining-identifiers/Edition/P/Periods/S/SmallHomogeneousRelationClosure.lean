/- Reading edition
Proves that small homogeneous relations are closed under products and powers and imply
holomorphy at the identity. Builds such relations for isogeny-transformed scaled theta
functions and for products of lattice sections.
-/

import P.Periods.S.ScaledThetaSubringClosure

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Torsion5 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem ex_nat_mul_eq_pow (n : ℕ) (s : ℂ) : ex (n * s) = ex s ^ n := by
  rw [ex, mul_left_comm, Complex.exp_nat_mul, ex]

private theorem latticePoint_nsmul (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) : localShiftPoint (k • m) = k • localShiftPoint m := by
  ext <;> simp [localShiftPoint]

private theorem withTensor_rat_smul (c : ℚ) (a : RatCharSpace (Fin g)) : withTensor (c • a) = (c : ℝ) • withTensor a := by
  ext <;> simp [withTensor]

private theorem mul28 {d d' : ℝ} (hF : IsHolomorphicAtIdentity W d F) (hG : IsHolomorphicAtIdentity W d' G) : IsHolomorphicAtIdentity W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, ex_add]
  ring

private theorem pow8 (hF : IsHolomorphicAtIdentity W 1 F) (n : ℕ) : IsHolomorphicAtIdentity W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, ex_nat_mul_eq_pow, Complex.ofReal_one, one_mul]

private theorem holomorphic_scaledTheta (hW : CellAssignment W) (κ : ℂ) (k : ℕ) (l) : IsHolomorphicAtIdentity W 1 (scaledThetaTranslate W κ k · l) :=
  (hW.holomorphic.translateWitt hW _).smul κ

private theorem exists_holomorphic_factor {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : CellAssignment Ω) {d : ℝ} {H : V (Fin g) → ℂ} (hH : IsHolomorphicAtIdentity Ω d H)
    {T : V (Fin h) → V (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a, remaining_condition Ω (T a) = M *ᵥ remaining_condition W a)
    (hB : ∀ a b, B a b = d * sym (T a) (T b)) : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = ex (v a ⬝ᵥ remaining_condition W a) * f (remaining_condition W a)) ∧
        ∀ a b, v a ⬝ᵥ remaining_condition W b = v b ⬝ᵥ remaining_condition W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (hcLe2 (T a).1 ᵥ* M), fun z => f (M *ᵥ z), hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [dotProduct_periodMap_swap hPos22.1 (T a), Complex.ofReal_mul, mul_add]

private theorem scaledTheta_lattice_shift (hW : CellAssignment W) (k₀ : k ≠ 0) (z : V (Fin h)) (l m) :
    ex (sym (k • localShiftPoint m) z) * scaledThetaTranslate W κ k (z + k • localShiftPoint m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * scaledThetaTranslate W κ k z l := by
  have e₁ : ex ((2 * sym (scaledShiftPoint k l) (localShiftPoint (k • m)) : ℝ) : ℂ) = 1 := by
    rw [scaledShiftPoint, latticePoint_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left, sym_smul_right,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), sym_latticePoint, ← ex_two_mul_int (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]
  have e₃ : ex (sym (localShiftPoint (k • m)) z) * ex (-(sym (localShiftPoint (k • m)) z : ℝ)) = 1 := by rw [← ex_add, add_neg_cancel, ex_zero]
  rw [← latticePoint_nsmul, scaledThetaTranslate, scaledThetaTranslate, translateTheta_add_lattice hW, e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * translateWitt 1 (scaledShiftPoint k l) (thetaChar W) z) * e₃

private theorem IsIntegralPeriodEndomorphism.isRat_map_rationalPoint (hWitness : IsIntegralPeriodEndomorphism W v) (k₀ : k ≠ 0) (l) : IsRat (v (scaledShiftPoint k l)) := by
  obtain ⟨m, hm⟩ := hWitness.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, scaledShiftPoint, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem IsArithmeticThetaFunction.mul (hF : IsArithmeticThetaFunction W R r t B F) (hG : IsArithmeticThetaFunction W R r t' B' G) :
    IsArithmeticThetaFunction W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.holomorphic
  obtain ⟨v', f', hf', e', s'⟩ := hG.holomorphic
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, ex_add, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, ex_add, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem IsArithmeticThetaFunction.pow (hF : IsArithmeticThetaFunction W R r t B F) (n : ℕ) : IsArithmeticThetaFunction W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero => exact ⟨⟨0, 1, differentiable_const _, by simp [ex_zero], by simp⟩, by simp [ex_zero], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem IsArithmeticThetaFunction.holomorphic_of_form_multiple (hF : IsArithmeticThetaFunction W R r t B F) (hW : CellAssignment W) (hB : ∀ a b, B a b = n * sym a b) : IsHolomorphicAtIdentity W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.holomorphic
  obtain ⟨P, hP⟩ := hW.exists_differential_equiv_rat
  let u : V (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • hcLe2 a.1
  have symm (a b) : u a ⬝ᵥ remaining_condition W b = u b ⬝ᵥ remaining_condition W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, dotProduct_periodMap_swap hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (remaining_condition W a) = u a ⬝ᵥ remaining_condition W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (c z) * f z, (differentiable_ex.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← ex_add, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul, Complex.ofReal_natCast,
      add_sub_cancel]

theorem IsIntegralPeriodEndomorphism.smallRelation_adjoint_scaledTheta (hWitness : IsIntegralPeriodEndomorphism W v) (hW : CellAssignment W) (b : HasIntegralThetaValues r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : IsArithmeticThetaFunction W R r (r * n) (fun a c => sym (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => scaledThetaTranslate W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := hWitness.complex
  let u : V (Fin h) →ₗ[ℝ] V (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (localShiftPoint m) = localShiftPoint m') : u (localShiftPoint m) = localShiftPoint (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [localShiftPoint]
  have hu : IsIntegralPeriodEndomorphism W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (hWitness.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, periodMap_add, periodMap_neg, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, periodMap_smul, periodMap_smul, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change IsArithmeticThetaFunction W R r (r * n) (fun a c => sym (u a) (u c)) fun a => scaledThetaTranslate W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨exists_holomorphic_factor hW (holomorphic_scaledTheta hW κ _ l) hM' fun a c => (one_mul _).symm, fun m x => ?_,
    fun i m => b.scaledThetaTranslate_mem (pow_ne_zero 2 r₀) (hu.isRat_map_rationalPoint (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := hWitness.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, scaledTheta_lattice_shift hW (pow_ne_zero 2 r₀), ← zpow_natCast, ← _root_.zpow_mul,
    ← ex_intCast, ← ex_intCast]
  congr 1
  refine ex_eq_of_sub_even (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n * (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem IsIntegralPeriodEndomorphism.smallRelation_sq_scaledTheta (hWitness : IsIntegralPeriodEndomorphism W v) (hW : CellAssignment W) (b : HasIntegralThetaValues r W κ R) (r₀ : r ≠ 0) (l) :
    IsArithmeticThetaFunction W R r 0 (fun a c => 2 * sym (v a) (v c)) fun a => scaledThetaTranslate W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := hWitness.complex
  refine ⟨exists_holomorphic_factor hW (pow8 (holomorphic_scaledTheta hW κ _ l) 2) hM fun a c => by norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.scaledThetaTranslate_mem (pow_ne_zero 2 r₀) (hWitness.isRat_map_rationalPoint (pow_ne_zero i r₀) m) l) 2⟩
  obtain ⟨m', e⟩ := hWitness.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ), ex_nat_mul_eq_pow, ← mul_pow,
    scaledTheta_lattice_shift hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem ArithmeticThetaSystem.IsogenyEmbeddingData.smallRelation_of_latticeSection (e : X.IsogenyEmbeddingData W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ} {F : V (Fin g) → ℂ}
    (hF : IsLatticeSection X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.HasIntegralTorsionValues r R F) :
    IsArithmeticThetaFunction W R r 0 (fun a c => d * sym (N (Q a)) (N (Q c))) fun a => F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.hLattice10.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨exists_holomorphic_factor X.siegelProof hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a => ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [periodMap_smul, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, sym_smul_left, sym_smul_right]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.jet_block_map_eq_top m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), translateWitt, e.pullback, map_add, map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)), sym_smul_left,
      sym_smul_right]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.jet_block_map_eq_top m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [withTensor_rat_smul, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv, mul_smul] at this
    rwa [scaledShiftPoint, map_smul]

theorem ArithmeticThetaSystem.IsogenyEmbeddingData.latticeSection_product_integral (e : X.IsogenyEmbeddingData W N Q' Q q n) (b : HasIntegralThetaValues r W κ R) (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : V (Fin g) → ℂ} (hF : F = fun a =>
      scaledThetaTranslate W κ (r ^ 2) (N (r ^ 2 • a)) l * scaledThetaTranslate W κ (r ^ 2) (N (r ^ 2 • a)) l' ^ d) :
    IsLatticeSection X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.HasIntegralTorsionValues r R F := by
  obtain ⟨M, hM⟩ := e.hLattice10.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) : sym (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * sym a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left, sym_smul_right, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := IsHolomorphicAtIdentity.abelianProd (k := (r ^ 4 * q * (d + 1) : ℕ)) X.siegelProof (α := Unit) (fun _ => e.siegelProof)
      (fun _ => mul28 (holomorphic_scaledTheta e.siegelProof κ (r ^ 2) l) (pow8 (holomorphic_scaledTheta e.siegelProof κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, periodMap_smul, hM, Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply, map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.lattice_to_shift m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (sym (withTensor m) a : ℂ) =
        sym (r ^ 2 • localShiftPoint u) (N (r ^ 2 • a)) + d * sym (r ^ 2 • localShiftPoint u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [translateWitt, s, ex_add, ex_nat_mul_eq_pow, smul_add, map_add, map_nsmul N _ (withTensor m), hu, mul_mul_mul_comm, ← mul_pow,
      scaledTheta_lattice_shift e.siegelProof k₀, scaledTheta_lattice_shift e.siegelProof k₀, mul_pow, mul_mul_mul_comm, ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.lattice_to_shift _ ha
    have rat : IsRat (N (r ^ 2 • withTensor a)) := ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [latticePoint_nsmul, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, withTensor_rat_smul, Rat.cast_natCast, map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.scaledThetaTranslate_mem k₀ rat l) (R.pow_mem (b.scaledThetaTranslate_mem k₀ rat l') d)

end PeriodLatticeRealization
