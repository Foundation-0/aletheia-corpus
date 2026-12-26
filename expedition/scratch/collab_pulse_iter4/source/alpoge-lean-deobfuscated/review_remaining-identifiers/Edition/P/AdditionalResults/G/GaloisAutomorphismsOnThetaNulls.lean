/- Reading edition
Analyzes how field automorphisms of ℂ act on roots of unity as integer powers. Extends
their action on theta nulls to all r-torsion characteristics and derives the compatible
torsion law from a relation bound.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.T.ThetaTorsionActionCompatibility
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.G.GaloisTwistedThetaConstants
import P.AdditionalResults.E.EffectiveThetaTorsionRigidity

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

theorem exp_zpow (t : ℂ) (k : ℤ) : ex t ^ k = ex (k * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem ringAut_exp_rat_of_root {σ : RingAut ℂ} {n : ℕ} (z : n ≠ 0) {k k' : ℤ} (h : σ (ex (k / n)) = ex (k' / n))
    {t : ℚ} {s : ℤ} (e : n * t = s) : σ (ex (k * t : ℚ)) = ex (k' * t : ℚ) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have e' : (t : ℂ) = s / n := by
    rw [eq_div_iff n0, mul_comm]
    exact_mod_cast e
  have := congrArg (· ^ s) h
  simp only [← map_zpow₀, exp_zpow] at this
  push_cast
  rw [e', mul_div_left_comm, this, mul_div_left_comm]

theorem exists_ringAut_exp_pow (σ : RingAut ℂ) {n : ℕ} (z : n ≠ 0) : ∃ k : ℤ, σ (ex ((1 : ℤ) / n)) = ex (k / n) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have := NeZero.mk (mul_ne_zero two_ne_zero z)
  have p : IsPrimitiveRoot (ex ((1 : ℤ) / n)) (2 * n) := by
    convert Complex.isPrimitiveRoot_exp _ (mul_ne_zero two_ne_zero z) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := σ (ex ((1 : ℤ) / n))) (by
    rw [← map_pow, p.pow_eq_one, map_one])
  refine ⟨i, ?_⟩
  rw [← e, ← zpow_natCast, exp_zpow]
  congr 1
  push_cast
  ring

theorem exists_congr_of_exp_eq {n : ℕ} (z : n ≠ 0) {k : ℤ} (h : ex (k / n) = ex (1 / n)) :
    ∃ t : ℤ, k = 1 + (2 * n : ℕ) * t := by
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 z
  have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  obtain ⟨t, e⟩ := exists_int_of_ex_two_mul (r := (k - 1) / (2 * n)) (mul_right_cancel₀ (PiIExponential.ex_ne_zero (1 / n)) (by
    rw [← PiIExponential.ex_add, one_mul, ← h]
    congr 1
    push_cast
    field_simp
    ring))
  refine ⟨t, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [← e]
  field_simp
  ring

theorem thetaChar_ringAut_extend (z : r ≠ 0) (s : CellAssignment Ω) (s' : CellAssignment Ω') {σ : RingAut ℂ} {k : ℤ} {c c' : ℂ}
    (h : σ (ex (k / (r ^ 2 : ℕ))) = ex ((1 : ℤ) / (r ^ 2 : ℕ)))
    (e : ∀ b : LayeredIndex (Fin g) r, thetaChar Ω' (withTensor (hpq2 b)) = c' * σ (thetaChar Ω (withTensor (scaleSecond k (hpq2 b))) / c))
    {a : RatCharSpace (Fin g)} (ha : r • a ∈ intLattice _) : thetaChar Ω' (withTensor a) = c' * σ (thetaChar Ω (withTensor (scaleSecond k a)) / c) := by
  obtain ⟨b, hb⟩ := exists_torsion_rep_of_r_smul z ha
  obtain ⟨l, rfl⟩ : ∃ l, a = hpq2 b + l := ⟨a - hpq2 b, by abel⟩
  rw [add_sub_cancel_left] at hb
  have p := (complex_theta_system s one_ne_zero).remaining_condition (scaleSecond k (hpq2 b)) _ (twist_mem_lattice k hb)
  have p' := (complex_theta_system s' one_ne_zero).remaining_condition (hpq2 b) _ hb
  beta_reduce at p p'
  obtain ⟨x, hx⟩ := exists_int_mul_symplectic (n := r) (r_smul_torsion_mem z b) (nsmul_mem hb r)
  obtain ⟨-, y, -, hy⟩ := RationalLattice.lattice_pairing_and_dot_integral hb hb
  have := ringAut_exp_rat_of_root (pow_ne_zero 2 z) h (t := l.1 ⬝ᵥ l.2 + hyPolar (hpq2 b) l) (s := r ^ 2 * y + x) (by
    push_cast
    rw [← hx, hy]
    ring)
  rw [map_add, p, p', e, mul_div_assoc, map_mul, symplectic_twist_eq_mul, show (scaleSecond k l).1 ⬝ᵥ (scaleSecond k l).2 =
    k * l.1 ⬝ᵥ l.2 by simp [scaleSecond], ← mul_add, this, Int.cast_one, one_mul, mul_left_comm]

theorem compatible_law_of_relation_bound (H : ∃ D : ℕ → ℕ, ∀ (g r : ℕ) (e : ℂ →+* ℂ) (ζ : ℂ),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : LayeredIndex (Fin g) r → ℂ, HoldsOnEveryCoset (y · ≠ 0) →
      SatisfiesThetaRelations ζ (D (g + r)) ⊤ y → IsThetaNullValues e y) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), CellAssignment Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : LayeredIndex (Fin g) (R g), σ (thetaChar Ω (withTensor (hpq2 b)) / c) = thetaChar Ω (withTensor (hpq2 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, ThetaArithmetic.IsCompatibleTorsionAction (fun t : ℚ => ex t) (fun a => thetaChar Ω (withTensor a) / c) σ N U ∧
        ∀ l ∈ Torsion5.intLattice (Fin g), ∃ l' ∈ Torsion5.intLattice (Fin g), U l = l + 32 • l' := by
  obtain ⟨D, H⟩ := H
  obtain ⟨Φ, ⟨c₁, -, c₃⟩, tor⟩ := Model4.H.exists_torsion_rigidity_bound
  refine ⟨fun g => 32 * Φ g, Primrec.nat_mul.to_comp.comp (Computable.const 32) c₁, fun g => ?_⟩
  have hThirtyTwoNe : 32 * Φ g ≠ 0 := by have := c₃ g; omega
  refine ⟨hThirtyTwoNe, ⟨4 * Φ g, by ring⟩, fun Ω c σ s c0 h₁ h₂ N hNNeZero => ?_⟩
  replace tor := fun Ω' s' => tor g _ (Fin g) Ω' Ω (by simp) hThirtyTwoNe (dvd_mul_left _ _) s' s
  beta_reduce at h₁ h₂
  generalize Φ g = f at *
  obtain ⟨R, hR⟩ : ∃ R, R = 32 * f := ⟨_, rfl⟩
  rw [← hR] at hThirtyTwoNe h₁ h₂ tor
  have hRNNeZero : R * N ≠ 0 := mul_ne_zero hThirtyTwoNe hNNeZero
  have up : ∀ {m n : ℕ} {a : RatCharSpace (Fin g)}, m ∣ n → m • a ∈ intLattice _ → n • a ∈ intLattice _ := fun ⟨x, hx⟩ ha => by
    rw [hx, mul_comm, mul_smul]
    exact nsmul_mem ha _
  obtain ⟨k, hk⟩ := exists_ringAut_exp_pow σ (pow_ne_zero 2 hRNNeZero)
  obtain ⟨k', hk'⟩ := exists_ringAut_exp_pow σ.symm (pow_ne_zero 2 hRNNeZero)
  rw [RingEquiv.symm_apply_eq, eq_comm] at hk'
  have q0 : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hThirtyTwoNe
  have hNCastNeZero : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hNNeZero
  obtain ⟨t, ht⟩ := exists_congr_of_exp_eq (pow_ne_zero 2 hThirtyTwoNe) (k := k) (by
    have := ringAut_exp_rat_of_root (pow_ne_zero 2 hRNNeZero) hk (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, h₁, mul_one_div] at this
    exact this.symm)
  obtain ⟨t', ht'⟩ := exists_congr_of_exp_eq (pow_ne_zero 2 hThirtyTwoNe) (k := k') (by
    have := ringAut_exp_rat_of_root (pow_ne_zero 2 hRNNeZero) hk' (t := 1 / R ^ 2) (s := N ^ 2) (by push_cast; field_simp)
    push_cast at this ⊢
    rw [one_mul, mul_one_div] at this
    exact σ.injective (this.trans h₁.symm))
  obtain ⟨t'', ht''⟩ := exists_congr_of_exp_eq (pow_ne_zero 2 hRNNeZero) (k := k' * k) (by
    have := ringAut_exp_rat_of_root (pow_ne_zero 2 hRNNeZero) hk (t := k' / (R * N) ^ 2) (s := k') (by push_cast; field_simp)
    push_cast at this hk' ⊢
    rw [one_mul, hk'] at this
    rw [this]
    congr 1
    ring)
  obtain ⟨c', Ω', hcNew, s', e⟩ := H g (R * N) σ (ex (k' / (R * N : ℕ) ^ 2)) (by simpa using hk')
    ⟨4 * f * N, by rw [hR]; ring⟩ hRNNeZero _ (fun b => (twisted_theta_nonvanishing ⟨16 * f * N, by rw [hR]; ring⟩ hRNNeZero s (k := k')
      (t := R ^ 2 * t') (by rw [ht']; push_cast; ring) b).imp fun b' m => ⟨m.1, div_ne_zero m.2 c0⟩)
    (twisted_theta_satisfies_relations hRNNeZero s k' c _)
  replace e := fun a => thetaChar_ringAut_extend hRNNeZero s s' hk' e (a := a)
  have d1 : ∀ a : RatCharSpace (Fin g), scaleSecond 1 a = a := fun a => by simp [scaleSecond]
  have e₁ : ∀ a, R • a ∈ intLattice _ → thetaChar Ω' (withTensor a) = c' / c * thetaChar Ω (withTensor a) := fun a ha => by
    have := thetaChar_ringAut_extend hThirtyTwoNe s s (σ := σ) (k := 1) (c := c) (c' := c) (by simpa using h₁)
      (fun b => by rw [d1, h₂, mul_div_cancel₀ _ c0]) ha
    rw [d1] at this
    rw [e a (up (dvd_mul_right _ _) ha), ThetaArithmetic.T.theta_eq_of_torsion_congruence s hThirtyTwoNe (fun _ => twist_sub_mem_of_congr_one ht') ha]
    nth_rw 2 [this]
    field_simp
  obtain ⟨T, u, huProp, one⟩ := tor Ω' s' fun b => ⟨c' / c, funext fun b' => by
    have : ((2 : ℕ) : ℝ) • point2 b + point2 b' = withTensor (2 • hpq2 b + hpq2 b') := by
      ext i <;> simp [withTensor, point2, hpq2]
    simp only [Transcendence.K.scaledTranslatedThetaChar, translateWitt, this, Pi.smul_apply, smul_eq_mul]
    rw [e₁, mul_left_comm]
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem (r_smul_torsion_mem hThirtyTwoNe b) 2) (up ⟨16 * f, by rw [hR]; ring⟩ (r_smul_torsion_mem two_ne_zero b'))⟩
  obtain ⟨d, d0, hd, -⟩ := s'.exists_scalar_transform s T u huProp.remaining_condition huProp.sym fun l => (one l).elim fun l' x =>
    ⟨(16 * f : ℤ) • l', by rw [x, PiIExponential.latticePoint_zsmul, smul_smul, hR]; congr 2; push_cast; ring⟩
  obtain ⟨U, v₁, v₂⟩ := ThetaArithmetic.T.exists_rational_lattice_map (U := T) fun x hx => by
    obtain ⟨l, rfl⟩ := ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.1 hx
    exact ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.2 (by simpa using huProp.int l)
  have v₃ : ∀ l ∈ intLattice _, ∃ l' ∈ intLattice _, U l = l + 32 • l' := fun l hl => by
    obtain ⟨x, hx⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 hl
    obtain ⟨y, hy⟩ := one x
    refine ⟨_, RationalLattice.mem_int_lattice_iff.2 ⟨(f : ℤ) • y, rfl⟩, RationalLattice.rational_to_real_injective ?_⟩
    rw [v₁, hx, hy, ← hx, hR]
    ext i <;> simp [withTensor, localShiftPoint] <;> ring
  obtain ⟨a₀, a₁, a₂⟩ := exists_half_shift_ne_zero s 0
  rw [zero_add] at a₂
  have hDMulC : d * c' = c := by
    have := ThetaArithmetic.T.theta_eq_of_torsion_congruence s two_ne_zero (U := U) (fun a ha => by
      obtain ⟨l, l₁, l₂⟩ := v₃ _ ha
      rw [map_nsmul] at l₂
      convert nsmul_mem l₁ 4 using 1
      linear_combination (norm := module) (8 : ℚ)⁻¹ • l₂) a₁
    rw [v₁, hd, e₁ _ (up ⟨16 * f, by rw [hR]; ring⟩ a₁), ← mul_assoc, mul_eq_right₀ a₂] at this
    field_simp at this
    exact this
  have hSymEq : ∀ a b : RatCharSpace (Fin g), sym (withTensor a) (withTensor b) = (hyPolar a b : ℚ) := fun a b => by
    simp [sym, hyPolar, withTensor, dotProduct]
  refine ⟨U ∘ₗ scaleSecond k, ⟨fun l hl => v₂ _ (twist_mem_lattice k hl), fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun l hl => ?_⟩
  · have ha' := up (dvd_mul_left N R) ha
    have := e (scaleSecond k a) (by rw [← map_nsmul]; exact twist_mem_lattice k ha')
    rw [show scaleSecond k' (scaleSecond k a) = scaleSecond (k' * k) a by simp [scaleSecond, smul_smul, mul_comm],
      ThetaArithmetic.T.theta_eq_of_torsion_congruence s hRNNeZero (fun _ => twist_sub_mem_of_congr_one ht'') ha'] at this
    beta_reduce
    rw [LinearMap.comp_apply, v₁, hd, this, ← mul_assoc, hDMulC, mul_div_cancel_left₀ _ c0]
  · obtain ⟨x, hx⟩ := exists_int_mul_symplectic ha hb
    have := ringAut_exp_rat_of_root (pow_ne_zero 2 hRNNeZero) hk (t := hyPolar a b) (s := R ^ 2 * x) (by
      push_cast
      rw [← hx]
      ring)
    rw [Int.cast_one, one_mul, ← symplectic_twist_eq_mul] at this
    refine this.trans (congrArg (fun t : ℚ => ex t) (Rat.cast_injective (α := ℝ) ?_))
    rw [← hSymEq, ← hSymEq, LinearMap.comp_apply, LinearMap.comp_apply, v₁, v₁, huProp.sym]
  · obtain ⟨x, x₁, x₂⟩ := v₃ _ (twist_mem_lattice k hl)
    have := twist_sub_mem_of_congr_one (k := k) (n := 32) (t := 2 * R * f * t) (a := (32 : ℚ)⁻¹ • l)
      (by rw [ht, hR]; push_cast; ring) (by convert hl using 1; module)
    refine ⟨_, add_mem x₁ this, ?_⟩
    rw [LinearMap.comp_apply, x₂, map_smul]
    module

end diagonalEqualizer.K.IsFormulaDefinable

end
