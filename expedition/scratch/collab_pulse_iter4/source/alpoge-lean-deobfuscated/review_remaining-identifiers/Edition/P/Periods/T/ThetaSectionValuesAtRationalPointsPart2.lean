/- Reading edition
Uses projections onto theta translates and subring hypotheses to extend submodule
membership from specified 3-power torsion values to all rational arguments of even-level
sections.
-/

import P.Periods.T.ThetaConstantsAsLineBundleSections

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : V ν → ℂ}

theorem projection_eq_smul_theta_translate [NeZero m] (h : CellAssignment Ω) (hF : IsHolomorphicAtIdentity Ω 1 F) (hl : ∀ l, S ((m : ℤ) • l) F = F) (b : LayeredIndex ν m) :
    ∃ c : ℂ, P b F = c • translateWitt 1 (point2 b) (thetaChar Ω) := by
  have h₀ (l l') : S (l + (m : ℤ) • l') F = S l F := by
    conv_rhs => rw [← hl l', S, translate_shiftOp, smul_smul, ← ex_add, ← two_mul, ex_two_mul_int, one_smul, add_comm]
  have h₁ : IsHolomorphicAtIdentity Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => IsHolomorphicAtIdentity.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.translateWitt h _).smul _).smul _
  obtain ⟨u, hu⟩ := equivariant b
  have h₂ (l) : translateWitt 1 (localShiftPoint l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (point2 b) (localShiftPoint l)) • P b F := by
    rw [P, translate_finset_sum, ← sum_residues_shift_invariant (fun c => ex (-2 * sym (point2 b) (localShiftPoint c)) • S c F) (fun c c' => by
      rw [h₀]
      congr 1
      refine ex_eq_of_sub_even (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [latticePoint_add, latticePoint_zsmul, sym_add_right, sym_smul_right, ← sym_smul_left, Int.cast_natCast, hu, sym_latticePoint]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [translate_smul, translate_shiftOp, smul_comm, smul_smul (ex (2 * _)), ← ex_add, latticePoint_add, sym_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.uniqueness2 (h₁.translateWitt h (-point2 b)) fun l => by
    have e := congrArg (translateWitt 1 (-point2 b)) (h₂ l)
    rw [translate_translate2, translate_smul, translate_smul, ex_intCast, smul_comm, ← inv_smul_eq_iff₀ (ex_ne_zero _)] at e
    rw [← e, translate_translate2, add_comm, smul_smul, sym_antisymm (localShiftPoint l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_ne_zero _), ← ex_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← translate_smul, ← hc, translate_translate2, sym_neg_left, sym_self, add_neg_cancel, translate_zero2]
  simp [ex_zero]

omit [DecidableEq ν] in
theorem exists_rat_sym_of_isRat {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ∃ q : ℚ, (sym a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := sym_latticePoint l l'
  rw [← e, ← e', sym_smul_left, sym_smul_right] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem isRat_inv_nat_smul {a : V ν} (ha : IsRat a) {n : ℕ} (n₀ : n ≠ 0) : IsRat ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem ex_pow_eq_ex_mul (t : ℂ) (r : ℕ) : ex t ^ r = ex (r * t) := by
  rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem mem_of_three_torsion_values (h : CellAssignment Ω) {j : ℕ} (hF : IsHolomorphicAtIdentity Ω 1 F) (hl : ∀ l, S (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * thetaChar Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * thetaChar Ω (a + scaledShiftPoint 3 l)) = 1)
    (small : ∀ l, F (scaledShiftPoint 3 l) ∈ Q) {a : V ν} (ha : IsRat a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : V ν} (ha : IsRat a) (hb : IsRat b) : ex (k * sym a b) ∈ R := by
    obtain ⟨q, e⟩ := exists_rat_sym_of_isRat ha hb
    simpa [e] using root (k * q)
  have e := congrFun (sum_projections_eq_card_smul (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _) (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := projection_eq_smul_theta_translate h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (isRat_torsionPoint b)
  have u : IsRat (scaledShiftPoint 3 l) := isRat_inv_nat_smul (isRat_latticePoint l) three_ne_zero
  have h₁ : P b F (scaledShiftPoint 3 l) ∈ Q := by
    rw [P, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by simpa using phase (-2) (isRat_torsionPoint b) (isRat_latticePoint _))
      (mul (by simpa using root ((up c).1 ⬝ᵥ (up c).2 : ℤ)) (mul (by simpa using phase 1 (isRat_latticePoint _) u) ?_))
    convert small (l + (3 : ℤ) • up c) using 2
    rw [scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_zsmul, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (isRat_torsionPoint b) ha) (int _ (isRat_add ha (isRat_torsionPoint b)))) hz)
    (phase (-1) (isRat_torsionPoint b) u)) h₁ using 1
  have h₂ : ex ((-1 : ℤ) * sym (point2 b) (scaledShiftPoint 3 l)) * ex ((1 : ℝ) * sym (point2 b) (scaledShiftPoint 3 l)) = 1 := by
    simp [← ex_add, ex_zero]
  simp only [hc, Pi.smul_apply, smul_eq_mul, translateWitt, add_comm _ (point2 b), Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * ex (1 * sym (point2 b) a) * thetaChar Ω (point2 b + a)) * (one + z * κ * thetaChar Ω (point2 b + scaledShiftPoint 3 l) * h₂)

end

theorem IsWeightedAutomorphic.mem_of_three_power_torsion_values {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ} {G : V ν → ℂ}
    (hG : IsWeightedAutomorphic N Ω 1 G) (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ} {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, ex q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, IsRat a → κ * thetaChar Ω a ∈ R)
    (unit : ∀ a, IsRat a → ∃ l, ∃ z ∈ R, z * (κ * thetaChar Ω (a + scaledShiftPoint 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • scaledShiftPoint (3 ^ i) l) ∈ P) {a : V ν} (ha : IsRat a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := isRat_inv_nat_smul ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : IsRat (scaledShiftPoint 3 l₀) := isRat_inv_nat_smul (isRat_latticePoint l₀) three_ne_zero
  have val {x} (hx : IsRat x) : κ * translateWitt 1 (scaledShiftPoint 3 l₀) (thetaChar Ω) x ∈ R := by
    obtain ⟨q, e⟩ := exists_rat_sym_of_isRat c hx
    rw [translateWitt, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (isRat_add hx c))
  have key := mem_of_three_torsion_values (j := k + k + 1) (Q := P) (F := fun x => (κ * translateWitt 1 (scaledShiftPoint 3 l₀) (thetaChar Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x => ?_) root three int unit (fun l => ?_)
    (isRat_zsmul a' n)
  · obtain ⟨q, e⟩ := exists_rat_sym_of_isRat c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, translateWitt, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one, ← ex_add]
    simp [ex_zero]
  · obtain ⟨f, f₁, f₂⟩ := h.holomorphic.translateWitt h (scaledShiftPoint 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.holomorphic
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, ex_pow_eq_ex_mul, mul_mul_mul_comm, ← ex_add, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • localShiftPoint (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = localShiftPoint ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, latticePoint_zsmul, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [S, Pi.smul_apply, smul_eq_mul]
    rw [translateWitt, smul_add, e, smul_add, translateTheta_add_lattice h, translateWitt.eq_1 _ _ G, ← ex_intCast, ← ex_add, ← ex_add, mul_left_comm κ, mul_pow, ex_pow_eq_ex_mul,
      mul_left_comm (_ ^ r) (ex _), mul_assoc (ex _), ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, pow_succ, ← hn]
    congr 1
    refine ex_eq_of_sub_even ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [scaledShiftPoint, latticePoint_zsmul, sym_smul_left, sym_smul_right, sym_latticePoint, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem (val (isRat_inv_nat_smul (isRat_inv_nat_smul (isRat_latticePoint l) three_ne_zero) n₀)) r) ?_
    convert small (k + k + 1) l using 3
    rw [scaledShiftPoint, scaledShiftPoint, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end PeriodLatticeRealization
