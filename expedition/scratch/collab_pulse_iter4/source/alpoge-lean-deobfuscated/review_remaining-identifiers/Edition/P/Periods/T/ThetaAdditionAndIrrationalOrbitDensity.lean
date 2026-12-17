/- Reading edition
Uses theta addition identities to place multiples over one number field and proves
homogeneous density of irrational genus-one theta orbits.
-/

import P.Periods.T.ThetaAdditionFormulas
import P.Periods.Q.QuantitativeThetaMatrixDescent

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Torsion5 MvPolynomial Filter Topology
open private theta_product_addition_shifted exists_char_theta_nonzero from P.Periods.T.ThetaAdditionFormulas

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem exists_theta_addition_coefficients (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : LayeredIndex (Fin g) N → LayeredIndex (Fin g) N,
    (∀ b, trivialAbelianVariety N Ω 0 (w b) ≠ 0) ∧ ∀ (b : LayeredIndex (Fin g) N × LayeredIndex (Fin g) N), ∃ (u : LayeredIndex (Fin g) 2 → ℂ)
      (t : _ → (LayeredIndex (Fin g) N × LayeredIndex (Fin g) N) × LayeredIndex (Fin g) N × LayeredIndex (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (trivialAbelianVariety N Ω (x + y) b.1 * trivialAbelianVariety N Ω 0 (w b.1) * (trivialAbelianVariety N Ω (x - y) b.2 * trivialAbelianVariety N Ω 0 (w b.2))) =
        ∑ d, u d * (trivialAbelianVariety N Ω y (t d).1.1 * trivialAbelianVariety N Ω y (t d).1.2 *
          (trivialAbelianVariety N Ω x (t d).2.1 * trivialAbelianVariety N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (scaledShiftPoint N) fun l l' => by rw [scaledShiftPoint, latticePoint_add, smul_add, scaledShiftPoint, scaledShiftPoint]).range
  have mem (b : LayeredIndex (Fin g) N) : point2 b ∈ S := ⟨up b, (torsionPoint_eq_inv_smul b).symm⟩
  have hHalfMem (p : LayeredIndex (Fin g) 2) : (2 : ℝ)⁻¹ • point2 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, scaledShiftPoint, latticePoint_zsmul, torsionPoint_eq_inv_smul, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : LayeredIndex (Fin g) 2) : point2 p = (2 : ℝ)⁻¹ • point2 p + (2 : ℝ)⁻¹ • point2 p := by module
  have two (p : LayeredIndex (Fin g) 2) : point2 p ∈ S := double p ▸ add_mem (hHalfMem p) (hHalfMem p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : LayeredIndex (Fin g) N), IsOfFinOrder u ∧
      ∀ a, translateWitt 1 β (thetaChar Ω) a = u * trivialAbelianVariety N Ω a r := hβ.elim fun l e => e ▸ theta_translate_eq_root_mul_coord h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : LayeredIndex (Fin g) N => exists_char_theta_nonzero h (point2 b)
  choose v w hWitness e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : thetaChar Ω (point2 b + point2 (p b)) = v b * trivialAbelianVariety N Ω 0 (w b) := by simpa [translateWitt, sym, ex_zero] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (hWitness b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := theta_product_addition_shifted h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, point2 b₁ + point2 b₂ + (point2 b₁ + point2 (p b₁)) + (point2 b₂ + point2 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (hHalfMem (p b₁)) (hHalfMem (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : LayeredIndex (Fin g) 2) : β - σ + point2 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose hMaxAtTriple r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((isOfFinOrder_ex_rat (c d)).mul (isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))),
    fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← theta_const_eq_translate h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem exists_numberField_multiples (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ}
    {a : V (Fin g)} {x y : LayeredIndex (Fin g) N → L} (hx : LatticeDescription i x (trivialAbelianVariety N Ω a)) (hy : LatticeDescription i y (trivialAbelianVariety N Ω 0)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ n : ℕ, ∃ z, LatticeDescription j z (trivialAbelianVariety N Ω (n • a)) := by
  obtain ⟨w, w₀, law⟩ := exists_theta_addition_coefficients h N₀ hN
  choose u t fin law using law
  obtain ⟨K, _, _, j, f, -, v, hf, -, hWitness⟩ := exists_numberField_model2 i i (x := fun s : _ × _ => u s.1 s.2) fun s =>
    let ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (fin s.1 s.2)
    .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨κ, hKappaNe, hx⟩ := hx
  obtain ⟨μ, μ₀, hy⟩ := hy
  refine ⟨K, _, ‹_›, j, Nat.twoStepInduction ⟨f ∘ y, μ, μ₀, by simp [hy, funext_iff, hf]⟩
    ⟨f ∘ x, κ, hKappaNe, by simp [hx, funext_iff, hf]⟩ ?_⟩
  rintro n - ⟨z, ν, hNuMem, hz⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ hN)) N₀ (n • a))
  have c₀ := mul_ne_zero hc (w₀ c)
  have m₀ : 2 ^ g * μ ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) μ₀
  refine ⟨fun b => (∑ d, v ((b, c), d) * (f (x (t (b, c) d).1.1) * f (x (t (b, c) d).1.2) *
    (z (t (b, c) d).2.1 * z (t (b, c) d).2.2))) / f (y (w b)), κ ^ 2 * ν ^ 2 / (2 ^ g * μ * _),
    div_ne_zero (by positivity) (mul_ne_zero m₀ c₀), funext fun b => ?_⟩
  have e := law (b, c) ((n + 1) • a) a
  have b₀ := w₀ b
  rw [← succ_nsmul, succ_nsmul a n, add_sub_cancel_right, ← succ_nsmul, hz, hx, congrFun hy (w b)] at e
  rw [hy] at b₀
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_div₀, map_sum, map_mul, hWitness, hf] at e b₀ ⊢
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero m₀ c₀) (right_ne_zero_of_mul b₀)),
    Finset.mul_sum]
  exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))

theorem exists_holomorphic_factorization (h : CellAssignment Ω) : ∃ φ : LayeredIndex (Fin g) N → (Fin g → ℂ) → ℂ, (∀ b, Differentiable ℂ (φ b)) ∧
    ∀ a, ∃ c : ℂ, c ≠ 0 ∧ trivialAbelianVariety N Ω a = c • fun b => φ b (remaining_condition Ω a) := by
  choose φ d e using fun b : LayeredIndex (Fin g) N => h.holomorphic.translateWitt h (point2 b)
  refine ⟨φ, d, fun a => ⟨_, ex_ne_zero2 ((1 : ℝ) * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)), funext fun b => ?_⟩⟩
  rw [theta_const_eq_translate h, e, Pi.smul_apply, smul_eq_mul]

theorem eval_scale_eq_zero_iff {ι : Type} {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) {c : ℂ} (c₀ : c ≠ 0)
    (v : ι → ℂ) : eval (c • v) Q = 0 ↔ eval v Q = 0 := by
  simpa using LatticeDescription.hEvalZero7 (i := RingHom.id ℂ) ⟨c, c₀, rfl⟩ hQ

private theorem theta_proportional_of_level_shift (h : CellAssignment Ω) (N₀ : N ≠ 0) (a : V (Fin g)) (l) :
    ∃ c : ℂ, c ≠ 0 ∧ trivialAbelianVariety N Ω a = c • trivialAbelianVariety N Ω (a + localShiftPoint ((N : ℤ) • l)) := by
  have n : (-1 : ℂ) ^ (((N : ℤ) • l).1 ⬝ᵥ ((N : ℤ) • l).2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨_, div_ne_zero (ex_ne_zero2 (sym (localShiftPoint ((N : ℤ) • l)) a)) n, funext fun b => ?_⟩
  have e := congrFun (h.translate_lattice_thetaChar ((N : ℤ) • l)) (a + point2 b)
  have s : sym (point2 b) (localShiftPoint ((N : ℤ) • l)) = sym (localShiftPoint (up b)) (localShiftPoint l) := by
    rw [torsionPoint_eq_inv_smul, latticePoint_zsmul, sym_smul_right, sym_smul_left, Int.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 N₀)]
  simp only [theta_const_eq_translate h, translateWitt, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e ⊢
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_assoc, mul_comm (thetaChar _ _), ← e, add_right_comm, ← mul_assoc, ← mul_assoc,
    ← ex_add, ← ex_add, eq_comm, ex_eq_of_sub_even ((up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1)]
  rw [sym_add_right, sym_add_right, sym_antisymm _ (point2 b), s, sym_latticePoint]
  push_cast
  ring

theorem vanishes_of_irrational_theta_orbit {Ω : Matrix (Fin 1) (Fin 1) ℂ} (h : CellAssignment Ω) (N₀ : N ≠ 0) {a : V (Fin 1)} (ha : ¬ IsRat a)
    {Q : MvPolynomial (LayeredIndex (Fin 1) N) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j : ℕ, eval (trivialAbelianVariety N Ω (j • a)) Q = 0) (x) : eval (trivialAbelianVariety N Ω x) Q = 0 := by
  obtain ⟨φ, d, e⟩ := exists_holomorphic_factorization (N := N) h
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  let G (w : ℂ) := eval (fun b => φ b fun _ => w) Q
  have hG : ∀ x, G (P x 0) = 0 ↔ eval (trivialAbelianVariety N Ω x) Q = 0 := fun x => by
    obtain ⟨c, c₀, k⟩ := e x
    rw [k, eval_scale_eq_zero_iff hQ c₀, ← hP, show P x = fun _ => P x 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  have hGAnalyticUniv : AnalyticOnNhd ℂ G Set.univ := by
    refine fun w _ => Differentiable.analyticAt ?_ w
    simp only [G, eval_eq']
    exact .fun_sum fun _ _ => .const_mul (.fun_finsetProd fun b _ => ((d b).comp (by fun_prop)).pow _) _
  have N₁ : (0 : ℝ) < N := by positivity
  have cut : ∀ r : ℝ, ‖r + ((N : ℤ) • -⌊r / N⌋ : ℤ)‖ ≤ N := fun r => by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith [Int.sub_floor_div_mul_nonneg r N₁, Int.sub_floor_div_mul_lt r N₁]
  choose l hl using fun j : ℕ => show ∃ l, j • a + localShiftPoint ((N : ℤ) • l) ∈ Metric.closedBall 0 (N : ℝ) from
    ⟨(fun i => -⌊(j • a).1 i / N⌋, fun i => -⌊(j • a).2 i / N⌋), mem_closedBall_zero_iff.2 (max_le
      ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _) ((pi_norm_le_iff_of_nonneg N₁.le).2 fun i => cut _))⟩
  have inj : Function.Injective fun j : ℕ => P (j • a + localShiftPoint ((N : ℤ) • l j)) 0 :=
    Function.Injective.of_lt_imp_ne fun j k lt q => ha ⟨k - j, (N : ℤ) • l j - (N : ℤ) • l k, by omega, by
      have := P.injective (funext fun i => Subsingleton.elim 0 i ▸ q)
      rw [Nat.cast_smul_eq_nsmul, sub_nsmul _ lt.le, eq_sub_of_add_eq this, neg_sub, ← sub_sub,
        add_sub, add_sub_cancel]
      ext <;> simp [localShiftPoint]⟩
  obtain ⟨w, -, acc⟩ := (Set.infinite_range_of_injective inj).exists_accPt_of_subset_isCompact
    ((isCompact_closedBall (0 : V (Fin 1)) N).image (f := fun x => P x 0) (by fun_prop))
    (Set.range_subset_iff.2 fun j => ⟨_, hl j, rfl⟩)
  refine (hG x).1 (hGAnalyticUniv.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ trivial
    ((accPt_iff_frequently_nhdsNE.1 acc).mono ?_) trivial)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, c₀, k⟩ := theta_proportional_of_level_shift h N₀ (j • a) (l j)
  rw [hG, ← eval_scale_eq_zero_iff hQ c₀, ← k, zero]

end PeriodLatticeRealization
