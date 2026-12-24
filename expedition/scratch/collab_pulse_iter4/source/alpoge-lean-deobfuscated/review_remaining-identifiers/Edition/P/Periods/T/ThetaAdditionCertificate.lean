/- Reading edition
Proves squared theta addition formulas with root-of-unity coefficients and lifts those
roots of unity to algebraic integers, establishing the addition certificate statement for
level four theta values.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.T.ThetaAdditionFormulas

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

namespace AdditionCertificate

open Transcendence.K.PiIExponential

open private theta_four_term_addition theta_product_addition_shifted exists_char_theta_nonzero from P.Periods.T.ThetaAdditionFormulas

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_integral_root_of_unity_preimage {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem sum_fiber_smul_eq {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def torsionLattice (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (scaledShiftPoint N) fun l l' => by rw [scaledShiftPoint, latticePoint_add, smul_add, scaledShiftPoint, scaledShiftPoint]).range

theorem pointToModel_mem3 (b : LayeredIndex (Fin g) N) : point2 b ∈ torsionLattice g N := ⟨up b, (torsionPoint_eq_inv_smul b).symm⟩

theorem half_mem_Icc (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : LayeredIndex (Fin g) 2) : (2 : ℝ)⁻¹ • point2 p ∈ torsionLattice g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, scaledShiftPoint, latticePoint_zsmul, torsionPoint_eq_inv_smul, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem pointToModel_mem_of_dvd (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : LayeredIndex (Fin g) 2) : point2 p ∈ torsionLattice g N := by
  rw [show point2 p = (2 : ℝ)⁻¹ • point2 p + (2 : ℝ)⁻¹ • point2 p by module]
  exact add_mem (half_mem_Icc N₀ hN p) (half_mem_Icc N₀ hN p)

theorem translate_theta_eq_root_mul (h : CellAssignment Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ torsionLattice g N) :
    ∃ (u : ℂ) (r : LayeredIndex (Fin g) N), IsOfFinOrder u ∧ ∀ a, translateWitt 1 β (thetaChar Ω) a = u * trivialAbelianVariety N Ω a r :=
  hβ.elim fun l e => e ▸ theta_translate_eq_root_mul_coord h N₀ l

theorem theta_square_addition (h : CellAssignment Ω) : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (translateWitt 1 i (thetaChar Ω) x ^ 2 * translateWitt 1 j (thetaChar Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (point2 b) i) * (translateWitt 1 (i + j + point2 b) (thetaChar Ω) (x + y) *
        translateWitt 1 (i - j + point2 b) (thetaChar Ω) (x - y) * translateWitt 1 (point2 b) (thetaChar Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := theta_four_term_addition h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, thetaChar_neg, thetaChar_neg] at e
  simp only [translateWitt, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (point2 b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (point2 b) i) *
        (ex (sym (i + j + point2 b) (x + y)) * ex (sym (i - j + point2 b) (x - y)) * ex (sym (point2 b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [sym_antisymm, sym_neg_left, ← sym_antisymm, sym_antisymm]
    simp only [sym_zero_right, Complex.ofReal_zero, ex_zero, one_pow, mul_one, ← ex_add]
    congr 1
    simp only [sub_eq_add_neg, sym_add_left, sym_add_right, sym_neg_left, minus, sym_smul_right]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem exists_theta_addition_formula (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : LayeredIndex (Fin g) N → LayeredIndex (Fin g) N,
    (∀ b, trivialAbelianVariety N Ω 0 (w b) ≠ 0) ∧ ∀ b : LayeredIndex (Fin g) N × LayeredIndex (Fin g) N, ∃ (u : LayeredIndex (Fin g) 2 → ℂ)
      (t : _ → (LayeredIndex (Fin g) N × LayeredIndex (Fin g) N) × LayeredIndex (Fin g) N × LayeredIndex (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (trivialAbelianVariety N Ω (x + y) b.1 * trivialAbelianVariety N Ω 0 (w b.1) * (trivialAbelianVariety N Ω (x - y) b.2 * trivialAbelianVariety N Ω 0 (w b.2))) =
        ∑ d, u d * (trivialAbelianVariety N Ω y (t d).1.1 * trivialAbelianVariety N Ω y (t d).1.2 *
          (trivialAbelianVariety N Ω x (t d).2.1 * trivialAbelianVariety N Ω x (t d).2.2)) := by
  have mem := pointToModel_mem3 (g := g) (N := N)
  have hFirstIneq := half_mem_Icc (g := g) N₀ hN
  have two := pointToModel_mem_of_dvd (g := g) N₀ hN
  choose p hp using fun b : LayeredIndex (Fin g) N => exists_char_theta_nonzero h (point2 b)
  choose v w hWitness e using fun b => translate_theta_eq_root_mul h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : thetaChar Ω (point2 b + point2 (p b)) = v b * trivialAbelianVariety N Ω 0 (w b) := by simpa [translateWitt, sym, ex_zero] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (hWitness b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := theta_product_addition_shifted h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ torsionLattice g N, point2 b₁ + point2 b₂ + (point2 b₁ + point2 (p b₁)) + (point2 b₂ + point2 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (hFirstIneq (p b₁)) (hFirstIneq (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ torsionLattice g N) (d : LayeredIndex (Fin g) 2) : β - σ + point2 d ∈ torsionLattice g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => translate_theta_eq_root_mul h N₀ (shift (mem b₁) d)
  choose hMaxAtTriple r₂ f₂ e₂ using fun d => translate_theta_eq_root_mul h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => translate_theta_eq_root_mul h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => translate_theta_eq_root_mul h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ torsionLattice g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (point2 d) σ)) * (u₁ d * hMaxAtTriple d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((isOfFinOrder_ex_rat (c d)).mul (isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← theta_const_eq_translate h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem theta_square_level_addition (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : LayeredIndex (Fin g) N × LayeredIndex (Fin g) N) :
    ∃ (v : LayeredIndex (Fin g) 2 → ℂ) (r : LayeredIndex (Fin g) 2 → (LayeredIndex (Fin g) N × LayeredIndex (Fin g) N) × LayeredIndex (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (trivialAbelianVariety N Ω x t.1 ^ 2 * trivialAbelianVariety N Ω y t.2 ^ 2) =
        ∑ d, v d * (trivialAbelianVariety N Ω (x + y) (r d).1.1 * trivialAbelianVariety N Ω (x - y) (r d).1.2 * trivialAbelianVariety N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := theta_square_addition h
  have two := pointToModel_mem_of_dvd (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => translate_theta_eq_root_mul h N₀ (add_mem (add_mem (pointToModel_mem3 t.1) (pointToModel_mem3 t.2)) (two d))
  choose hMaxAtTriple r₂ f₂ e₂ using fun d => translate_theta_eq_root_mul h N₀ (add_mem (sub_mem (pointToModel_mem3 t.1) (pointToModel_mem3 t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => translate_theta_eq_root_mul h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (point2 d) (point2 t.1)) * (u₁ d * hMaxAtTriple d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((isOfFinOrder_ex_rat (c d)).mul
      (isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint d) (isRat_torsionPoint t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [theta_const_eq_translate h, theta_const_eq_translate h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end AdditionCertificate

open AdditionCertificate in
theorem addition_certificate_holds : additionCertificateStatement := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := exists_theta_addition_formula h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r hWitness hAddition2 using theta_square_level_addition h N₀ dvd_rfl
  have val (b) : trivialAbelianVariety 4 Ω 0 b = κ * algebraMap AlgNumbers ℂ (o b) := congrFun hκ b
  choose o' ho' hMulEq8 using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ hZetaMem3 using fun a d => exists_integral_root_of_unity_preimage (algebraMap AlgNumbers ℂ) (hu a d)
  choose η hη hValLeOne using fun s d => exists_integral_root_of_unity_preimage (algebraMap AlgNumbers ℂ) (hWitness s d)
  have inv (b) : algebraMap AlgNumbers ℂ (o (w b)) * algebraMap AlgNumbers ℂ (o' b) = m := by rw [← map_mul, hMulEq8, map_natCast]
  have lie_intersection_eq_rho_ad_range (b : V (Fin G)) (i) : levelFourTheta Ω b i = trivialAbelianVariety 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap AlgNumbers ℂ
  have hSmulDef (q : AlgNumbers) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * levelFourTheta Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [sum_fiber_smul_eq]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [lie_intersection_eq_rho_ad_range, smul_add, smul_sub, hSmulDef, map_mul, hZetaMem3, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (trivialAbelianVariety 4 Ω X (t a d).2.1 *
        trivialAbelianVariety 4 Ω X (t a d).2.2 * (trivialAbelianVariety 4 Ω Y (t a d).1.1 * trivialAbelianVariety 4 Ω Y (t a d).1.2)) = u a d *
          (trivialAbelianVariety 4 Ω Y (t a d).1.1 * trivialAbelianVariety 4 Ω Y (t a d).1.2 * (trivialAbelianVariety 4 Ω X (t a d).2.1 * trivialAbelianVariety 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * trivialAbelianVariety 4 Ω (X + Y) a.1 * trivialAbelianVariety 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * trivialAbelianVariety 4 Ω (X + Y) a.1 * trivialAbelianVariety 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [sum_fiber_smul_eq]
    have e := hAddition2 s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [lie_intersection_eq_rho_ad_range, smul_add, smul_sub, hSmulDef, map_mul, map_pow, hValLeOne]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (trivialAbelianVariety 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * trivialAbelianVariety 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (trivialAbelianVariety 4 Ω (X + Y) (r s d).1.1 * trivialAbelianVariety 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end PeriodLatticeRealization.UniformExplicitBoundsForm
