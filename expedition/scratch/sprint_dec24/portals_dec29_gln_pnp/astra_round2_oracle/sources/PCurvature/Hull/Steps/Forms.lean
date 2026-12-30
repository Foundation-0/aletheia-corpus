import PCurvature.Hull.Steps.Linear
import PCurvature.Hull.Steps.Duality
namespace PCurvatureTheory.Hull.Steps
open Real Finset Matrix NumberField Module Filter
open Fintype (card)

variable {F : Type} [Field F] [NumberField F]

section
variable {I ι : Type} [Fintype I]

def comb (ω : I → F) : (ι × I → ℤ) →+ ι → F := .mk' (fun v j => ∑ k, (v (j, k) : ℚ) • ω k) fun _ _ => by ext; simp [add_smul, sum_add_distrib]

theorem comb_apply (ω : I → F) (v) (j : ι) : comb ω v j = ∑ k, (v (j, k) : ℚ) • ω k := rfl

theorem integral_comb {ω : I → F} (h : ∀ k, IsIntegral ℤ (ω k)) (v) (j : ι) : IsIntegral ℤ (comb ω v j) :=
  .sum _ fun k _ => Int.cast_smul_eq_zsmul ℚ _ (ω k) ▸ (h k).zsmul _

theorem low_comb {ω : I → F} (h : ∀ k, IsIntegral ℤ (ω k)) {C r : ℝ} (l : ∑ k, house (ω k) ≤ C) (p : 0 ≤ r) {v : ι × I → ℤ} (b : ∀ p, |(v p : ℝ)| ≤ r) :
    Low (C * r) (comb ω v) := fun j => ⟨integral_comb h v j, by
  grw [comb_apply, house_sum_le_sum_house, ← l, sum_mul]
  refine sum_le_sum fun k _ => ?_
  have := house_nonneg (ω k)
  grw [Int.cast_smul_eq_zsmul, zsmul_eq_mul', house_mul_le, house_intCast, Int.cast_abs, b]⟩

theorem exists_dual (b : Basis I ℚ F) : ∃ (t : F →ₗ[ℚ] ℚ) (ω : I → F), (∀ k, IsIntegral ℤ (ω k)) ∧ ∀ k y, t (ω k * y) = b.repr y k := by
  classical
  obtain ⟨c, n, h⟩ := exists_integral_multiples ℤ ℚ (univ.image b.traceDual)
  refine ⟨(c : ℚ)⁻¹ • Algebra.trace ℚ F, fun k => c • b.traceDual k, fun k => h _ (by simp), fun k y => ?_⟩
  conv_rhs => rw [← b.traceDual_traceDual, Basis.traceDual_repr_apply]
  rw [smul_mul_assoc, map_zsmul]; simp [n, mul_comm y]
end

variable (F) in
theorem exists_duality : ∃ C ≥ (0 : ℝ), ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (E : Matrix ι' ι F) (q : ℕ) [NeZero q] (δ ρ : ℝ), (∀ u v, IsIntegral ℤ (E u v)) →
    0 < δ → δ ≤ 1 → 0 ≤ ρ → q ^ (card ι' * finrank ℚ F) * exp (-δ * ρ) ≤ δ → ∀ x : ι → F,
    (∀ μ (φ : ι → F), Low (C * q) μ → (∀ j, IsIntegral ℤ (φ j)) → Low (C * (5 * (card ι * finrank ℚ F * δ * q))) (μ ᵥ* E + q • φ) → (μ ᵥ* E + q • φ) ⬝ᵥ x = 0) →
    x ∈ Submodule.span F {v | Low (C * (2 * ρ + 2)) v ∧ ∀ l, ∃ y, IsIntegral ℤ y ∧ (E *ᵥ v) l = q * y} := by
  classical
  obtain ⟨I, _, b, hb, int⟩ : ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ F), (∀ k, IsIntegral ℤ (b k)) ∧ ∀ y, IsIntegral ℤ y → ∀ k, ∃ z : ℤ, z = b.repr y k :=
    ⟨_, inferInstance, integralBasis F, fun k => integralBasis_apply F k ▸ RingOfIntegers.isIntegral_coe _, fun y h k => ⟨_, (integralBasis_repr_apply F ⟨y, h⟩ k).symm⟩⟩
  obtain ⟨t, ω, hω, dual⟩ := exists_dual b
  refine ⟨max (∑ k, house (b k)) (∑ k, house (ω k)), le_max_of_le_left (sum_nonneg fun _ _ => house_nonneg _), fun {ι ι'} _ _ E q _ δ ρ hE pos le ρ0 big x h => ?_⟩
  choose E' e using fun (p : ι' × I) (p' : ι × I) => int _ ((hE p.1 p'.1).mul (hb p'.2)) p.2
  have coord {ι : Type} (v) (j : ι) k : b.repr (comb b v j) k = v (j, k) := congrFun (b.repr_sum_self _) k
  have pair {ι : Type} (v) (j : ι) y : t (comb ω v j * y) = ∑ k, v (j, k) * b.repr y k := by simp [comb_apply, sum_mul, dual]
  have right v : E *ᵥ comb b v = comb b (of E' *ᵥ v) := funext fun l => b.ext_elem fun k => by
    rw [coord]; simp [mulVec, dotProduct, comb_apply, mul_sum, Fintype.sum_prod_type, e, mul_comm]
  have left μ : comb ω (μ ᵥ* of E') = comb ω μ ᵥ* E := funext fun j => b.ext_elem fun k => by
    have : t ∘ₗ .mulLeft ℚ (comb ω (μ ᵥ* of E') j) = t ∘ₗ .mulLeft ℚ ((comb ω μ ᵥ* E) j) := b.ext fun k => by
      simp [pair, Finsupp.single_apply, vecMul, dotProduct, sum_mul, mul_assoc, Fintype.sum_prod_type, e]
    simpa [← dual, mul_comm] using congr($this (ω k))
  by_contra n
  obtain ⟨f, n, z⟩ := Submodule.exists_le_ker_of_notMem (mt (Submodule.restrictScalars_mem ℚ ..).1 n)
  have val y : ∑ p : ι × I, (f (Pi.single p.1 (b p.2)) : ℝ) * b.repr (y p.1) p.2 = f y := by
    conv_rhs => rw [← (Pi.basis fun _ => b).sum_repr y]
    simp [Fintype.sum_prod_type, Fintype.sum_sigma, mul_comm, -Basis.sum_repr]
  rw [finrank_eq_card_basis b] at big h
  refine n (Rat.cast_eq_zero.1 ((val x).symm.trans (duality (q := q) (ρ := ρ) pos le (by simpa using big) (of E') (fun v l d => ?_) fun μ φ l s => ?_)))
  · have : f (comb b v) = 0 := z (Submodule.subset_span ⟨low_comb hb (le_max_left ..) (by positivity) fun p => (norm_le_pi_norm v p).trans l, fun l => by
      choose y d using d
      exact ⟨_, integral_comb hb y l, by rw [right, show of E' *ᵥ v = q • y from funext d, map_nsmul]; simp⟩⟩)
    simpa [coord, this] using val (comb b v)
  have := h (comb ω μ) (comb ω φ) (low_comb hω (le_max_right ..) q.cast_nonneg fun p => mod_cast l p) (integral_comb hω φ)
  rw [← left, ← map_nsmul, ← map_add] at this
  generalize μ ᵥ* of E' + q • φ = ψ at *
  have := congrArg t (this (low_comb hω (le_max_right ..) (by positivity) (by simpa using s)))
  simp only [dotProduct, map_sum, pair, map_zero] at this
  rw [Fintype.sum_prod_type]; exact_mod_cast this

variable {α : Type} {l : Filter α} {N : α → ℕ} {ι ι' : α → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {E : ∀ i, Matrix (ι' i) (ι i) F} {a a' c : ℝ} {q : ℕ}

theorem exists_forms (t : Tendsto N l atTop) (p : ∀ ε > 0, ∀ᶠ i in l, card (ι i) ≤ exp (ε * N i)) (p' : ∀ ε > 0, ∀ᶠ i in l, card (ι' i) ≤ exp (ε * N i))
    (w : ∀ᶠ i in l, ∀ u, Low (exp (c * N i)) (E i u)) (a0 : 0 ≤ a') (lt : a' < a) [NeZero q] (big : c + 2 * a ≤ log q) :
    ∀ᶠ i in l, ∃ (μ : Matrix (ι i) (ι' i) F) (φ : Matrix (ι i) (ι i) F), (∀ u, Low (exp ((a + log q) * N i)) (μ u)) ∧ (∀ u v, IsIntegral ℤ (φ u v)) ∧
      (∀ u, Low (exp ((log q - a') * N i)) ((μ * E i + (q ^ N i : F) • φ) u)) ∧
      LinearMap.ker (μ * E i + (q ^ N i : F) • φ).mulVecLin ≤ .span F {v | Low (exp (a * N i)) v ∧ E i *ᵥ v = 0} := by
  obtain ⟨C, C0, h⟩ := exists_duality F
  obtain ⟨η, η0, rfl⟩ : ∃ η > 0, a = a' + 5 * η := ⟨(a - a') / 5, by linarith, by ring⟩
  generalize finrank ℚ F = d at h
  have large (K : ℝ) : ∀ᶠ i in l, K ≤ exp (η * N i) := (tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp t).const_mul_atTop η0)).eventually_ge_atTop K
  filter_upwards [p η η0, p' η η0, w, large (4 * C), large (5 * C * d), (tendsto_natCast_atTop_atTop.comp t).eventually_gt_atTop (0 : ℝ),
    ((tendsto_exp_mul_div_rpow_atTop 1 η η0).comp (tendsto_natCast_atTop_atTop.comp t)).eventually_ge_atTop (log q * d + (a' + 2 * η))] with i p p' w l₁ l₂ N0 l₃
  simp only [Function.comp, rpow_one] at N0 l₃
  rw [le_div_iff₀ N0] at l₃
  have pow : ((q ^ N i : ℕ) : ℝ) = exp (log q * N i) := by rw [mul_comm, exp_nat_mul, exp_log (mod_cast NeZero.pos q), Nat.cast_pow]
  obtain ⟨ψ, m, s⟩ := exists_rows (S := {ψ | Low (exp ((log q - a') * N i)) ψ ∧ ∃ μ φ, Low (exp ((a' + 5 * η + log q) * N i)) μ ∧ (∀ j, IsIntegral ℤ (φ j : F)) ∧
    μ ᵥ* E i + q ^ N i • φ = ψ}) ⟨low_zero (exp_nonneg _), 0, 0, low_zero (exp_nonneg _), fun _ => isIntegral_zero, by simp⟩
  choose low μ φ hμ hφ e using m
  have e : of μ * E i + (q ^ N i : F) • of φ = ψ := by ext u v; simp [← e, mul_apply, vecMul, dotProduct]
  refine ⟨of μ, of φ, hμ, hφ, e ▸ low, e ▸ fun x z => ?_⟩
  refine Submodule.span_mono ?_ (h (E i) (q ^ N i) (exp (-(a' + 2 * η) * N i)) (exp ((a' + 4 * η) * N i)) (fun u v => (w u v).1)
    (exp_pos _) (exp_le_one_iff.2 (by nlinarith)) (exp_nonneg _) ?_ x fun μ φ b int k => ?_)
  · rintro v ⟨b, k⟩
    have b : Low (exp ((a' + 5 * η) * N i)) v := low_mono b (by
      rw [show (a' + 5 * η) * N i = η * N i + (a' + 4 * η) * N i by ring, exp_add]
      nlinarith [one_le_exp (x := (a' + 4 * η) * N i) (by positivity)])
    refine ⟨b, funext fun u => by_contra fun n => ?_⟩
    obtain ⟨y, int, k⟩ := k u
    have := (low_mulVec w b u).2
    rw [k, house_nat_mul, pow] at this
    grw [← one_le_house_of_isIntegral int (right_ne_zero_of_mul (k ▸ n)), p] at this
    simp only [mul_one, ← exp_add, exp_le_exp] at this; nlinarith
  · rw [pow, ← exp_nat_mul, neg_mul, ← exp_add, ← exp_add, exp_le_exp, show -(a' + 2 * η) * N i + (a' + 4 * η) * N i = η * N i + η * N i by ring, exp_add]
    push_cast
    linarith [mul_le_mul_of_nonneg_left l₃ (exp_nonneg (η * N i)), mul_le_mul_of_nonneg_left p' (show 0 ≤ log q * d * N i by positivity),
      mul_le_mul_of_nonneg_left (one_le_exp (x := η * N i) (by positivity)) (show 0 ≤ (a' + 2 * η) * N i by positivity)]
  have m : μ ᵥ* E i + q ^ N i • φ ∈ Submodule.span F (.range ψ.row) := by
    refine s ▸ Submodule.subset_span ⟨low_mono k ?_, μ, φ, low_mono b ?_, int, rfl⟩
    · calc _ = 5 * C * d * card (ι i) * exp (-(a' + 2 * η) * N i) * exp (log q * N i) := by rw [pow]; ring
        _ ≤ _ := by grw [l₂, p]; simp only [← exp_add, exp_le_exp]; linarith
    · grw [pow, show C ≤ exp (η * N i) by linarith, ← exp_add, exp_le_exp]; nlinarith
  obtain ⟨y, e⟩ := (range_vecMulLinear ψ).ge m
  rw [← e, vecMulLinear_apply, ← dotProduct_mulVec, show ψ *ᵥ x = 0 from z, dotProduct_zero]

end PCurvatureTheory.Hull.Steps
