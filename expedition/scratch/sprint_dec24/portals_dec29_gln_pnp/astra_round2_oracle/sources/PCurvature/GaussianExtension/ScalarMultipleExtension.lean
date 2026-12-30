import PCurvature.GaussianExtension.GermFamilies
import PCurvature.GaussianExtension.HolomorphicSiegelLemma

noncomputable section
namespace PCurvatureTheory.Gain
open Metric PowerSeries Matrix
open Fintype (card)
variable {P : Finset ℂ} {e : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι]

theorem exists_combination : ∃ C : ℕ, ∀ (m k R : ℕ) (Λ : ℝ) (Y : ℕ → ι → ℂ → ι → ℂ⟦X⟧), 0 < k → 0 < R → m ≤ R * k →
    (2 : ℕ) + (m * card ι * card ι + k : ℝ) ≤ Λ →
    (∀ j < m + k, ∀ b a, Y j b 0 a = X ^ j * (1 : Matrix ι ι ℂ⟦X⟧) a b ∧
      ∀ i < m, DifferentiableOn ℂ (fun t => coeff i (Y j b t a)) (ball 0 1) ∧ ∀ t ∈ ball 0 1, ‖coeff i (Y j b t a)‖ ≤ Λ) →
    ∃ (u : ℂ → (Fin m × ι) × ι → ℂ) (h : ℂ → Fin k → ℂ), DifferentiableOn ℂ u (ball 0 (1 / 8)) ∧ DifferentiableOn ℂ h (ball 0 (1 / 8)) ∧
      u 0 = 0 ∧ 1 ≤ ‖h 0‖ ∧ ∀ t ∈ ball 0 (1 / 8), ‖u t‖ ≤ Λ ^ (C * R) ∧ ‖h t‖ ≤ Λ ^ (C * R) ∧
        ∀ c a, X ^ m ∣ (∑ p : Fin m × ι, u t (p, c) • Y p.1 p.2 t + ∑ l : Fin k, h t l • Y (m + l) c t) a := by
  obtain ⟨C, H⟩ := exists_kernel
  refine ⟨C * (card ι * card ι + 1), fun m k R Λ Y hk hR hm hΛ hY => ?_⟩
  have : NeZero k := ⟨hk.ne'⟩
  have p₁ : (0 : ℝ) ≤ m * card ι * card ι := by positivity
  have p₂ : (0 : ℝ) ≤ k := by positivity
  push_cast at hΛ
  have lo (p : Fin m × ι) := hY p.1 (by omega) p.2
  have hi (l : Fin k) := hY (m + l) (by omega)
  obtain ⟨u, h, hu, hh, one, eq⟩ := H ((Fin m × ι) × ι) (Fin k) ((card ι * card ι + 1) * R) Λ
    (fun t => blockDiagonal fun _ => .of fun i p => coeff i.1 (Y p.1 p.2 t i.2)) (fun t => .of fun i l => coeff i.1.1 (Y (m + l) i.2 t i.1.2))
    (by positivity) (by simp; nlinarith [Nat.mul_le_mul_right (card ι * card ι) hm, Nat.zero_le (R * k)]) (by linarith) (by simp; linarith) (by simp; linarith)
    (by
      rw [← blockDiagonal_one]
      congr 1
      ext _ i p
      by_cases h : i.2 = p.2 <;> simp [(lo p _).1, one_apply, h, Prod.ext_iff, coeff_X_pow, Fin.val_inj])
    (fun a b => by
      by_cases h : a.2 = b.2
      · simpa [blockDiagonal_apply, h] using (lo b.1 a.1.2).2 a.1.1 a.1.1.2
      · simp [blockDiagonal_apply, h, show 0 ≤ Λ by linarith])
    fun a l => (hi l a.2 a.1.2).2 a.1.1 a.1.1.2
  have key (t) (ht : t ∈ ball 0 (1 / 8)) (i : Fin m) (a c) :
      ∑ p : Fin m × ι, u t (p, c) * coeff i (Y p.1 p.2 t a) + ∑ l : Fin k, h t l * coeff i (Y (m + l) c t a) = 0 := by
    have := congr_fun (eq t ht).1 ((i, a), c)
    simp only [Pi.add_apply, mulVec, dotProduct] at this
    rw [Fintype.sum_prod_type] at this
    simpa [blockDiagonal_apply, mul_comm] using this
  refine ⟨u, h, hu, hh, ?_, one, fun t ht => ⟨by simpa only [mul_assoc] using (eq t ht).2.1, by simpa only [mul_assoc] using (eq t ht).2.2,
    fun c a => X_pow_dvd_iff.2 fun i hi => by simpa using key t ht ⟨i, hi⟩ a c⟩⟩
  ext ⟨⟨i, a⟩, c⟩
  have ne (l : Fin k) : (i : ℕ) ≠ m + l := by omega
  have := key 0 (by simp) i a c
  simp only [(lo _ _).1, (hi _ _ _).1] at this
  simpa [one_apply, apply_ite (coeff (i : ℕ)), coeff_X_pow, ne, Fin.val_inj, Fintype.sum_prod_type] using this

theorem exists_coeff_le (h₀ : 0 ∉ P) (C₁ C₂ c : ℕ) : ∃ C : ℕ, ∀ (M : Cochain P (Matrix ι ι ℂ)) (n K : ℕ) (H : Matrix ι ι ℂ⟦X⟧), 0 < n → K ≤ c * n →
    (∀ a b j, ‖coeff j (H a b)‖ ≤ C₁ ^ j) → ∀ y ∈ germs M (C₂ ^ K * far · ^ K), ∀ a, ∀ i < K, BoundedByPow (2 ^ n) ‖coeff i ((H *ᵥ y) a)‖ C := by
  obtain ⟨C, hC⟩ := Germ.coeff_le h₀
  refine ⟨card ι + 1 * (c + 1 * (C₁ * c + (C₂ * c + C * (2 * c)))), fun M n K H hn hK hH y hy a i hi => ?_⟩
  have N := BoundedByPow.nat le_rfl
  simp only [mulVec, dotProduct, map_sum, coeff_mul]
  refine (BoundedByPow.nat (BoundedByPow.two_pow le_rfl hn) _).norm_sum fun b _ => (BoundedByPow.cast le_rfl hn (by simp; omega)).norm_sum fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  exact (((N C₁).raise hn (by omega)).anti (norm_nonneg _) (hH a b p.1)).norm_mul <|
    (((N C₂).raise hn hK).mul ((N C).raise hn (by rw [mul_assoc]; omega))).anti (norm_nonneg _) <|
      hC ι M _ K y (Germ.mono hy fun z _ => by gcongr; exacts [(far_pos z).le, far_le_pole P z]) b p.2

theorem exists_multiple (h₀ : 0 ∉ P) (he : 0 < e) (C₁ : ℕ) : ∃ C : ℕ, ∀ (M : ℂ → Cochain P (Matrix ι ι ℂ)) (k R : ℕ) (G H : Matrix ι ι ℂ⟦X⟧),
    0 < k → 0 < R → IsFamily e M (R * k) → G * H = 1 → (∀ b, (G · b) ∈ germs (M 0) (far · ^ (C₁ * k))) → (∀ a b j, ‖coeff j (H a b)‖ ≤ C₁ ^ j) →
    ∃ h : Polynomial ℂ, h.natDegree ≤ k ∧ (∃ j, 1 ≤ ‖h.coeff j‖) ∧
      ∀ b, Extends M ((2 ^ (R ^ 2 * k)) ^ C * far · ^ ((C₁ + 1) * k)) ((h : ℂ⟦X⟧) • (G · b)) := by
  obtain ⟨C₂, lift⟩ := exists_germFamily h₀ he ι
  obtain ⟨C₃, small⟩ := exists_coeff_le ι h₀ C₁ C₂ (C₁ + 1 + C₂)
  obtain ⟨C₄, solve⟩ := exists_combination ι
  obtain ⟨C₅, div⟩ := Germ.div_mem h₀
  let C₆ := 2 + (C₂ + card ι + card ι + 1 + 1) + 1 + C₃
  apply Exists.intro _ _
  swap
  intro M k R G H hk hR hM inv hG hH
  have hn := Nat.mul_pos hR hk
  have hn' : 0 < R ^ 2 * k := by positivity
  have kn : k ≤ R * k := Nat.le_mul_of_pos_left _ hR
  have nn : R * k ≤ R ^ 2 * k := by gcongr; nlinarith
  set m := C₂ * (R * k) with hm
  set K := (C₁ + 1) * k + m with eK
  have hK : K ≤ (C₁ + 1 + C₂) * (R * k) := by rw [add_mul, eK]; gcongr
  have hK' : K ≤ (C₁ + 1 + C₂) * (R ^ 2 * k) := hK.trans (by gcongr _ * ?_)
  have (j) (hj : j < m + k) (b) := lift M _ K hM hn (by omega) ((X ^ j : ℂ⟦X⟧) • (G · b)) <| by
    refine Germ.mono (by simpa using Germ.mul_mem h₀ (hG b) (.X ^ j)) fun z _ => ?_
    have := far_pos z
    calc _ ≤ far z ^ j * far z ^ (C₁ * k) := by gcongr; exact norm_le_far z
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (one_le_far z) (by linarith)
  choose! Y Y₀ hY using this
  have N := BoundedByPow.nat (BoundedByPow.two_pow le_rfl hn)
  obtain ⟨u, h, hu, hh, u₀, one, eq⟩ := solve m k ((C₂ + 1) * R) ((2 ^ (R * k)) ^ C₆) (fun j b t => H *ᵥ Y j b t) hk (by positivity) (by nlinarith)
    (((N 2).add ((((BoundedByPow.cast le_rfl hn hm.le).mul (N _)).mul (N _)).add (BoundedByPow.cast (c := 1) le_rfl hn (by omega)))).mono (Nat.le_add_right _ C₃)).le
    fun j hj b a => ⟨by rw [Y₀ j hj, mulVec_smul, ← mul_eq_one_comm.1 inv]; rfl, fun i hi =>
      ⟨by simp only [mulVec, dotProduct, map_sum]; exact .fun_sum fun _ _ => (hY j hj b).holo_mul _ _ _,
        fun t ht => ((small _ _ K H hn hK hH _ ((hY j hj b).mem t ht) a i (by omega)).mono (Nat.le_add_left _ _)).le⟩⟩
  rw [show (((2 : ℝ) ^ (R * k)) ^ C₆) ^ (C₄ * ((C₂ + 1) * R)) = (2 ^ (R ^ 2 * k)) ^ (C₆ * C₄ * (C₂ + 1)) by simp only [← pow_mul]; congr 1; ring] at eq
  refine ⟨∑ l : Fin k, .monomial l (h 0 l), Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => (Polynomial.natDegree_monomial_le _).trans l.2.le, ?_, fun c => ?_⟩
  · by_contra! lt
    exact one.not_gt ((pi_norm_lt_iff one_pos).2 fun l => by simpa [Polynomial.coeff_monomial, Fin.val_inj] using lt l)
  let g t := ∑ p : Fin m × ι, u t (p, c) • Y p.1 p.2 t + ∑ l : Fin k, h t l • Y (m + l) c t
  have fam : GermFamily M (1 / 8) _ g := GermFamily.add h₀
    (.sum h₀ fun p _ => ((hY p.1 (by omega) p.2).shrink (by norm_num)).smul (differentiableOn_pi.1 hu _) fun t ht => (norm_le_pi_norm _ _).trans (eq t ht).1)
    (.sum h₀ fun l _ => ((hY (m + l) (by omega) c).shrink (by norm_num)).smul (differentiableOn_pi.1 hh _) fun t ht => (norm_le_pi_norm _ _).trans (eq t ht).2.1)
  let Z t a : ℂ⟦X⟧ := .mk fun i => coeff (i + m) (g t a)
  have hZ (t) (ht : t ∈ ball 0 (1 / 8)) : (X ^ m : ℂ⟦X⟧) • Z t = g t := by
    funext a
    obtain ⟨y, hy⟩ : X ^ m ∣ g t a := by
      rw [← one_mulVec (g t), ← inv, ← mulVec_mulVec]
      exact Finset.dvd_sum fun b _ => .mul_left (by simpa only [g, mulVec_add, mulVec_sum, mulVec_smul] using (eq t ht).2.2 c b) _
    simp only [Z, Pi.smul_apply, smul_eq_mul, hy]
    congr 1
    ext; simp
  refine ⟨Z, smul_right_injective _ (pow_ne_zero m (X_ne_zero (R := ℂ))) ((hZ 0 (by simp)).trans ?_), fun a j => by simpa [Z] using fam.holo a (j + m), fun t ht => ?_⟩
  · simp only [g, u₀, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => funext fun a => ?_
    simp [Y₀ (m + l) (by omega), ← Polynomial.C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    ring
  have B := BoundedByPow.two_pow le_rfl hn'
  have N' := BoundedByPow.nat B
  have bound := (((N' (card ι + 1)).mul ((BoundedByPow.self le_rfl).raise (l := R * k) (c := 1) hn' (by omega))).mul
    (((((BoundedByPow.cast (l := m) le_rfl hn' (Nat.mul_le_mul_left C₂ nn)).mul (N' (card ι))).add (BoundedByPow.cast (l := k) (c := 1) le_rfl hn' (by omega))).mul
      ((BoundedByPow.self B).pow (C₆ * C₄ * (C₂ + 1)))).mul ((BoundedByPow.nat le_rfl C₂).raise hn' hK'))).mul ((BoundedByPow.nat le_rfl C₅).raise hn' hK')
  refine Germ.mono (div ι _ _ _ ((C₁ + 1) * k) m (hM.normLE ht) (one_le_norms _ _) _ ?_) fun z _ => mul_le_mul_of_nonneg_right bound.le (pow_nonneg (far_pos z).le _)
  rw [hZ t ht]
  exact Germ.mono (fam.mem t ht) fun z _ => le_of_eq (by simp [← eK]; ring)

end PCurvatureTheory.Gain
