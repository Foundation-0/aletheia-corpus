import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

section Jets
variable {R : Type} [CommRing R] {r : ℕ}

private def VanishBelow (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma vanishBelow_zero (p : MvPolynomial (Fin r) R) : VanishBelow 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma VanishBelow.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : VanishBelow a p)
    (hb : b ≤ a) : VanishBelow b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma VanishBelow.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : VanishBelow a p)
    (hq : VanishBelow b q) : VanishBelow (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma vanishBelow_one {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    VanishBelow 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma VanishBelow.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : VanishBelow a p) (k : ℕ) :
    VanishBelow (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact vanishBelow_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma vanishBelow_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, VanishBelow (a i) (f i)) :
    VanishBelow (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishBelow_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma vanishBelow_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, VanishBelow n (f i)) : VanishBelow n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma vanishBelow_aeval {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : VanishBelow n p) : VanishBelow n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine vanishBelow_sum _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have hprod : VanishBelow d.degree (∏ i, Φ i ^ d i) := by
    have := vanishBelow_prod Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (vanishBelow_one (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (vanishBelow_zero (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (hprod.mono hn)

private lemma jetEq_aeval {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : JetEq m η η') : JetEq m (aeval Φ η) (aeval Φ η') := by
  have hd : VanishBelow m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := vanishBelow_aeval hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end Jets

section Sizes
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma constantCoeff_taylorAt (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (taylorAt s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorAt]
  | add p q hp hq => simp only [taylorAt, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [taylorAt, map_mul] at hp ⊢; rw [hp]; simp

private lemma mem_relations_of_jetEq {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ relations s)
    (h : JetEq m (taylorAt s P') (taylorAt s P)) : P' ∈ relations s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (taylorAt s P') = constantCoeff (taylorAt s P) at h0
  rw [constantCoeff_taylorAt, constantCoeff_taylorAt] at h0
  simp only [relations, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma degree_lt_of_mem_exps {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ exps r m) :
    μ.degree < m := by
  simp only [exps, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma apply_le_degree (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma logRootDisc_nonneg : 0 ≤ logRootDisc F := by
  unfold logRootDisc
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma two_le_coverRadius : 2 ≤ coverRadius F := by
  unfold coverRadius
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp (logRootDisc_nonneg F)
  have hd2 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma log_coverRadius_le : Real.log (coverRadius F) ≤ differentSize F := by
  unfold differentSize
  have hc := two_le_coverRadius F
  have := Real.log_le_log (by linarith) (by linarith : coverRadius F ≤ 3 * coverRadius F)
  linarith [logRootDisc_nonneg F]

variable (F) in
private lemma differentSize_nonneg : 0 ≤ differentSize F := by
  have := Real.log_nonneg (by linarith [two_le_coverRadius F] : (1 : ℝ) ≤ coverRadius F)
  linarith [log_coverRadius_le F]

variable (F) in
private lemma log_basisLoss_nonneg : 0 ≤ Real.log (basisLoss F) := by
  unfold basisLoss
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma two_le_digits : (2 : ℝ) ≤ digits F := by
  unfold digits
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma eight_pow_le (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma exp_add_exp_le {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end Sizes

theorem existsPolyFlagOf : ExistsPolyFlagOf := by
  intro hcond hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ hδs hδrel harel
  obtain ⟨hℓ0, hℓr, hΛsize⟩ := hs.size
  have hds0 := differentSize_nonneg F
  have hbl := log_basisLoss_nonneg F
  have hdg := two_le_digits F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have hrΛ : (r : ℝ) ≤ Λ := by linarith
  have hdsΛ : differentSize F ≤ Λ := by linarith
  have hℓΛ : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 hℓ0
    linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hL0 : 0 ≤ Λ + digits F := by linarith
  have hH0 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + digits F) := mul_nonneg (by positivity) hL0
  have hE0 : (0 : ℝ) ≤ m ^ 5 * differentSize F + 40 * m ^ 4 * (r + digits F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) hds0) (by positivity)
  have hone : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have hexps : exps r m = ∅ := by
      unfold exps
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hexps]
      simp
    · rw [hone]
      exact Real.one_le_exp hH0
    · simp [hexps]
    · simp [hexps]
    · rw [hexps, Finset.sum_empty]
      exact hE0
  have hm2 : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (value s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.system.lift x
    exact ⟨c, hc⟩
  have hγ0 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have hcondγ := hcond F r m s δ hsurj hδrel
  have hγh : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * differentSize F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (differentSize F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) hδs _
      _ = Real.exp (m ^ 3 * differentSize F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hcR2 := two_le_coverRadius F
  have hlcR := log_coverRadius_le F
  have hlcR0 : 0 ≤ Real.log (coverRadius F) := Real.log_nonneg (by linarith)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = Real.log (coverRadius F) + m ^ 3 * differentSize F := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have hM3ds : 0 ≤ (m : ℝ) ^ 3 * differentSize F := mul_nonneg (by positivity) hds0
  have hβ0 : 0 ≤ β := by rw [hβdef]; linarith
  have hβA : β ≤ A := by
    rw [hAdef]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have hA0 : 0 ≤ A := by linarith
  have hγβ : coverRadius F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [hβdef, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left hγh (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A hm2 h12 hγ0 hcondγ harel hγβ hβA
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.h_low i).1
  have hsh := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 hℓ0 hβ0 hAdef.ge hΦ hγ0 hcondγ hγβ
  obtain ⟨⟨rank, hrinj, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have hΦ0 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + digits F) ≤ (m : ℝ) ^ 5 * (Λ + digits F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) hL0
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + digits F) := by
    have p1 : (m : ℝ) ^ 3 * differentSize F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left hdsΛ (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left hrΛ (by positivity)
    have p4 : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 hΛ0
    have p5 : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left hΛ0 (one_le_pow₀ hM1)
    have p7 : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + digits F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have p8 : 0 ≤ (m : ℝ) ^ 3 * digits F := by positivity
    rw [hAdef, hβdef]
    linarith
  have hH5 : 500 * (m : ℝ) ^ 5 * (Λ + digits F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + digits F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) hL0
  have hM5L : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + digits F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have hrL : (m : ℝ) ^ 3 * (r + digits F) ≤ (m : ℝ) ^ 3 * (Λ + digits F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + digits F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, hrinj, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨hγ0, hγh.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * differentSize F ≤ (m : ℝ) ^ 3 * (Λ + digits F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [hone]; exact Real.one_le_exp hH0⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degree_lt_of_mem_exps hμ).le
    have ha1 : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast apply_le_degree μ i₁
    have ha2 : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast apply_le_degree μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) ≤
          (m : ℝ) ^ 3 * differentSize F := by
      split_ifs
      · exact ⟨hM3ds, le_rfl⟩
      · exact ⟨le_rfl, hM3ds⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul hℓΛ hD (Nat.cast_nonneg _) hΛ0
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg hℓ0 (Nat.cast_nonneg _)
    have e3 : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha2.trans hD) hA0
    have e4 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0
    have e5 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha1.trans hD) hA0
    have e6 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0
    have e7 : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + digits F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have e8 : (m : ℝ) ^ 3 * differentSize F ≤ (m : ℝ) ^ 3 * (Λ + digits F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e9 : (m : ℝ) * 2 ≤ m * (Λ + digits F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e10 : Λ * m ≤ m * (Λ + digits F) := by
      have : 0 ≤ (m : ℝ) * digits F := by positivity
      linarith
    have e11 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + digits F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have hdeg := degree_lt_of_mem_exps hμ
    obtain ⟨P, hPrel, hPcoeff, hPzero, hPle⟩ := hsh μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) := by
      split_ifs
      · exact hγh
      · simp
    obtain ⟨P', hP'eq, hP'le⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hPle
    refine ⟨P', mem_relations_of_jetEq (by omega) hPrel hP'eq, ?_, ?_, ?_⟩
    · rw [jetEq_aeval hΦ0 hP'eq μ hdeg]
      exact hPcoeff
    · intro ν hν hlt
      rw [jetEq_aeval hΦ0 hP'eq ν (degree_lt_of_mem_exps hν)]
      refine hPzero ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨hP'le.1, fun ν => (hP'le.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + digits F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + digits F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (eight_pow_le m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hfirst : 30 * (m : ℝ) ^ 3 * (r + digits F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + digits F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + digits F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have hsecond : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + digits F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + digits F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + digits F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + digits F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + digits F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + digits F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (exp_add_exp_le hfirst hsecond)
  · have hterm : ∀ μ ∈ exps r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + digits F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ exps r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + digits F) + 3 * m) ≤
        ∑ μ ∈ exps r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + digits F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ exps r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * differentSize F else 0) ≤
        ∑ μ ∈ (exps r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * differentSize F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) hM3ds
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hcardR : ((exps r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have hpureR : (((exps r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + digits F := by linarith
    have k1 := mul_le_mul_of_nonneg_right hcardR
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + digits F) + 3 * m))
    have k2 : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + digits F) + 3 * m) ≤
        40 * m ^ 4 * (r + digits F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + digits F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have f3 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have k4 := mul_le_mul_of_nonneg_right hpureR
      (mul_nonneg (by positivity) hM3ds : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * differentSize F))
    linarith

end AbcNumberFields.DegreeFree
