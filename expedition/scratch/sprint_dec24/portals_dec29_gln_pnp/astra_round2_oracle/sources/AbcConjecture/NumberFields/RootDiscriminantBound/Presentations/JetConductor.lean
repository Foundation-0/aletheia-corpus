import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField MvPolynomial

section OrderIdeal
variable {R : Type} [CommRing R] {r : ℕ}

private def orderIdeal (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem mem_orderIdeal {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ orderIdeal R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem mem_orderIdeal_zero (η : MvPolynomial (Fin r) R) : η ∈ orderIdeal R r 0 :=
  mem_orderIdeal.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem orderIdeal_anti {a b : ℕ} (h : a ≤ b) : orderIdeal R r b ≤ orderIdeal R r a :=
  fun _ hη => mem_orderIdeal.2 fun μ hμ => mem_orderIdeal.1 hη μ (lt_of_lt_of_le hμ h)

private theorem mul_mem_orderIdeal {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ orderIdeal R r a) (hy : y ∈ orderIdeal R r b) : x * y ∈ orderIdeal R r (a + b) := by
  classical
  refine mem_orderIdeal.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [mem_orderIdeal.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [mem_orderIdeal.1 hy _ h2]

private theorem X_mem_orderIdeal (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ orderIdeal R r 1 := by
  refine mem_orderIdeal.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem monomial_mem_orderIdeal (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ orderIdeal R r ν.degree := by
  classical
  refine mem_orderIdeal.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem sub_mem_orderIdeal_one {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ orderIdeal R r 1 := by
  refine mem_orderIdeal.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem jetEq_iff {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    JetEq m η η' ↔ η - η' ∈ orderIdeal R r m := by
  simp only [JetEq, mem_orderIdeal, coeff_sub, sub_eq_zero]

private theorem prod_sub_prod_mem {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ orderIdeal R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ orderIdeal R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ orderIdeal R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ orderIdeal R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨mem_orderIdeal_zero _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have hk1 := hx k (Finset.mem_insert_self k S)
    have hk2 := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨mul_mem_orderIdeal hk1 h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mul_mem_orderIdeal hk2 h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ orderIdeal R r (a k) := by
        have h4 := Ideal.sub_mem _ hk1 (orderIdeal_anti (Nat.le_succ _) hk2)
        simpa using h4
      have h5 := mul_mem_orderIdeal hyk h2
      rwa [← add_assoc] at h5

private theorem pow_sub_pow_mem {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ orderIdeal R r a) (hxy : x - y ∈ orderIdeal R r (a + 1)) (n : ℕ) :
    x ^ n ∈ orderIdeal R r (n * a) ∧ x ^ n - y ^ n ∈ orderIdeal R r (n * a + 1) := by
  have h := prod_sub_prod_mem (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end OrderIdeal

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem taylorAt_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorAt s (P + Q) = taylorAt s P + taylorAt s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem taylorAt_mul (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorAt s (P * Q) = taylorAt s P * taylorAt s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem taylorAt_pow (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    taylorAt s (P ^ n) = taylorAt s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem taylorAt_prod {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : taylorAt s (∏ k ∈ S, P k) = ∏ k ∈ S, taylorAt s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem taylorAt_zero (s : Fin r → 𝓞 F) : taylorAt s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem coeff_zero_taylorAt (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (taylorAt s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem exists_aeval_eq (s : Fin r → 𝓞 F) (hs : Function.Surjective (value s)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a := by
  obtain ⟨c, rfl⟩ := hs a
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [value, jetRow]

private def NearTaylor (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - taylorAt s P ∈ orderIdeal (𝓞 F) r m

private theorem nearTaylor_of_mem (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ orderIdeal (𝓞 F) r m) : NearTaylor s m η :=
  ⟨0, by rwa [taylorAt_zero, sub_zero]⟩

private theorem NearTaylor.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : NearTaylor s m η) (h' : NearTaylor s m η') : NearTaylor s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [taylorAt_add, show η + η' - (taylorAt s P + taylorAt s P') =
    (η - taylorAt s P) + (η' - taylorAt s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem nearTaylor_sum {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, NearTaylor s m (η k)) :
    NearTaylor s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (NearTaylor s m) (fun _ _ => NearTaylor.add)
    (nearTaylor_of_mem s (Submodule.zero_mem _)) h

private theorem NearTaylor.taylorAt_mul {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : NearTaylor s m η) (Q : MvPolynomial (Fin r) ℤ) : NearTaylor s m (taylorAt s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [AbcNumberFields.DegreeFree.taylorAt_mul, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem nearTaylor_pow_mul_monomial {s : Fin r → 𝓞 F} (hs : Function.Surjective (value s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - taylorAt s (Q i) ∈ orderIdeal (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    NearTaylor s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨Pa, hPa⟩ := exists_aeval_eq s hs a
  have hXd : ∀ i, d * X i ∈ orderIdeal (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (X_mem_orderIdeal i)
  have hpow : ∀ i, (d * X i) ^ μ i ∈ orderIdeal (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - taylorAt s (Q i) ^ μ i ∈ orderIdeal (𝓞 F) r (μ i + 1) := fun i => by
    simpa using pow_sub_pow_mem (hXd i) (hQ i) (μ i)
  have hprod := prod_sub_prod_mem μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => taylorAt s (Q i) ^ μ i) (fun i _ => (hpow i).1) (fun i _ => (hpow i).2)
  rw [← Finsupp.degree_apply] at hprod
  have hCa : C a - taylorAt s Pa ∈ orderIdeal (𝓞 F) r 1 := by
    have h := sub_mem_orderIdeal_one (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := sub_mem_orderIdeal_one (R := 𝓞 F) (η := taylorAt s Pa)
      ((coeff_zero_taylorAt s Pa).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨Pa * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, AbcNumberFields.DegreeFree.taylorAt_mul, taylorAt_prod]
  simp only [taylorAt_pow]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      taylorAt s Pa * ∏ i ∈ μ.support, taylorAt s (Q i) ^ μ i =
      (C a - taylorAt s Pa) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        taylorAt s Pa * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, taylorAt s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hprod.2)
  have h := mul_mem_orderIdeal hCa hprod.1
  rwa [add_comm 1] at h

private theorem nearTaylor_pow_mul {s : Fin r → 𝓞 F} (hs : Function.Surjective (value s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - taylorAt s (Q i) ∈ orderIdeal (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ orderIdeal (𝓞 F) r j) :
    NearTaylor s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine nearTaylor_sum _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [mem_orderIdeal.1 hη ν h, monomial_zero, mul_zero]
    exact nearTaylor_of_mem s (Submodule.zero_mem _)
  · subst h
    exact nearTaylor_pow_mul_monomial hs hQ ν _
  · exact nearTaylor_of_mem s (Ideal.mul_mem_left _ _
      (orderIdeal_anti (by omega) (monomial_mem_orderIdeal ν _)))

private theorem nearTaylor_pow_sq_mul {s : Fin r → 𝓞 F} (hs : Function.Surjective (value s))
    {Pδ : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, taylorAt s Pδ * X i - taylorAt s (Q i) ∈ orderIdeal (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : NearTaylor s k (taylorAt s Pδ ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact nearTaylor_of_mem s (mem_orderIdeal_zero _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := nearTaylor_pow_mul hs hQ k hP
    refine ⟨Pδ ^ (2 * k + 1) * P + Pδ ^ (k + 1) * Q', ?_⟩
    rw [taylorAt_add, AbcNumberFields.DegreeFree.taylorAt_mul, AbcNumberFields.DegreeFree.taylorAt_mul, taylorAt_pow,
      taylorAt_pow]
    rw [show taylorAt s Pδ ^ ((k + 1) ^ 2) * η -
        (taylorAt s Pδ ^ (2 * k + 1) * taylorAt s P + taylorAt s Pδ ^ (k + 1) * taylorAt s Q') =
        taylorAt s Pδ ^ (k + 1) * (taylorAt s Pδ ^ k * (taylorAt s Pδ ^ (k ^ 2) * η -
          taylorAt s P) - taylorAt s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem sq_le_of_cube_lt {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem jetConductor_holds : JetConductor := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨Pδ, hPδ⟩ := exists_aeval_eq s hs δ
  set d := taylorAt s Pδ with hd
  have hε : C δ - d ∈ orderIdeal (𝓞 F) r 1 := by
    have h := sub_mem_orderIdeal_one (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := sub_mem_orderIdeal_one (R := 𝓞 F) (η := d) ((coeff_zero_taylorAt s Pδ).trans hPδ)
    simpa using Ideal.sub_mem _ h h'
  have hdX : ∀ i, d * X i - taylorAt s (Q i) ∈ orderIdeal (𝓞 F) r 2 := fun i => by
    have h1 := mul_mem_orderIdeal hε (X_mem_orderIdeal (R := 𝓞 F) i)
    have h2 := (jetEq_iff (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - taylorAt s (Q i) =
      -((C δ - d) * X i) - (taylorAt s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have hmain : NearTaylor s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine nearTaylor_sum _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases hkm : m ≤ m ^ 3 - k
    · refine nearTaylor_of_mem s ?_
      have h := (pow_sub_pow_mem (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (orderIdeal_anti hkm h)
    · have hk2 : m ^ 2 ≤ k := sq_le_of_cube_lt hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (nearTaylor_pow_sq_mul hs hdX m ((C δ - d) ^ (m ^ 3 - k) * c * η)).taylorAt_mul
        (Pδ ^ (k - m ^ 2))
      rw [taylorAt_pow, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel hk2, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := hmain
  exact ⟨P, (jetEq_iff (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end AbcNumberFields.DegreeFree
