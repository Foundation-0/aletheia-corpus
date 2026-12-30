import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree.SymbolLiftJets
open NumberField Module MvPolynomial

section Jets
variable {R : Type} [CommRing R] {r : ℕ}

theorem jetEq_iff_sub {m : ℕ} {η η' : MvPolynomial (Fin r) R} : JetEq m η η' ↔ JetEq m (η - η') 0
    := by
  unfold JetEq
  simp [sub_eq_zero]

theorem JetEq.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : JetEq m η η') (h' : JetEq m
    η' η'') :
    JetEq m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)

theorem JetEq.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : JetEq m η η') : JetEq m η' η :=
  fun μ hμ => (h μ hμ).symm

theorem JetEq.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : JetEq m η η') (hk : k ≤ m) :
    JetEq k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)

theorem JetEq.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : JetEq m α β) (h' : JetEq m γ ε) :
    JetEq m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]

theorem JetEq.sum {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, JetEq m (α i) (β i)) : JetEq m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ

theorem JetEq.C_mul {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : JetEq m α β) :
    JetEq m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]

theorem jetEq_zero_mul {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : JetEq m α 0) (h' : JetEq k β
    0) :
    JetEq (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]

theorem JetEq.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : JetEq (m + 1) α β) (h0 :
    JetEq m α 0)
    (h' : JetEq (k + 1) α' β') (h0' : JetEq k α' 0) : JetEq (m + k + 1) (α * α') (β * β') := by
  have hβ : JetEq m β 0 := JetEq.trans' (JetEq.symm' (JetEq.mono h (Nat.le_succ m))) h0
  rw [jetEq_iff_sub] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := jetEq_zero_mul h h0'
  have h2 := jetEq_zero_mul hβ h'
  have h3 := JetEq.add (JetEq.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (JetEq.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3

theorem JetEq.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : JetEq (k + 1) α β) (h0 : JetEq k α
    0) (n : ℕ) :
    JetEq (n * k + 1) (α ^ n) (β ^ n) ∧ JetEq (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨JetEq.mul ih.1 ih.2 h h0, jetEq_zero_mul ih.2 h0⟩

theorem JetEq.prod_pow {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, JetEq 2 (α i) (β i)) (h0 : ∀ i ∈ t, JetEq 1 (α i) 0) :
    JetEq (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      JetEq (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := JetEq.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨JetEq.mul hp.1 hp.2 ih'.1 ih'.2, jetEq_zero_mul hp.2 ih'.2⟩

theorem jetEq_homogeneousPart {a : ℕ} {η : MvPolynomial (Fin r) R} (h : JetEq a η 0) :
    JetEq (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hne
      exact ite_eq_right_iff.mpr fun h => absurd h hne
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩

end Jets

section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
theorem jetEq_taylorAt_one (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    JetEq 1 (taylorAt s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold taylorAt
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [NumberField F] in
theorem taylorAt_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorAt s (P + Q) = taylorAt s P + taylorAt s Q := map_add _ P Q

omit [NumberField F] in
theorem taylorAt_mul (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorAt s (P * Q) = taylorAt s P * taylorAt s Q := map_mul _ P Q

omit [NumberField F] in
theorem taylorAt_sum {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    taylorAt s (∑ i ∈ t, P i) = ∑ i ∈ t, taylorAt s (P i) := map_sum _ P t

omit [NumberField F] in
theorem taylorAt_prod_pow {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : taylorAt s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, taylorAt s (P i) ^ n i := by
  simp only [taylorAt, map_prod, map_pow]

omit [NumberField F] in
theorem taylorAt_prod {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    taylorAt s (∏ i ∈ t, P i) = ∏ i ∈ t, taylorAt s (P i) := map_prod _ P t

omit [NumberField F] in
theorem exists_jetEq_of_mem_pow {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      JetEq (n + 1) (taylorAt s x) (∑ f, C (q f) * taylorAt s (∏ k, κ (f k))) := by
  classical
  have hκ1 : ∀ j, JetEq 1 (taylorAt s (κ j)) 0 := fun j => by
    have h := jetEq_taylorAt_one s (κ j)
    rwa [hκ j, map_zero] at h
  have hzero : ∀ α : MvPolynomial (Fin r) (𝓞 F), JetEq 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have hprod : ∀ (i : ℕ) (f : Fin i → ι), JetEq i (taylorAt s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hzero _
    | succ i ih =>
      intro f
      have h := jetEq_zero_mul (hκ1 (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, taylorAt, map_mul] using h
  have hterm : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      JetEq i (∑ f, C (q f) * taylorAt s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := JetEq.sum (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * taylorAt s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using jetEq_zero_mul (hzero (C (q f))) (hprod i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      JetEq (n + 1) (taylorAt s x) (∑ f, C (q f) * taylorAt s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [taylorAt] using jetEq_taylorAt_one s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := JetEq.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [taylorAt, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * taylorAt s (κ j) with hAdef
    set Bx : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * taylorAt s (∏ k, κ (f k)) with hBdef
    have hA : JetEq 2 (taylorAt s (∑ j, c j * κ j)) A := by
      have h := JetEq.sum (m := 2) (Finset.univ : Finset ι)
        (α := fun j => taylorAt s (c j) * taylorAt s (κ j))
        (β := fun j => C (aeval s (c j)) * taylorAt s (κ j))
        (fun j _ => JetEq.mul (m := 0) (k := 1) (jetEq_taylorAt_one s (c j)) (hzero _)
          (fun μ _ => rfl) (hκ1 j))
      rw [hAdef]
      simpa only [taylorAt, map_sum, map_mul] using h
    have hA0 : JetEq 1 A 0 := by
      have h := JetEq.sum (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * taylorAt s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using jetEq_zero_mul (hzero (C (aeval s (c j)))) (hκ1
            j))
      rw [hAdef]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : JetEq 1 (taylorAt s (∑ j, c j * κ j)) 0 := JetEq.trans' (JetEq.mono hA (by
        norm_num)) hA0
    have hx0 : JetEq i (taylorAt s x) 0 := JetEq.trans' (JetEq.mono hq (Nat.le_succ i)) (hterm i q)
    have h := JetEq.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * Bx = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * taylorAt s (∏ k, κ (g k)) := by
      rw [hAdef, hBdef, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        taylorAt, map_mul]
      ring
    rw [← hsum]
    simpa only [taylorAt, map_mul] using h

end Taylor


section Bounds
variable {r : ℕ} {ℓ : ℝ}

theorem PolyLe.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : PolyLe ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : PolyLe ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩

theorem PolyLe.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : PolyLe ℓ k P B)
    (h' : PolyLe ℓ k P' B') : PolyLe ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)

theorem PolyLe.sum {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, PolyLe ℓ k (P i) (B i)) : PolyLe ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact PolyLe.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))

theorem polyLe_one : PolyLe (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp

theorem PolyLe.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), PolyLe ℓ k P B → PolyLe ℓ k'
        P' B' →
      PolyLe ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : PolyLe ℓ k p b) (n : ℕ) :
    PolyLe ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (polyLe_one (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine PolyLe.mono h1 (le_of_eq (by ring)) ?_
    have hkr : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg hkr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem PolyLe.prod_pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), PolyLe ℓ k P B → PolyLe ℓ k'
        P' B' →
      PolyLe ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, PolyLe ℓ k (p i) b) :
    PolyLe ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (polyLe_one (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := PolyLe.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine PolyLe.mono h1 (le_of_eq (by ring)) ?_
      have hkr : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg hkr hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]

end Bounds

end AbcNumberFields.DegreeFree.SymbolLiftJets
