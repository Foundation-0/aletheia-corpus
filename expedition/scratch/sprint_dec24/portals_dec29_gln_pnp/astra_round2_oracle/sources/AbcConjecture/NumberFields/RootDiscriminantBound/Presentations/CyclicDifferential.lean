import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.SmallRemainder

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

section Jets
variable {R : Type} [CommRing R] {r : ℕ}

private lemma eq_zero_or_single_of_degree_lt_two {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma jetEq_two {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : JetEq 2 A B := by
  intro μ hμ
  rcases eq_zero_or_single_of_degree_lt_two hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma JetEq.coeff_zero {A B : MvPolynomial (Fin r) R} (h : JetEq 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma JetEq.coeff_single {A B : MvPolynomial (Fin r) R} (h : JetEq 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma coeff_single_X (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end Jets

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma coeff_zero_taylorAt (P : MvPolynomial (Fin r) ℤ) :
    (taylorAt s P).coeff 0 = aeval s P := by
  change constantCoeff (taylorAt s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorAt]
  | add p q hp hq => simp only [taylorAt, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [taylorAt, map_mul, aeval_X] at *; rw [hp]; simp

private lemma pderiv_taylorAt (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (taylorAt s P) = taylorAt s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorAt]
  | add p q hp hq => simp only [taylorAt, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [taylorAt, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma coeff_single_taylorAt (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (taylorAt s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (taylorAt s P) 0
  rw [pderiv_taylorAt, coeff_zero_taylorAt] at h
  simpa using h.symm

private lemma aeval_surjective (hs : Function.Surjective (value s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [value, jetRow]

private def grad (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma grad_apply (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    grad s P j = aeval s (pderiv j P) := rfl

private lemma grad_add (P Q : MvPolynomial (Fin r) ℤ) : grad s (P + Q) = grad s P + grad s Q := by
  ext j; simp [grad]

private lemma grad_sub (P Q : MvPolynomial (Fin r) ℤ) : grad s (P - Q) = grad s P - grad s Q := by
  ext j; simp [grad]

private lemma grad_mul (P Q : MvPolynomial (Fin r) ℤ) :
    grad s (P * Q) = aeval s P • grad s Q + aeval s Q • grad s P := by
  ext j; simp [grad, Derivation.leibniz]

private lemma grad_pow (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    grad s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • grad s P := by
  ext j; simp [grad]; ring

private lemma grad_X (i : Fin r) : grad s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [grad, pderiv_X]
  · simp [grad, pderiv_X, h, Ne.symm h]

private lemma grad_X_sub_C (i : Fin r) (v : ℤ) : grad s (X i - C v) = Pi.single i 1 := by
  rw [grad_sub, ← grad_X s i]
  ext j; simp [grad]

private def gradients : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ grad s P = g}

private lemma exists_of_mem_gradients
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ gradients s) : ∃ P, aeval s P = 0 ∧ grad s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [grad]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], grad_add s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [grad_mul, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma eq_sum_single {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma top_le_of_single {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [eq_sum_single x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma top_le_sup_mul {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (hJ : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl hJ) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma le_span_sup_sq {P : Ideal (𝓞 F)} [hPm : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (hθP : θ ∈ P) (hθ2 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP hPm.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hθP) (Ideal.pow_le_self two_ne_zero)
    rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hPm.ne_top hle
  · rw [hassoc, pow_one]
  · rw [hassoc] at hmem
    exact absurd hmem hθ2

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma top_le_sup_smul
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [hPm : P.IsMaximal] (hP : P ≠ ⊥) (hθP : θ ∈ P)
    (hθ2 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ gradients s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ gradients s) ⊔ P • ⊤ with hK'
  have hsmul : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → grad s Q' ∈ K' → grad s Q ∈ K' := by
    intro Q Q' h h'
    have hd : grad s Q - grad s Q' ∈ K' := by
      rw [← grad_sub]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → grad s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → grad s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [grad_mul]
      exact K'.add_mem (hsmul _ ha _) (hsmul _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [grad_add]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have hθv : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → grad s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (le_span_sup_sq hP hθP hθ2 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, hθv]) ?_
    rw [grad_add, grad_mul, grad_X_sub_C, hθv]
    refine K'.add_mem (K'.add_mem ?_ (hsmul _ hθP _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hpow : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hall : ∀ Q, grad s Q ∈ K' := by
    intro Q
    have hsplit : grad s Q =
        grad s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + grad s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [grad_sub, sub_add_cancel]
    rw [hsplit, grad_pow]
    exact K'.add_mem (hP1 _ (hpow (aeval s Q)) _ (by simp)) (hsmul _ (P.mul_mem_right _ hq) _)
  exact top_le_of_single fun i => grad_X s i ▸ hall (X i)

private lemma top_le_sup
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (hδ0 : δ ≠ 0)
    (hθδ : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ gradients s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ gradients s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ gradients s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact hδ0 (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have hδp : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := hθδ p inferInstance hδp
      exact top_le_sup_mul (top_le_sup_smul s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have hδK : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [eq_sum_single x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl hδK)

private lemma place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma house_le_of_place_le (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma exists_order_one (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ coverRadius F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hspan : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hspan]
  have hne : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hspan (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (hne P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (hne P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := smallRemainder F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P hPm hδP => ?_⟩
  · have hμ : 0 ≤ coverRadius F := by unfold coverRadius; positivity
    have h := house_le_of_place_le ((y - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (place_le_house w _) hμ)
    simpa [house_pow] using h
  · have hPS : P ∈ S := (hmem P).2 ⟨hPm.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hδP⟩
    have h1 : y - x ⟨P, hPS⟩ ∈ P ^ 2 := hy P hPS
    have hd2 : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hδP 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, hPS⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 hd2
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, hPS⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, hPS⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem cyclicDifferential : CyclicDifferential := by
  intro F _ _ δ hδ
  obtain ⟨θ, hθh, hθ⟩ := exists_order_one δ hδ
  refine ⟨θ, hθh, fun r s i₁ v hs hsurj hjet i => ?_⟩
  have hsurj' := aeval_surjective s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ gradients s := by
    intro i
    obtain ⟨P, hP⟩ := hjet i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.coeff_zero
      rw [coeff_zero_taylorAt] at h
      simpa using h
    · ext j
      have h := hP.coeff_single j
      rw [coeff_single_taylorAt] at h
      rw [grad_apply, h, coeff_C_mul, coeff_single_X]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ gradients s :=
    top_le_sup s hsurj' hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := exists_of_mem_gradients s hsurj' hz
  refine ⟨a, P, jetEq_two ?_ fun j => ?_⟩
  · rw [coeff_zero_taylorAt, hP0]
    simp
  · rw [coeff_single_taylorAt, coeff_sub, coeff_C_mul, coeff_single_X, coeff_single_X,
      ← grad_apply]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem cyclicDifferential_holds : CyclicDifferential := cyclicDifferential

end AbcNumberFields.DegreeFree
