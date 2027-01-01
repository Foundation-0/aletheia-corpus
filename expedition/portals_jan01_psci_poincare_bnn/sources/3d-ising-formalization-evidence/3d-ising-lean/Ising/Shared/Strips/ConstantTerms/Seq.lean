import Ising.Shared.Strips.ConstantTerms.Ind

/-!
# Sequences that are row sums of constant terms of rational elements

`hopCT_seq f` says that `f : ℕ → K` is the sequence of the row sums at `u = 1` of the constant
term of a rational `G ∈ K[w^{±1}]⟦y, u⟧` with finite rows — exactly the input of the
constant-term theorem `ctRational_isPRecursive`. Unlike P-recursiveness itself, this property is
visibly closed under finite sums (`hopCT_seq_add`, `hopCT_seq_sum`: disjoint families of
Laurent variables), scalar multiples, shifts of the index (`hopCT_seq_shift`: multiplication
by `y^c`) and the projection to the even indices (`hopCT_seq_even`: `(G(y) + G(-y)) / 2`).

* `hopCT_seq_isPRecursive`: such a sequence is P-recursive.
* `hopCT_seq_line`: for a represented state `Φ` of `n ≥ 1` labels and a position vector `b`,
  the sum of the specialised state over the line `b + t (1, …, 1)`, `t ∈ ℤ`, is such a
  sequence (the monomial substitution that kills the direction `(1, …, 1)`).
-/

noncomputable section

open Finset

namespace Ising3D

section hom

variable {ι₁ ι₂ : Type*}

/-- Extension by zero of an exponent vector to a disjoint union, left summand. -/
def hopCT_inlHom (ι₁ ι₂ : Type*) : (ι₁ → ℤ) →+ (ι₁ ⊕ ι₂ → ℤ) :=
  AddMonoidHom.mk' (fun m ↦ Sum.elim m 0) (by
    intro a b
    funext z
    rcases z with i | i <;> simp)

/-- Extension by zero of an exponent vector to a disjoint union, right summand. -/
def hopCT_inrHom (ι₁ ι₂ : Type*) : (ι₂ → ℤ) →+ (ι₁ ⊕ ι₂ → ℤ) :=
  AddMonoidHom.mk' (fun m ↦ Sum.elim 0 m) (by
    intro a b
    funext z
    rcases z with i | i <;> simp)

/-- The left extension by zero is injective. -/
theorem hopCT_inlHom_injective : Function.Injective (hopCT_inlHom ι₁ ι₂) :=
  fun _ _ h ↦ funext fun i ↦ congrFun h (Sum.inl i)

/-- The right extension by zero is injective. -/
theorem hopCT_inrHom_injective : Function.Injective (hopCT_inrHom ι₁ ι₂) :=
  fun _ _ h ↦ funext fun i ↦ congrFun h (Sum.inr i)

end hom

section negY

variable {K ι : Type*} [CommRing K]

/-- The substitution `y ↦ -y` on `K[w^{±1}]⟦y, u⟧`. -/
def hopCT_negY : ctSeries K ι (Fin 2) →+* ctSeries K ι (Fin 2) :=
  MvPowerSeries.rescale ![-1, 1]

/-- The coefficients of `G(-y, u)`. -/
theorem hopCT_coeff_negY (G : ctSeries K ι (Fin 2)) (s : Fin 2 →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (hopCT_negY G) s m = (-1) ^ s 0 * ctCoeff G s m := by
  have h1 : MvPowerSeries.coeff s (hopCT_negY G) =
      (-1 : ctLaurent K ι) ^ s 0 * MvPowerSeries.coeff s G := by
    rw [hopCT_negY, MvPowerSeries.coeff_rescale,
      Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [ctCoeff, h1]
  rcases Nat.even_or_odd (s 0) with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_mul, ctCoeff]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_mul, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, ctCoeff]

/-- The substitution `y ↦ -y` preserves rationality. -/
theorem hopCT_negY_rational {G : ctSeries K ι (Fin 2)} (hG : ctRational G) :
    ctRational (hopCT_negY G) := by
  obtain ⟨d, B, A, Q, hA, hQ, hu, he⟩ := hG
  have hbox : ∀ F : ctSeries K ι (Fin 2), F ∈ ctBox d B → hopCT_negY F ∈ ctBox d B := by
    intro F hF s m h
    refine hF s m fun h0 ↦ h ?_
    rw [hopCT_coeff_negY, h0, mul_zero]
  refine ⟨d, B, hopCT_negY A, hopCT_negY Q, hbox A hA, hbox Q hQ, hu.map _, ?_⟩
  rw [← map_mul, he]

end negY

section seq

variable {K : Type*} [CommRing K]

/-- `f` is the sequence of the row sums (`u = 1`) of the constant term of a rational element of
`K[w^{±1}]⟦y, u⟧` with finite rows, for some finite family of Laurent variables `w`. -/
def hopCT_seq (f : ℕ → K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ctSeries K ι (Fin 2)), ctRational G ∧
    ∀ h, ∃ B, (∀ k, B ≤ k → ctCoeff G (ctPair h k) 0 = 0) ∧
      f h = ∑ k ∈ Finset.range B, ctCoeff G (ctPair h k) 0

/-- A finite sum of a sequence that vanishes from `B` on does not depend on the bound. -/
theorem hopCT_sum_range_of_le {a : ℕ → K} {B B' : ℕ} (hB : ∀ k, B ≤ k → a k = 0)
    (hBB' : B ≤ B') : ∑ k ∈ Finset.range B', a k = ∑ k ∈ Finset.range B, a k :=
  (Finset.sum_subset (Finset.range_subset_range.mpr hBB') fun k _ hk ↦
    hB k (not_lt.mp fun h ↦ hk (Finset.mem_range.mpr h))).symm

/-- The property only depends on the values of the sequence. -/
theorem hopCT_seq_congr {f g : ℕ → K} (h : ∀ m, f m = g m) (hf : hopCT_seq f) :
    hopCT_seq g := by
  have e : f = g := funext h
  rwa [← e]

/-- The zero sequence. -/
theorem hopCT_seq_zero : hopCT_seq (fun _ ↦ 0 : ℕ → K) :=
  ⟨PEmpty, inferInstance, 0, ctRational_zero, fun _ ↦ ⟨0, fun k _ ↦ ctCoeff_zero _ _, by simp⟩⟩

/-- Sums. -/
theorem hopCT_seq_add {f g : ℕ → K} (hf : hopCT_seq f) (hg : hopCT_seq g) :
    hopCT_seq fun m ↦ f m + g m := by
  obtain ⟨ι₁, _, G₁, hG₁, h₁⟩ := hf
  obtain ⟨ι₂, _, G₂, hG₂, h₂⟩ := hg
  have e₁ : ∀ p, ctCoeff (hopCT_map (hopCT_inlHom ι₁ ι₂) G₁) p 0 = ctCoeff G₁ p 0 := by
    intro p
    have e := hopCT_coeff_map_of_injective (hopCT_inlHom_injective (ι₂ := ι₂)) G₁ p 0
    rwa [map_zero] at e
  have e₂ : ∀ p, ctCoeff (hopCT_map (hopCT_inrHom ι₁ ι₂) G₂) p 0 = ctCoeff G₂ p 0 := by
    intro p
    have e := hopCT_coeff_map_of_injective (hopCT_inrHom_injective (ι₁ := ι₁)) G₂ p 0
    rwa [map_zero] at e
  refine ⟨ι₁ ⊕ ι₂, inferInstance,
    hopCT_map (hopCT_inlHom ι₁ ι₂) G₁ + hopCT_map (hopCT_inrHom ι₁ ι₂) G₂,
    ctRational_add (hopCT_map_rational _ hG₁) (hopCT_map_rational _ hG₂), fun h ↦ ?_⟩
  obtain ⟨B₁, hz₁, hs₁⟩ := h₁ h
  obtain ⟨B₂, hz₂, hs₂⟩ := h₂ h
  refine ⟨max B₁ B₂, fun k hk ↦ ?_, ?_⟩
  · rw [ctCoeff_add, e₁, e₂, hz₁ k ((le_max_left _ _).trans hk),
      hz₂ k ((le_max_right _ _).trans hk), add_zero]
  · simp only [ctCoeff_add, e₁, e₂, Finset.sum_add_distrib]
    rw [hs₁, hs₂, hopCT_sum_range_of_le hz₁ (le_max_left B₁ B₂),
      hopCT_sum_range_of_le hz₂ (le_max_right B₁ B₂)]

/-- Scalar multiples. -/
theorem hopCT_seq_smul (c : K) {f : ℕ → K} (hf : hopCT_seq f) : hopCT_seq fun m ↦ c * f m := by
  obtain ⟨ι, _, G, hG, h⟩ := hf
  refine ⟨ι, inferInstance, c • G, ctRational_smul c hG, fun m ↦ ?_⟩
  obtain ⟨B, hz, hs⟩ := h m
  refine ⟨B, fun k hk ↦ by rw [ctCoeff_smul, hz k hk, mul_zero], ?_⟩
  simp only [ctCoeff_smul]
  rw [hs, Finset.mul_sum]

/-- Finite sums. -/
theorem hopCT_seq_sum {α : Type*} (t : Finset α) (f : α → ℕ → K)
    (h : ∀ a ∈ t, hopCT_seq (f a)) : hopCT_seq fun m ↦ ∑ a ∈ t, f a m := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hopCT_seq_zero (K := K)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact hopCT_seq_add (h a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Shifts of the index: multiplication by `y^c`. -/
theorem hopCT_seq_shift (c : ℕ) {f : ℕ → K} (hf : hopCT_seq f) :
    hopCT_seq fun m ↦ if c ≤ m then f (m - c) else 0 := by
  obtain ⟨ι, _, G, hG, h⟩ := hf
  have hX : ctRational (MvPowerSeries.X (0 : Fin 2) ^ c : ctSeries K ι (Fin 2)) := by
    have h := ctRational_of_mvPolynomial (MvPolynomial.X (0 : Fin 2) ^ c :
      MvPolynomial (Fin 2) (ctLaurent K ι))
    rwa [MvPolynomial.coe_pow, MvPolynomial.coe_X] at h
  refine ⟨ι, inferInstance, MvPowerSeries.X 0 ^ c * G, ctRational_mul hX hG, fun m ↦ ?_⟩
  by_cases hc : c ≤ m
  · obtain ⟨B, hz, hs⟩ := h (m - c)
    refine ⟨B, fun k hk ↦ ?_, ?_⟩
    · rw [hopCT_coeff_X_zero_pow_mul]
      simp only [hc, ↓reduceIte]
      exact hz k hk
    · simp only [hopCT_coeff_X_zero_pow_mul, hc, ↓reduceIte]
      exact hs
  · refine ⟨0, fun k _ ↦ ?_, ?_⟩
    · rw [hopCT_coeff_X_zero_pow_mul]
      simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, Finset.range_zero, Finset.sum_empty]

end seq

section field

variable {K : Type*} [Field K] [CharZero K]

/-- The projection to the even indices: `(G(y) + G(-y)) / 2`. -/
theorem hopCT_seq_even {f : ℕ → K} (hf : hopCT_seq f) :
    hopCT_seq fun m ↦ if Even m then f m else 0 := by
  obtain ⟨ι, _, G, hG, h⟩ := hf
  refine ⟨ι, inferInstance, (2⁻¹ : K) • (G + hopCT_negY G),
    ctRational_smul _ (ctRational_add hG (hopCT_negY_rational hG)), fun m ↦ ?_⟩
  obtain ⟨B, hz, hs⟩ := h m
  have hc : ∀ k, ctCoeff ((2⁻¹ : K) • (G + hopCT_negY G)) (ctPair m k) 0 =
      if Even m then ctCoeff G (ctPair m k) 0 else 0 := by
    intro k
    rw [ctCoeff_smul, ctCoeff_add, hopCT_coeff_negY, hopCT_ctPair_zero]
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte, hm.neg_one_pow, one_mul]
      field_simp
      ring
    · simp only [hm, ↓reduceIte, (Nat.not_even_iff_odd.mp hm).neg_one_pow]
      ring
  refine ⟨B, fun k hk ↦ ?_, ?_⟩
  · rw [hc, hz k hk]
    simp
  · simp only [hc]
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte]
      exact hs
    · simp only [hm, ↓reduceIte, Finset.sum_const_zero]

/-- **Row sums of constant terms of rational elements are P-recursive.** -/
theorem hopCT_seq_isPRecursive {f : ℕ → K} (hf : hopCT_seq f) : IsPRecursive f := by
  obtain ⟨ι, _, G, hG, h⟩ := hf
  exact ctRational_isPRecursive hG f h

end field

section line

variable {K : Type*} [CommRing K] {n : ℕ}

/-- **Line extraction.** For a represented state `Φ` of `n ≥ 1` labels and a position vector
`b`, the sums of the specialised levels over the line `{b + t (1, …, 1) : t ∈ ℤ}` form a
sequence of row sums of a constant term of a rational element. -/
theorem hopCT_seq_line (hn : 0 < n) {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)} (hΦ : hopCT_repr Φ)
    (b : Fin n → ℤ) :
    hopCT_seq fun h ↦ ∑ᶠ t : ℤ, hopCT_spec (Φ h) fun i ↦ b i + t := by
  classical
  obtain ⟨ι, _, G, hG, hΦ⟩ := hΦ
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ = ⟨0, hn⟩ := ⟨_, rfl⟩
  -- move the line through the origin
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : ctSeries K (Fin n ⊕ ι) (Fin 2), G₁ =
      MvPowerSeries.C (AddMonoidAlgebra.single (-(Sum.elim b 0)) 1) * G := ⟨_, rfl⟩
  have hG₁r : ctRational G₁ := by
    have h := ctRational_of_mvPolynomial (σ := Fin 2)
      (MvPolynomial.C (AddMonoidAlgebra.single (-(Sum.elim b 0) : Fin n ⊕ ι → ℤ) (1 : K)))
    rw [MvPolynomial.coe_C] at h
    exact hG₁ ▸ ctRational_mul h hG
  have hG₁c : ∀ p m, ctCoeff G₁ p m = ctCoeff G p (Sum.elim b 0 + m) := by
    intro p m
    rw [hG₁, ctCoeff_C_single_mul, neg_neg]
  -- kill the direction `(1, …, 1)`
  obtain ⟨π, hπ⟩ : ∃ π : (Fin n ⊕ ι → ℤ) →+ (Fin n ⊕ ι → ℤ), ∀ m,
      π m = Sum.elim (fun a ↦ m (Sum.inl a) - m (Sum.inl i₀)) fun j ↦ m (Sum.inr j) :=
    ⟨AddMonoidHom.mk' (fun m ↦ Sum.elim (fun a ↦ m (Sum.inl a) - m (Sum.inl i₀))
      fun j ↦ m (Sum.inr j)) (by
        intro m₁ m₂
        funext z
        rcases z with a | j
        · simp only [Sum.elim_inl, Pi.add_apply]
          ring
        · rfl), fun _ ↦ rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ → (Fin n ⊕ ι → ℤ),
      φ = fun t ↦ Sum.elim (fun _ : Fin n ↦ t) fun _ : ι ↦ (0 : ℤ) := ⟨_, rfl⟩
  have hφinj : Function.Injective φ := by
    intro t t' h
    have := congrFun h (Sum.inl i₀)
    rwa [hφ] at this
  have hfib : ∀ m, π m = 0 ↔ m ∈ Set.range φ := by
    intro m
    rw [hπ]
    constructor
    · intro h
      refine ⟨m (Sum.inl i₀), ?_⟩
      rw [hφ]
      funext z
      rcases z with a | j
      · have := congrFun h (Sum.inl a)
        simp only [Sum.elim_inl, Pi.zero_apply] at this
        simp only [Sum.elim_inl]
        omega
      · have := congrFun h (Sum.inr j)
        simp only [Sum.elim_inr, Pi.zero_apply] at this
        simp only [Sum.elim_inr]
        exact this.symm
    · rintro ⟨t, rfl⟩
      rw [hφ]
      funext z
      rcases z with a | j <;> simp
  have hadd : ∀ t : ℤ, (Sum.elim b 0 + φ t : Fin n ⊕ ι → ℤ) = Sum.elim (fun i ↦ b i + t) 0 := by
    intro t
    rw [hφ]
    funext z
    rcases z with a | j <;> simp
  have hcoef : ∀ h k, ctCoeff (hopCT_map π G₁) (ctPair h k) 0 =
      ∑ᶠ t : ℤ, Φ h (fun i ↦ b i + t, k) := by
    intro h k
    rw [hopCT_coeff_map, hopCT_mapDomain_fiber _ _ 0 φ hφinj hfib]
    refine finsum_congr fun t ↦ ?_
    rw [hΦ, ← hadd, ← hG₁c]
    rfl
  refine ⟨Fin n ⊕ ι, inferInstance, hopCT_map π G₁, hopCT_map_rational π hG₁r, fun h ↦ ?_⟩
  obtain ⟨B, hB⟩ := hopCT_exists_bound (Φ h)
  refine ⟨B, fun k hk ↦ ?_, ?_⟩
  · rw [hcoef]
    exact finsum_eq_zero_of_forall_eq_zero fun t ↦ hB _ k hk
  · simp only [hcoef]
    rw [← finsum_sum_comm]
    · exact finsum_congr fun t ↦ hopCT_spec_apply_sum (Φ h) hB _
    · intro k _
      refine hopCT_finite_support_comp (Φ h) (φ := fun t : ℤ ↦ ((fun i ↦ b i + t), k)) ?_
      intro t t' h
      have := congrFun (Prod.mk.inj h).1 i₀
      simpa using this

end line

end Ising3D
