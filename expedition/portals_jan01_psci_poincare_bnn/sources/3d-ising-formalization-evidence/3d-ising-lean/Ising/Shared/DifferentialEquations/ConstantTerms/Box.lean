import Ising.Shared.DifferentialEquations.ConstantTerms.Definitions

/-!
# Boxes in `K[v^{±1}]⟦x⟧`: closure properties and the pigeonhole principle

`ctBox d B` is the space of the elements of `E = K[v^{±1}]⟦x⟧` supported on the monomials
`x^s v^m` with `s ≤ d` and `|m| ≤ B` coordinatewise.  This file proves

* monotonicity and the behaviour under products, powers and monomial multiplication;
* `ctBox_exists_relation`: any family of more than `(d + 1)^{|σ|} (2 B + 1)^{|ι|}` elements of
  `ctBox d B` satisfies a non-trivial `K`-linear relation.
-/

noncomputable section

namespace Ising3D

section coeff

variable {K ι σ : Type*} [CommSemiring K]

/-- `ctCoeff` is additive. -/
theorem ctCoeff_add (F G : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (F + G) s m = ctCoeff F s m + ctCoeff G s m := by
  simp [ctCoeff]

/-- `ctCoeff` of the zero series. -/
theorem ctCoeff_zero (s : σ →₀ ℕ) (m : ι → ℤ) : ctCoeff (0 : ctSeries K ι σ) s m = 0 := by
  simp [ctCoeff]

/-- `ctCoeff` commutes with scalar multiplication by `K`. -/
theorem ctCoeff_smul (c : K) (F : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (c • F) s m = c * ctCoeff F s m := by
  change ((c • MvPowerSeries.coeff s F : ctLaurent K ι)).coeff m = _
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, ctCoeff]

/-- `ctCoeff` commutes with finite sums. -/
theorem ctCoeff_sum {α : Type*} (t : Finset α) (F : α → ctSeries K ι σ) (s : σ →₀ ℕ)
    (m : ι → ℤ) : ctCoeff (∑ a ∈ t, F a) s m = ∑ a ∈ t, ctCoeff (F a) s m := by
  simp [ctCoeff, AddMonoidAlgebra.coeff_sum]

/-- A series all of whose coefficients vanish is zero. -/
theorem ctSeries_ext {F G : ctSeries K ι σ} (h : ∀ s m, ctCoeff F s m = ctCoeff G s m) :
    F = G := by
  refine MvPowerSeries.ext fun s ↦ AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  exact h s m

/-- Membership in a box, unfolded. -/
theorem mem_ctBox_iff {d B : ℕ} {H : ctSeries K ι σ} :
    H ∈ ctBox d B ↔ ∀ s m, ctCoeff H s m ≠ 0 → (∀ x, s x ≤ d) ∧ ∀ i, |m i| ≤ (B : ℤ) :=
  Iff.rfl

/-- Boxes are monotone in both sizes. -/
theorem ctBox_mono {d d' B B' : ℕ} (hd : d ≤ d') (hB : B ≤ B') {H : ctSeries K ι σ}
    (hH : H ∈ ctBox d B) : H ∈ ctBox d' B' := by
  intro s m h
  obtain ⟨h1, h2⟩ := hH s m h
  exact ⟨fun x ↦ (h1 x).trans hd, fun i ↦ (h2 i).trans (by exact_mod_cast hB)⟩

/-- The product of two box-supported series is supported in the sum of the boxes. -/
theorem ctBox_mul {d d' B B' : ℕ} {F G : ctSeries K ι σ} (hF : F ∈ ctBox d B)
    (hG : G ∈ ctBox d' B') : F * G ∈ ctBox (d + d') (B + B') := by
  classical
  intro s m h
  rw [ctCoeff, MvPowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    at h
  obtain ⟨⟨p, q⟩, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hm : m ∈ ((MvPowerSeries.coeff p F) * (MvPowerSeries.coeff q G)).coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  obtain ⟨m1, h1, m2, h2, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hm)
  have hs : p + q = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  obtain ⟨hF1, hF2⟩ := hF p m1 (Finsupp.mem_support_iff.mp h1)
  obtain ⟨hG1, hG2⟩ := hG q m2 (Finsupp.mem_support_iff.mp h2)
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · rw [← hs, Finsupp.add_apply]
    exact add_le_add (hF1 x) (hG1 x)
  · calc |(m1 + m2) i| ≤ |m1 i| + |m2 i| := abs_add_le _ _
      _ ≤ (B : ℤ) + (B' : ℤ) := add_le_add (hF2 i) (hG2 i)
      _ = ((B + B' : ℕ) : ℤ) := by push_cast; ring

/-- The unit series lies in the smallest box. -/
theorem ctBox_one : (1 : ctSeries K ι σ) ∈ ctBox 0 0 := by
  classical
  intro s m h
  rw [ctCoeff, MvPowerSeries.coeff_one] at h
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at h
    have hm : m = 0 := by
      by_contra hm
      exact h (by simp [Ne.symm hm])
    subst hs hm
    simp
  · simp [hs] at h

/-- Powers of a box-supported series. -/
theorem ctBox_pow {d B : ℕ} {F : ctSeries K ι σ} (hF : F ∈ ctBox d B) (n : ℕ) :
    F ^ n ∈ ctBox (n * d) (n * B) := by
  induction n with
  | zero => simpa using ctBox_one
  | succ n ih =>
    rw [pow_succ]
    have := ctBox_mul ih hF
    rwa [← Nat.succ_mul, ← Nat.succ_mul] at this

/-- Multiplying by a monomial `x^t` with `t ≤ N` enlarges the box by `N` in the `x`-directions. -/
theorem ctBox_monomial_mul {d B N : ℕ} {F : ctSeries K ι σ} (hF : F ∈ ctBox d B)
    (t : σ →₀ ℕ) (ht : ∀ x, t x ≤ N) :
    MvPowerSeries.monomial t (1 : ctLaurent K ι) * F ∈ ctBox (d + N) B := by
  classical
  intro s m h
  rw [ctCoeff, MvPowerSeries.coeff_monomial_mul] at h
  by_cases hts : t ≤ s
  · simp only [hts, ↓reduceIte, one_mul] at h
    obtain ⟨h1, h2⟩ := hF (s - t) m h
    refine ⟨fun x ↦ ?_, h2⟩
    have := h1 x
    have := ht x
    rw [Finsupp.tsub_apply] at *
    omega
  · simp [hts] at h

end coeff

section pigeonhole

variable {K ι σ : Type*} [Field K] [Fintype ι] [Fintype σ]

/-- The finite set of exponents `(s, m)` of a box, with `s` written as a function. -/
def ctBoxIndex (σ ι : Type*) [Fintype ι] [Fintype σ] (d B : ℕ) :
    Finset ((σ → ℕ) × (ι → ℤ)) := by
  classical
  exact Fintype.piFinset (fun _ : σ ↦ Finset.range (d + 1)) ×ˢ
    Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(B : ℤ)) (B : ℤ))

/-- The number of exponents in a box. -/
theorem card_ctBoxIndex (d B : ℕ) :
    (ctBoxIndex σ ι d B).card = (d + 1) ^ Fintype.card σ * (2 * B + 1) ^ Fintype.card ι := by
  classical
  rw [ctBoxIndex, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Finset.card_range, Int.card_Icc]
  congr 2
  omega

/-- Restriction of the coefficients of a series to the exponents of a box. -/
def ctBoxRestrict (d B : ℕ) : ctSeries K ι σ →ₗ[K] (ctBoxIndex σ ι d B → K) where
  toFun H := fun p ↦ ctCoeff H (Finsupp.equivFunOnFinite.symm p.1.1) p.1.2
  map_add' F G := by
    funext p
    simp [ctCoeff_add]
  map_smul' c F := by
    funext p
    simp [ctCoeff_smul]

/-- A box-supported series whose coefficients in the box vanish is zero. -/
theorem ctBoxRestrict_injOn {d B : ℕ} {H : ctSeries K ι σ} (hH : H ∈ ctBox d B)
    (h0 : ctBoxRestrict d B H = 0) : H = 0 := by
  classical
  refine ctSeries_ext fun s m ↦ ?_
  rw [ctCoeff_zero]
  by_contra hne
  obtain ⟨h1, h2⟩ := hH s m hne
  have hmem : ((⇑s : σ → ℕ), m) ∈ ctBoxIndex σ ι d B := by
    simp only [ctBoxIndex, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_Icc]
    exact ⟨fun x ↦ Nat.lt_succ_of_le (h1 x), fun i ↦ abs_le.mp (h2 i)⟩
  have := congrFun h0 ⟨_, hmem⟩
  simp only [ctBoxRestrict, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.equivFunOnFinite_symm_coe,
    Pi.zero_apply] at this
  exact hne this

/-- **Pigeonhole.** More than `(d + 1)^{|σ|} (2 B + 1)^{|ι|}` elements of the box `ctBox d B`
satisfy a non-trivial `K`-linear relation. -/
theorem ctBox_exists_relation {I : Type*} [Fintype I] (d B : ℕ) (w : I → ctSeries K ι σ)
    (hw : ∀ i, w i ∈ ctBox d B)
    (hcard : (d + 1) ^ Fintype.card σ * (2 * B + 1) ^ Fintype.card ι < Fintype.card I) :
    ∃ g : I → K, (∃ i, g i ≠ 0) ∧ ∑ i, g i • w i = 0 := by
  classical
  have hdep : ¬ LinearIndependent K fun i ↦ ctBoxRestrict d B (w i) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_ctBoxIndex] at h1
    omega
  obtain ⟨g, hg, hne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨g, hne, ctBoxRestrict_injOn (d := d) (B := B)
    (Submodule.sum_mem _ fun i _ ↦ ?_) ?_⟩
  · exact Submodule.smul_mem _ _ (hw i)
  · rw [map_sum]
    simpa only [map_smul] using hg

end pigeonhole

end Ising3D
