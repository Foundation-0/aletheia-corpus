import Ising.Shared.Criticality.BoundaryConditions.Definitions

/-!
# FV-ADCS, current layer: the single-bond flip

Notes L2a / N4, ADCS (3.7)–(3.8), referee repair R4 (proved here). Changing the parity of the
second current at one bond `e = s(a, b)` moves its sources from `A` to `A Δ {a, b}`; for an
**increasing** event the weight decreases at most by the factor `tanh (J_e / 2)`.

Monotonicity of the event is essential (negative control of the referee: the lemma fails for
the decreasing event "`e` is closed").

* Real analysis: the even and odd parts of the exponential series (`adcsFlip_hasSum_even`,
  `adcsFlip_hasSum_odd`, `adcsFlip_hasSum_even_pos`) and the half-angle facts
  `tanh (j/2) cosh j ≤ sinh j`, `tanh (j/2) sinh j = cosh j - 1`.
* Current algebra: `r + k • adcsUnit E a b` (the value at the bond `s(a, b)` raised by `k`):
  its sources, support and weight.
* `adcsFlipEquiv`: the second current is split into its value `k` at `s(a, b)` and the rest.
* `adcsMixedWeight_flip_le` (**L2a**): slice by slice, comparison of the two `k`-series.
-/

open Finset

namespace Ising3D

/-! ### Real analysis -/

/-- `tanh` is nonnegative on the nonnegative reals. -/
theorem adcsFlip_tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by positivity)

/-- The even part of the exponential series is `cosh`. -/
theorem adcsFlip_hasSum_even (j : ℝ) :
    HasSum (fun k : ℕ ↦ if Even k then j ^ k / (k.factorial : ℝ) else 0) (Real.cosh j) := by
  have he : HasSum (fun k : ℕ ↦ if Even (2 * k) then
      j ^ (2 * k) / ((2 * k).factorial : ℝ) else 0) (Real.cosh j) := by
    simpa only [even_two_mul, ↓reduceIte] using Real.hasSum_cosh j
  have ho : HasSum (fun k : ℕ ↦ if Even (2 * k + 1) then
      j ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) else 0) 0 := by
    have h : ∀ k : ℕ, ¬ Even (2 * k + 1) :=
      fun k ↦ Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
    simp only [h, ↓reduceIte]
    exact hasSum_zero
  have h := HasSum.even_add_odd
    (f := fun k : ℕ ↦ if Even k then j ^ k / (k.factorial : ℝ) else 0) he ho
  rwa [add_zero] at h

/-- The odd part of the exponential series is `sinh`. -/
theorem adcsFlip_hasSum_odd (j : ℝ) :
    HasSum (fun k : ℕ ↦ if Odd k then j ^ k / (k.factorial : ℝ) else 0) (Real.sinh j) := by
  have he : HasSum (fun k : ℕ ↦ if Odd (2 * k) then
      j ^ (2 * k) / ((2 * k).factorial : ℝ) else 0) 0 := by
    have h : ∀ k : ℕ, ¬ Odd (2 * k) := fun k ↦ Nat.not_odd_iff_even.2 (even_two_mul k)
    simp only [h, ↓reduceIte]
    exact hasSum_zero
  have ho : HasSum (fun k : ℕ ↦ if Odd (2 * k + 1) then
      j ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) else 0) (Real.sinh j) := by
    simpa only [odd_two_mul_add_one, ↓reduceIte] using Real.hasSum_sinh j
  have h := HasSum.even_add_odd
    (f := fun k : ℕ ↦ if Odd k then j ^ k / (k.factorial : ℝ) else 0) he ho
  rwa [zero_add] at h

/-- The even part of the exponential series without its first term is `cosh - 1`. -/
theorem adcsFlip_hasSum_even_pos (j : ℝ) :
    HasSum (fun k : ℕ ↦ if Even k ∧ k ≠ 0 then j ^ k / (k.factorial : ℝ) else 0)
      (Real.cosh j - 1) := by
  have he : HasSum (fun k : ℕ ↦ if Even (2 * k) ∧ 2 * k ≠ 0 then
      j ^ (2 * k) / ((2 * k).factorial : ℝ) else 0) (Real.cosh j - 1) := by
    have h := (Real.hasSum_cosh j).update 0 0
    have hval : (0 : ℝ) - j ^ (2 * 0) / ((2 * 0).factorial : ℝ) + Real.cosh j =
        Real.cosh j - 1 := by
      simp
      ring
    rw [hval] at h
    refine h.congr_fun fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk2 : 2 * k ≠ 0 := by omega
      simp [Function.update_of_ne hk, hk2]
  have ho : HasSum (fun k : ℕ ↦ if Even (2 * k + 1) ∧ 2 * k + 1 ≠ 0 then
      j ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) else 0) 0 := by
    have h : ∀ k : ℕ, ¬ (Even (2 * k + 1) ∧ 2 * k + 1 ≠ 0) :=
      fun k hk ↦ Nat.not_even_iff_odd.2 (odd_two_mul_add_one k) hk.1
    simp only [h, ↓reduceIte]
    exact hasSum_zero
  have h := HasSum.even_add_odd
    (f := fun k : ℕ ↦ if Even k ∧ k ≠ 0 then j ^ k / (k.factorial : ℝ) else 0) he ho
  rwa [add_zero] at h

/-- Half-angle identity: `tanh (j/2) · sinh j = cosh j - 1`. -/
theorem adcsFlip_tanh_mul_sinh (j : ℝ) :
    Real.tanh (j / 2) * Real.sinh j = Real.cosh j - 1 := by
  have h2 : 2 * (j / 2) = j := by ring
  have hs := Real.sinh_two_mul (j / 2)
  have hc := Real.cosh_two_mul (j / 2)
  rw [h2] at hs hc
  have hcsq := Real.cosh_sq (j / 2)
  have hpos := Real.cosh_pos (j / 2)
  rw [Real.tanh_eq_sinh_div_cosh, hs, hc, div_mul_eq_mul_div, div_eq_iff hpos.ne', hcsq]
  ring

/-- Half-angle inequality: `tanh (j/2) · cosh j ≤ sinh j` for `j ≥ 0`. -/
theorem adcsFlip_tanh_mul_cosh_le {j : ℝ} (hj : 0 ≤ j) :
    Real.tanh (j / 2) * Real.cosh j ≤ Real.sinh j := by
  have h2 : 2 * (j / 2) = j := by ring
  have hs := Real.sinh_two_mul (j / 2)
  have hc := Real.cosh_two_mul (j / 2)
  rw [h2] at hs hc
  have hcsq := Real.cosh_sq (j / 2)
  have hpos := Real.cosh_pos (j / 2)
  have hsn : 0 ≤ Real.sinh (j / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  rw [Real.tanh_eq_sinh_div_cosh, hs, hc, div_mul_eq_mul_div, div_le_iff₀ hpos, hcsq]
  have hcc : Real.cosh (j / 2) * Real.cosh (j / 2) = Real.sinh (j / 2) ^ 2 + 1 := by
    rw [← hcsq]
    ring
  have h3 : 2 * Real.sinh (j / 2) * Real.cosh (j / 2) * Real.cosh (j / 2) =
      2 * Real.sinh (j / 2) * (Real.sinh (j / 2) ^ 2 + 1) := by
    rw [mul_assoc, hcc]
  rw [h3]
  nlinarith

variable {V : Type*} [DecidableEq V]

/-! ### Raising a current at one bond -/

/-- The unit current at the bond `s(a, b)`. -/
def adcsUnit (E : Finset (Sym2 V)) (a b : V) : E → ℕ :=
  fun e ↦ if s(a, b) = (e : Sym2 V) then 1 else 0

/-- The unit current at `s(a, b)` vanishes at the other bonds. -/
theorem adcsUnit_of_ne (E : Finset (Sym2 V)) {a b : V} {e : E} (h : s(a, b) ≠ (e : Sym2 V)) :
    adcsUnit E a b e = 0 := by
  simp only [adcsUnit, h, ↓reduceIte]

/-- The unit current at `s(a, b)` is `1` at this bond. -/
theorem adcsUnit_self (E : Finset (Sym2 V)) {a b : V} (he : s(a, b) ∈ E) :
    adcsUnit E a b ⟨s(a, b), he⟩ = 1 := by
  simp only [adcsUnit, ↓reduceIte]

/-- Raising a current by `k` at the bond `s(a, b)` moves its sources by `{a, b}` when `k` is
odd. -/
theorem adcs_currentSources_add_nsmul (E : Finset (Sym2 V)) {a b : V} (he : s(a, b) ∈ E)
    (r : E → ℕ) (k : ℕ) :
    currentSources E (r + k • adcsUnit E a b) =
      if Odd k then symmDiff (currentSources E r) {a, b} else currentSources E r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsingle : currentSources E (adcsUnit E a b) = {a, b} := currentSources_single E he
    rw [succ_nsmul, ← add_assoc, currentSources_add, ih, hsingle]
    by_cases hk : Odd k
    · have hk1 : ¬ Odd (k + 1) := fun h ↦ (Nat.odd_add_one.1 h) hk
      simp only [hk, hk1, ↓reduceIte]
      rw [symmDiff_symmDiff_cancel_right]
    · have hk1 : Odd (k + 1) := Nat.odd_add_one.2 hk
      simp only [hk, hk1, ↓reduceIte]

/-- Raising a current by `k ≥ 1` at the bond `s(a, b)` opens this bond. -/
theorem adcsSupp_add_nsmul (E : Finset (Sym2 V)) {a b : V} (he : s(a, b) ∈ E) (r : E → ℕ)
    (k : ℕ) :
    adcsSupp E (r + k • adcsUnit E a b) =
      if k = 0 then adcsSupp E r else insert s(a, b) (adcsSupp E r) := by
  split_ifs with hk
  · subst hk
    simp
  · ext e
    rw [Finset.mem_insert, adcsSupp_mem_iff, adcsSupp_mem_iff]
    constructor
    · rintro ⟨h, hpos⟩
      by_cases hab : s(a, b) = e
      · exact Or.inl hab.symm
      · refine Or.inr ⟨h, ?_⟩
        have h0 : adcsUnit E a b ⟨e, h⟩ = 0 := adcsUnit_of_ne E hab
        simpa [h0] using hpos
    · rintro (rfl | ⟨h, hpos⟩)
      · refine ⟨he, ?_⟩
        have h1 : adcsUnit E a b ⟨s(a, b), he⟩ = 1 := adcsUnit_self E he
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
        omega
      · exact ⟨h, Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)⟩

/-- Raising a current that vanishes at `s(a, b)` by `k` at this bond multiplies its weight by
`J^k / k!`. -/
theorem adcs_currentWeight_add_nsmul (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {a b : V}
    (he : s(a, b) ∈ E) (r : E → ℕ) (hr : r ⟨s(a, b), he⟩ = 0) (k : ℕ) :
    currentWeight E J (r + k • adcsUnit E a b) =
      currentWeight E J r * (J s(a, b) ^ k / (k.factorial : ℝ)) := by
  unfold currentWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s(a, b), he⟩ : E)),
    ← Finset.mul_prod_erase Finset.univ (fun e : E ↦ J e ^ r e / ((r e).factorial : ℝ))
      (Finset.mem_univ (⟨s(a, b), he⟩ : E))]
  have h1 : ∀ e ∈ Finset.univ.erase (⟨s(a, b), he⟩ : E),
      J e ^ (r + k • adcsUnit E a b) e / (((r + k • adcsUnit E a b) e).factorial : ℝ) =
        J e ^ r e / ((r e).factorial : ℝ) := by
    intro e hne
    have hne' : s(a, b) ≠ (e : Sym2 V) :=
      fun h ↦ (Finset.ne_of_mem_erase hne) (Subtype.ext h.symm)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_of_ne E hne', mul_zero,
      add_zero]
  rw [Finset.prod_congr rfl h1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_self E he, hr, mul_one, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  ring

/-- **Splitting the value at one bond off.** A pair (current on `E_H`, current on `E_G`) is
the same as a pair whose second current vanishes at `s(a, b)`, together with the value `k` of
the second current at `s(a, b)`. -/
def adcsFlipEquiv (EH EG : Finset (Sym2 V)) {a b : V} (he : s(a, b) ∈ EG) :
    ((EH → ℕ) × {r : EG → ℕ // r ⟨s(a, b), he⟩ = 0}) × ℕ ≃ (EH → ℕ) × (EG → ℕ) where
  toFun x := (x.1.1, x.1.2.1 + x.2 • adcsUnit EG a b)
  invFun p := ((p.1, ⟨p.2 - p.2 ⟨s(a, b), he⟩ • adcsUnit EG a b, by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_self EG he, mul_one,
      tsub_self]⟩), p.2 ⟨s(a, b), he⟩)
  left_inv := by
    rintro ⟨⟨n, r, hr⟩, k⟩
    have hk : (r + k • adcsUnit EG a b) ⟨s(a, b), he⟩ = k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_self EG he, hr, mul_one,
        zero_add]
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) hk
    change r + k • adcsUnit EG a b -
      (r + k • adcsUnit EG a b) ⟨s(a, b), he⟩ • adcsUnit EG a b = r
    rw [hk, add_tsub_cancel_right]
  right_inv := by
    rintro ⟨n₁, n₂⟩
    have hle : n₂ ⟨s(a, b), he⟩ • adcsUnit EG a b ≤ n₂ := by
      intro e
      by_cases hab : s(a, b) = (e : Sym2 V)
      · have hee : e = ⟨s(a, b), he⟩ := Subtype.ext hab.symm
        subst hee
        simp only [Pi.smul_apply, smul_eq_mul, adcsUnit_self EG he, mul_one, le_refl]
      · simp only [Pi.smul_apply, smul_eq_mul, adcsUnit_of_ne EG hab, mul_zero, zero_le]
    exact Prod.ext rfl (tsub_add_cancel_of_le hle)

/-- **Single-bond flip** (L2a). For a bond `s(a, b) ∈ E_G`, arbitrary source sets `A₁` (of the
current on `E_H`) and `A` (of the current on `E_G`), and an event `Q` of the trace that is
increasing in the set of open bonds,
`tanh (J_{ab} / 2) · W^{A₁, A}[Q] ≤ W^{A₁, A Δ {a,b}}[Q]`.

Proof (referee §2, L2a): fix `n₁` and the values `r` of `n₂` off `e = s(a, b)`
(`adcsFlipEquiv`), and let `k = n₂ e`. Let `ω₁` be the trace with `e` open. The constraint
`∂n₂ = A` fixes the parity `p` of `k`, and `∂n₂ = A Δ {a, b}` fixes the parity `1 - p`. By
monotonicity the left slice is at most `(Σ_{k ≡ p} J^k / k!) · 1[Q ω₁]`, and the right slice is
at least `(Σ_{k ≡ 1-p, k ≥ 1} J^k / k!) · 1[Q ω₁]`. For `p = 0` the ratio is
`sinh J / cosh J ≥ tanh (J/2)`; for `p = 1` it is `(cosh J - 1) / sinh J = tanh (J/2)`. -/
theorem adcsMixedWeight_flip_le (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) {a b : V} (he : s(a, b) ∈ EG)
    (A₁ A : Set V) (Q : Finset (Sym2 V) → Prop) (hQ : ∀ ξ ξ', ξ ⊆ ξ' → Q ξ → Q ξ') :
    Real.tanh (J s(a, b) / 2) * adcsMixedWeight EH EG J A₁ A Q ≤
      adcsMixedWeight EH EG J A₁ (symmDiff A {a, b}) Q := by
  classical
  have hj0 : 0 ≤ J s(a, b) := hJ _ he
  have ht0 : 0 ≤ Real.tanh (J s(a, b) / 2) := adcsFlip_tanh_nonneg (by positivity)
  have hXne : ({a, b} : Set V) ≠ ⊥ := by
    rw [Set.bot_eq_empty]
    exact (Set.insert_nonempty a {b}).ne_empty
  -- the terms of the mixed weight with sources `(A₁, C)`
  set F : Set V → (EH → ℕ) × (EG → ℕ) → ℝ := fun C ↦ Set.indicator
    {p : (EH → ℕ) × (EG → ℕ) | currentSources EH p.1 = A₁ ∧ currentSources EG p.2 = C ∧
      Q (adcsTrace EH EG p)}
    (fun p ↦ currentWeight EH J p.1 * currentWeight EG J p.2) with hF
  have hFsum : ∀ C, Summable (F C) := fun C ↦ adcs_summable_mixed EH EG J hHG hJ _
  have hFε : ∀ C, Summable (F C ∘ adcsFlipEquiv EH EG he) :=
    fun C ↦ (adcsFlipEquiv EH EG he).summable_iff.2 (hFsum C)
  have hWsum : ∀ C, adcsMixedWeight EH EG J A₁ C Q =
      ∑' y, ∑' k : ℕ, F C (adcsFlipEquiv EH EG he (y, k)) := by
    intro C
    have hprod := (hFε C).tsum_prod
    simp only [Function.comp_apply] at hprod
    rw [← hprod, (adcsFlipEquiv EH EG he).tsum_eq (F C)]
    rfl
  -- one slice
  have hslice : ∀ y, Real.tanh (J s(a, b) / 2) * ∑' k : ℕ, F A (adcsFlipEquiv EH EG he (y, k)) ≤
      ∑' k : ℕ, F (symmDiff A {a, b}) (adcsFlipEquiv EH EG he (y, k)) := by
    rintro ⟨n, r, hr⟩
    set W₀ : ℝ := currentWeight EH J n * currentWeight EG J r with hW₀
    have hW₀0 : 0 ≤ W₀ := adcs_mixed_term_nonneg EH EG J hHG hJ (n, r)
    set c : ℕ → ℝ := fun k ↦ J s(a, b) ^ k / (k.factorial : ℝ) with hc
    have hc0 : ∀ k, 0 ≤ c k := fun k ↦ div_nonneg (pow_nonneg hj0 k) (Nat.cast_nonneg _)
    set T₀ := adcsTrace EH EG (n, r) with hT₀
    set T₁ := insert s(a, b) T₀ with hT₁
    -- the terms of a slice
    have hterm : ∀ (C : Set V) (k : ℕ), F C (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) =
        if currentSources EH n = A₁ ∧
          (if Odd k then symmDiff (currentSources EG r) {a, b} else currentSources EG r) = C ∧
          Q (if k = 0 then T₀ else T₁) then W₀ * c k else 0 := by
      intro C k
      have htr : adcsTrace EH EG (n, r + k • adcsUnit EG a b) = if k = 0 then T₀ else T₁ := by
        rw [adcsTrace, adcsSupp_add_nsmul EG he]
        split_ifs
        · rfl
        · rw [hT₁, hT₀, adcsTrace, Finset.union_insert]
      change Set.indicator _ _ (n, r + k • adcsUnit EG a b) = _
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, adcs_currentSources_add_nsmul EG he, htr,
        adcs_currentWeight_add_nsmul EG J he r hr, hW₀, hc, mul_assoc]
    have hLsum : Summable fun k : ℕ ↦ F A (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) :=
      (hFε A).prod_factor (n, ⟨r, hr⟩)
    have hRsum : Summable fun k : ℕ ↦
        F (symmDiff A {a, b}) (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) :=
      (hFε (symmDiff A {a, b})).prod_factor (n, ⟨r, hr⟩)
    have hTk : ∀ k : ℕ, Q (if k = 0 then T₀ else T₁) → Q T₁ := by
      intro k hk
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0] at hk
        exact hQ _ _ (Finset.subset_insert _ _) hk
      · rwa [ite_eq_right hk0] at hk
    set M : ℝ := (if Q T₁ then 1 else 0) * W₀ with hM
    have hM0 : 0 ≤ M := by
      rw [hM]
      split_ifs
      · linarith
      · simp
    have hE' := (adcsFlip_hasSum_even (J s(a, b))).mul_left M
    have hO' := (adcsFlip_hasSum_odd (J s(a, b))).mul_left M
    have hP' := (adcsFlip_hasSum_even_pos (J s(a, b))).mul_left M
    by_cases h1 : currentSources EH n = A₁
    swap
    · have hz : ∀ (C : Set V) (k : ℕ), F C (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) = 0 := by
        intro C k
        rw [hterm, ite_eq_right]
        exact fun h ↦ h1 h.1
      simp only [hz, tsum_zero, mul_zero, le_refl]
    by_cases hA : currentSources EG r = A
    · -- even `k` on the left, odd `k` on the right
      have hL : ∀ k : ℕ, F A (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) ≤
          M * (if Even k then c k else 0) := by
        intro k
        rw [hterm]
        by_cases hk : Odd k
        · have hne : ¬ (symmDiff (currentSources EG r) {a, b} = A) := by
            rw [hA, symmDiff_eq_left]
            exact hXne
          simp only [hk, ↓reduceIte, hne, false_and, and_false, Nat.not_even_iff_odd.2 hk,
            mul_zero, le_refl]
        · have hev : Even k := Nat.not_odd_iff_even.1 hk
          simp only [hk, ↓reduceIte, hev]
          by_cases hq : Q (if k = 0 then T₀ else T₁)
          · have hq1 := hTk k hq
            simp only [h1, hA, hq, and_self, ↓reduceIte, hM, hq1, one_mul, le_refl]
          · simp only [hq, and_false, ↓reduceIte]
            exact mul_nonneg hM0 (hc0 k)
      have hR : ∀ k : ℕ, F (symmDiff A {a, b}) (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) =
          M * (if Odd k then c k else 0) := by
        intro k
        rw [hterm]
        by_cases hk : Odd k
        · have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
          simp only [hk, ↓reduceIte, hk0, h1, hA, true_and, hM]
          split_ifs <;> ring
        · have hne : ¬ (currentSources EG r = symmDiff A {a, b}) := by
            rw [hA, eq_comm, symmDiff_eq_left]
            exact hXne
          simp only [hk, ↓reduceIte, hne, false_and, and_false, mul_zero]
      calc Real.tanh (J s(a, b) / 2) * ∑' k : ℕ, F A (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k))
          ≤ Real.tanh (J s(a, b) / 2) * ∑' k : ℕ, M * (if Even k then c k else 0) :=
            mul_le_mul_of_nonneg_left (hLsum.tsum_le_tsum hL hE'.summable) ht0
        _ = M * (Real.tanh (J s(a, b) / 2) * Real.cosh (J s(a, b))) := by
            rw [hE'.tsum_eq]
            ring
        _ ≤ M * Real.sinh (J s(a, b)) :=
            mul_le_mul_of_nonneg_left (adcsFlip_tanh_mul_cosh_le hj0) hM0
        _ = ∑' k : ℕ, M * (if Odd k then c k else 0) := hO'.tsum_eq.symm
        _ = _ := tsum_congr fun k ↦ (hR k).symm
    by_cases hA' : currentSources EG r = symmDiff A {a, b}
    · -- odd `k` on the left, even `k` on the right
      have hL : ∀ k : ℕ, F A (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) =
          M * (if Odd k then c k else 0) := by
        intro k
        rw [hterm]
        by_cases hk : Odd k
        · have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
          have heq : symmDiff (currentSources EG r) {a, b} = A := by
            rw [hA', symmDiff_symmDiff_cancel_right]
          simp only [hk, ↓reduceIte, hk0, h1, heq, true_and, hM]
          split_ifs <;> ring
        · simp only [hk, ↓reduceIte, hA, false_and, and_false, mul_zero]
      have hR : ∀ k : ℕ, M * (if Even k ∧ k ≠ 0 then c k else 0) ≤
          F (symmDiff A {a, b}) (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) := by
        intro k
        rw [hterm]
        by_cases hk : Odd k
        · have hne : ¬ (symmDiff (currentSources EG r) {a, b} = symmDiff A {a, b}) := by
            rw [hA', symmDiff_symmDiff_cancel_right]
            exact fun h ↦ hA (hA'.trans h.symm)
          have hev : ¬ Even k := Nat.not_even_iff_odd.2 hk
          simp only [hk, ↓reduceIte, hne, false_and, and_false, hev, mul_zero, le_refl]
        · have hev : Even k := Nat.not_odd_iff_even.1 hk
          by_cases hk0 : k = 0
          · subst hk0
            simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero]
            split_ifs
            · exact mul_nonneg hW₀0 (hc0 0)
            · exact le_refl 0
          · simp only [hk, ↓reduceIte, hev, hk0, ne_eq, not_false_eq_true, and_self, h1, hA',
              true_and, hM]
            split_ifs
            · exact le_of_eq (by ring)
            · exact le_of_eq (by ring)
      calc Real.tanh (J s(a, b) / 2) * ∑' k : ℕ, F A (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k))
          = Real.tanh (J s(a, b) / 2) * ∑' k : ℕ, M * (if Odd k then c k else 0) := by
            rw [tsum_congr hL]
        _ = M * (Real.tanh (J s(a, b) / 2) * Real.sinh (J s(a, b))) := by
            rw [hO'.tsum_eq]
            ring
        _ = M * (Real.cosh (J s(a, b)) - 1) := by rw [adcsFlip_tanh_mul_sinh]
        _ = ∑' k : ℕ, M * (if Even k ∧ k ≠ 0 then c k else 0) := hP'.tsum_eq.symm
        _ ≤ _ := hP'.summable.tsum_le_tsum hR hRsum
    · -- no value of `k` gives the right sources
      have hzL : ∀ k : ℕ, F A (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) = 0 := by
        intro k
        rw [hterm, ite_eq_right]
        rintro ⟨-, h, -⟩
        by_cases hk : Odd k
        · rw [ite_eq_left hk] at h
          exact hA' (by rw [← h, symmDiff_symmDiff_cancel_right])
        · rw [ite_eq_right hk] at h
          exact hA h
      have hzR : ∀ k : ℕ, F (symmDiff A {a, b}) (adcsFlipEquiv EH EG he ((n, ⟨r, hr⟩), k)) = 0 := by
        intro k
        rw [hterm, ite_eq_right]
        rintro ⟨-, h, -⟩
        by_cases hk : Odd k
        · rw [ite_eq_left hk] at h
          exact hA (symmDiff_left_injective _ h)
        · rw [ite_eq_right hk] at h
          exact hA' h
      simp only [hzL, hzR, tsum_zero, mul_zero, le_refl]
  rw [hWsum A, hWsum (symmDiff A {a, b}), ← tsum_mul_left]
  exact ((hFε A).prod.mul_left _).tsum_le_tsum hslice (hFε (symmDiff A {a, b})).prod

end Ising3D
