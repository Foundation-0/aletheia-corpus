import Ising.Shared.Isotropic.Coupling.LAdicIndependenceGen
import Ising.Shared.Consequences.Arithmetic.EulerLog

/-!
# Theorem D4 in the form of `Challenge_full.lean`: statement C13
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

namespace Ising3D

/-- The ring `R = ⋃_N ℤ[1/N][[x]]` of Theorem D4: power series all of whose coefficients lie in
`ℤ[1/N]` for one `N`. -/
def boundedDenomSeries : Subring ℚ⟦X⟧ :=
  ⨆ N : ℕ, (PowerSeries.map (Subring.closure {(N : ℚ)⁻¹}).subtype).range

/-- The ring `M = R[1/x] ⊆ ℚ((x))` of Theorem D4. -/
def boundedDenomLaurent : Subring ℚ⸨X⸩ :=
  Subring.closure
    ((fun g : ℚ⟦X⟧ ↦ (g : ℚ⸨X⸩)) '' (boundedDenomSeries : Set ℚ⟦X⟧) ∪ {HahnSeries.single (-1) 1})

/-- `Y₁ = 2(ψ - ln 2) = 2 p(x²) - 3 log(1 - x²)` as a power series in `x = tanh K`. -/
def seriesY₁ : ℚ⟦X⟧ :=
  2 • isotropicSeries.subst ((PowerSeries.X : ℚ⟦X⟧) ^ 2) -
    3 • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ 2)

/-- `Y₂ = 2K = log((1 + x)/(1 - x))` as a power series in `x = tanh K`. -/
def seriesY₂ : ℚ⟦X⟧ :=
  PowerSeries.log ℚ - (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧))

/-! ### Step 1: identifying the two series -/

/-- `Y₂ = 2κ`, where `κ = artanh x`. -/
theorem seriesY₂_eq : seriesY₂ = 2 * artanhSeries := by
  ext k
  have hX : (-(PowerSeries.X : ℚ⟦X⟧)) = -(PowerSeries.X : ℚ⟦X⟧) ^ 1 := by rw [pow_one]
  rw [seriesY₂, map_sub, hX, coeff_log_subst_neg_X_pow one_ne_zero, PowerSeries.coeff_log,
    show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) by rw [map_ofNat], PowerSeries.coeff_C_mul,
    artanhSeries, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.even_or_odd k with he | ho
    · have h1 : Odd (k + 1) := he.add_one
      simp [hk.ne', Nat.not_odd_iff_even.mpr he, h1.neg_one_pow]
      ring
    · have h1 : Even (k + 1) := ho.add_one
      simp [hk.ne', ho, h1.neg_one_pow]
      ring

/-- `Y₁ = 2 Y₀`, where `Y₀` is the pressure series in `x`. -/
theorem seriesY₁_eq : seriesY₁ = 2 * pressureSeriesX := by
  ext N
  rw [seriesY₁, map_sub, map_nsmul, map_nsmul, PowerSeries.coeff_subst_X_pow two_ne_zero,
    coeff_log_subst_neg_X_pow two_ne_zero,
    show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) by rw [map_ofNat], PowerSeries.coeff_C_mul,
    pressureSeriesX, PowerSeries.coeff_mk]
  by_cases h : 2 ∣ N
  · simp [h, even_iff_two_dvd]
    ring
  · simp [h, even_iff_two_dvd]

/-! ### Step 2: elements of `R` have only finitely many primes in their denominators -/

/-- The rationals that are `ℓ`-integral for every prime `ℓ > B`. -/
def ratIntegralAbove (B : ℕ) : Subring ℚ where
  carrier := {q | ∀ ℓ : ℕ, ℓ.Prime → B < ℓ → padicNorm ℓ q ≤ 1}
  mul_mem' {a b} ha hb ℓ hℓ hB := by
    have := Fact.mk hℓ
    rw [padicNorm.mul]
    exact (mul_le_mul (ha ℓ hℓ hB) (hb ℓ hℓ hB) (padicNorm.nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  one_mem' ℓ hℓ _ := by simp
  add_mem' {a b} ha hb ℓ hℓ hB := by
    have := Fact.mk hℓ
    exact padicNorm.nonarchimedean.trans (max_le (ha ℓ hℓ hB) (hb ℓ hℓ hB))
  zero_mem' ℓ hℓ _ := by simp
  neg_mem' {a} ha ℓ hℓ hB := by
    rw [padicNorm.neg]
    exact ha ℓ hℓ hB

/-- `ratIntegralAbove` is monotone in the bound. -/
theorem ratIntegralAbove_mono {B B' : ℕ} (h : B ≤ B') :
    ratIntegralAbove B ≤ ratIntegralAbove B' :=
  fun _ hq ℓ hℓ hB ↦ hq ℓ hℓ (lt_of_le_of_lt h hB)

/-- `1/N` is `ℓ`-integral for every prime `ℓ > N`. -/
theorem inv_mem_ratIntegralAbove (N : ℕ) : (N : ℚ)⁻¹ ∈ ratIntegralAbove N := by
  intro ℓ hℓ hN
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  · have := Fact.mk hℓ
    rw [inv_eq_one_div, padicNorm.div, padicNorm.one,
      (padicNorm.nat_eq_one_iff N).mpr (Nat.not_dvd_of_pos_of_lt hN0 hN)]
    norm_num

/-- The power series with only finitely many primes in their denominators. -/
def finPrimeDenomSeries : Subring ℚ⟦X⟧ where
  carrier := {f | ∃ B : ℕ, ∀ n : ℕ, PowerSeries.coeff n f ∈ ratIntegralAbove B}
  mul_mem' {f g} hf hg := by
    obtain ⟨B₁, h₁⟩ := hf
    obtain ⟨B₂, h₂⟩ := hg
    refine ⟨max B₁ B₂, fun n ↦ ?_⟩
    rw [PowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun p _ ↦ Subring.mul_mem _
      (ratIntegralAbove_mono (le_max_left B₁ B₂) (h₁ p.1))
      (ratIntegralAbove_mono (le_max_right B₁ B₂) (h₂ p.2))
  one_mem' := ⟨0, fun n ↦ by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _⟩
  add_mem' {f g} hf hg := by
    obtain ⟨B₁, h₁⟩ := hf
    obtain ⟨B₂, h₂⟩ := hg
    refine ⟨max B₁ B₂, fun n ↦ ?_⟩
    rw [map_add]
    exact Subring.add_mem _ (ratIntegralAbove_mono (le_max_left B₁ B₂) (h₁ n))
      (ratIntegralAbove_mono (le_max_right B₁ B₂) (h₂ n))
  zero_mem' := ⟨0, fun n ↦ by simp⟩
  neg_mem' {f} hf := by
    obtain ⟨B, h⟩ := hf
    exact ⟨B, fun n ↦ by simpa using Subring.neg_mem _ (h n)⟩

/-- Membership in `finPrimeDenomSeries` gives finitely many primes in the denominators. -/
theorem hasFinitelyManyPrimeDenoms_of_mem {f : ℚ⟦X⟧} (hf : f ∈ finPrimeDenomSeries) :
    HasFinitelyManyPrimeDenoms f := by
  obtain ⟨B, h⟩ := hf
  exact ⟨B, fun ℓ hℓ hB n ↦ h n ℓ hℓ hB⟩

/-- **Step 2.** `R ⊆ {f : only finitely many primes in the denominators of f}`. -/
theorem boundedDenomSeries_le : boundedDenomSeries ≤ finPrimeDenomSeries := by
  refine iSup_le fun N ↦ ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨N, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_map]
  exact (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (inv_mem_ratIntegralAbove N)))
    (PowerSeries.coeff n f).2

/-! ### Step 3: elements of `M = R[1/x]` -/

/-- `x ∈ R`. -/
theorem X_mem_boundedDenomSeries : (PowerSeries.X : ℚ⟦X⟧) ∈ boundedDenomSeries :=
  (le_iSup (fun N : ℕ ↦ (PowerSeries.map (Subring.closure {(N : ℚ)⁻¹}).subtype).range) 0)
    ⟨PowerSeries.X, PowerSeries.map_X _⟩

/-- **Step 3.** Every `y ∈ M` satisfies `x^k y ∈ R` for some `k`. -/
theorem exists_X_pow_mul_eq_coe {y : ℚ⸨X⸩} (hy : y ∈ boundedDenomLaurent) :
    ∃ k : ℕ, ∃ r ∈ boundedDenomSeries,
      ((PowerSeries.X ^ k : ℚ⟦X⟧) : ℚ⸨X⸩) * y = (r : ℚ⸨X⸩) := by
  have hX := X_mem_boundedDenomSeries
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | hx
    · exact ⟨0, g, hg, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, 1, Subring.one_mem _, ?_⟩
      rw [pow_one, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
      simp
  | zero => exact ⟨0, 0, Subring.zero_mem _, by simp⟩
  | one => exact ⟨0, 1, Subring.one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k₁, r₁, hr₁, e₁⟩ := hx
    obtain ⟨k₂, r₂, hr₂, e₂⟩ := hy
    refine ⟨k₁ + k₂, PowerSeries.X ^ k₂ * r₁ + PowerSeries.X ^ k₁ * r₂,
      Subring.add_mem _ (Subring.mul_mem _ (Subring.pow_mem _ hX _) hr₁)
        (Subring.mul_mem _ (Subring.pow_mem _ hX _) hr₂), ?_⟩
    rw [map_add, map_mul, map_mul, ← e₁, ← e₂, pow_add, map_mul]
    ring
  | neg x _ hx =>
    obtain ⟨k, r, hr, e⟩ := hx
    exact ⟨k, -r, Subring.neg_mem _ hr, by rw [map_neg, ← e, mul_neg]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k₁, r₁, hr₁, e₁⟩ := hx
    obtain ⟨k₂, r₂, hr₂, e₂⟩ := hy
    refine ⟨k₁ + k₂, r₁ * r₂, Subring.mul_mem _ hr₁ hr₂, ?_⟩
    rw [map_mul, ← e₁, ← e₂, pow_add, map_mul]
    ring

/-! ### Step 4: the ℓ-adic descent -/

/-- A relation `Σ_{s ∈ S} q_s Y₁^{s₀} Y₂^{s₁} = 0` with coefficients having finitely many primes
in their denominators is trivial. -/
theorem eq_zero_of_sum_seriesY (S : Finset (Fin 2 →₀ ℕ)) (q : (Fin 2 →₀ ℕ) → ℚ⟦X⟧)
    (hq : ∀ s ∈ S, q s ∈ finPrimeDenomSeries)
    (h : ∑ s ∈ S, q s * seriesY₁ ^ (s 0) * seriesY₂ ^ (s 1) = 0) :
    ∀ s ∈ S, q s = 0 := by
  classical
  intro s₀ hs₀
  set n := S.sup fun s ↦ s 0 + s 1 with hn
  set m : ℕ → ℕ → ℚ⟦X⟧ := fun j k ↦ ∑ s ∈ S with (s 1, s 0) = (j, k), 2 ^ (j + k) * q s
    with hmdef
  have h2 : (2 : ℚ⟦X⟧) ∈ finPrimeDenomSeries := by
    rw [show (2 : ℚ⟦X⟧) = 1 + 1 by norm_num]
    exact Subring.add_mem _ (Subring.one_mem _) (Subring.one_mem _)
  have hm : ∀ j k, HasFinitelyManyPrimeDenoms (m j k) := fun j k ↦
    hasFinitelyManyPrimeDenoms_of_mem <| Subring.sum_mem _ fun s hs ↦
      Subring.mul_mem _ (Subring.pow_mem _ h2 _) (hq s (Finset.mem_filter.mp hs).1)
  have hS : ∀ s ∈ S, (s 1, s 0) ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro s hs
    have h1 := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hs
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hsum : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      artanhSeries ^ j * pressureSeriesX ^ k * m j k = 0 := by
    refine Eq.trans ?_ h
    rw [← Finset.sum_fiberwise_of_maps_to hS, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨_, hjk⟩ := Finset.mem_filter.mp hs
    rw [Prod.mk.injEq] at hjk
    rw [← hjk.1, ← hjk.2, seriesY₁_eq, seriesY₂_eq]
    ring
  have hs₀n := hS s₀ hs₀
  rw [Finset.mem_product] at hs₀n
  have hz := ladic_independence_of_finitelyManyPrimeDenoms n m hm hsum (s₀ 1) hs₀n.1 (s₀ 0)
    hs₀n.2
  rw [hmdef] at hz
  simp only at hz
  rw [Finset.sum_eq_single s₀] at hz
  · have h2ne : (2 : ℚ⟦X⟧) ^ (s₀ 1 + s₀ 0) ≠ 0 := by
      refine pow_ne_zero _ fun h0 ↦ ?_
      have := congrArg (PowerSeries.coeff 0) h0
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat, map_zero] at this
      norm_num at this
    exact (mul_eq_zero.mp hz).resolve_left h2ne
  · intro s hs hne
    obtain ⟨_, hjk⟩ := Finset.mem_filter.mp hs
    rw [Prod.mk.injEq] at hjk
    exact (hne (Finsupp.ext fun i ↦ by fin_cases i <;> simp_all)).elim
  · intro hs
    exact (hs (Finset.mem_filter.mpr ⟨hs₀, rfl⟩)).elim

/-- **C13** (Theorem D4): `Y₁ = 2(ψ - ln 2)` and `Y₂ = 2K` are algebraically independent over
`M = R[1/x]`, where `R = ⋃_N ℤ[1/N][[x]]` and `x = tanh K`. -/
theorem seriesY₁_seriesY₂_algebraicIndependent :
    AlgebraicIndependent boundedDenomLaurent ![(seriesY₁ : ℚ⸨X⸩), (seriesY₂ : ℚ⸨X⸩)] := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  choose k r hr hkr using fun s ↦ exists_X_pow_mul_eq_coe (P.coeff s).2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ s ∈ P.support, k s ≤ K :=
    ⟨∑ s ∈ P.support, k s, fun s hs ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs⟩
  set r' : (Fin 2 →₀ ℕ) → ℚ⟦X⟧ := fun s ↦ PowerSeries.X ^ (K - k s) * r s with hr'def
  have hr' : ∀ s ∈ P.support, ((PowerSeries.X ^ K : ℚ⟦X⟧) : ℚ⸨X⸩) *
      ((P.coeff s : boundedDenomLaurent) : ℚ⸨X⸩) = (r' s : ℚ⸨X⸩) := by
    intro s hs
    have e : (PowerSeries.X : ℚ⟦X⟧) ^ K = PowerSeries.X ^ (K - k s) * PowerSeries.X ^ k s := by
      rw [← pow_add, Nat.sub_add_cancel (hK s hs)]
    rw [e, map_mul, mul_assoc, hkr s, ← map_mul]
  have hsum : ∑ s ∈ P.support, r' s * seriesY₁ ^ (s 0) * seriesY₂ ^ (s 1) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have h0 := congrArg (fun z ↦ ((PowerSeries.X ^ K : ℚ⟦X⟧) : ℚ⸨X⸩) * z) hP
    simp only [mul_zero] at h0
    rw [map_zero, ← h0, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hr' s hs, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Algebra.algebraMap_ofSubring, Subring.coe_subtype]
    ring
  have hzero := eq_zero_of_sum_seriesY P.support r' (fun s _ ↦ boundedDenomSeries_le
    (Subring.mul_mem _ (Subring.pow_mem _ X_mem_boundedDenomSeries _) (hr s))) hsum
  by_contra hP0
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hP0
  have hXK : ((PowerSeries.X ^ K : ℚ⟦X⟧) : ℚ⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr
      (pow_ne_zero _ PowerSeries.X_ne_zero)
  have h1 := hr' s hs
  rw [hzero s hs, map_zero] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left hXK
  exact MvPolynomial.mem_support_iff.mp hs (by exact_mod_cast h2)

end Ising3D
