import Ising.Shared.Strips.Bonds.BondEigen
import Ising.Shared.Analysis.PowerSeries.RegAt

/-!
# Self-adjointness of the transfer kernel and the variational identity (L3)

With the bilinear form `⟨u, v⟩ = Σ_T q^{|T|/2} u_T v_T` on the even states, the transfer operator
`(T v)_{S'} = Σ_S T(S', S) v_S` is self-adjoint. For the eigenpair `(λ, ξ)` and any splitting
`ξ = a + b` this gives `λ ⟨a, a⟩ = ⟨a, T a⟩ + ⟨b, (λ - T) b⟩`. Taking for `a` the truncation of
`ξ` below degree `ν`: if the coefficients of `ξ` below degree `ν` are regular at `z`, then the
coefficients of `λ` below degree `2ν` are regular at `z`, and at degree `2ν` the coefficient of
`λ` is, up to a regular term, `Σ_T q^{|T|/2} (1 - q^{|T|/2}) ((ξ_T)_ν)²`.
-/

open Finset

namespace Ising3D

/-- The bilinear form `⟨u, v⟩ = Σ_T q^{|T|/2} u_T v_T` over the even states `T` of `Ω`. -/
noncomputable def bondPair (Ω : Finset Site) (u v : Finset Site → BondSeries) : BondSeries :=
  ∑ T ∈ evenStates Ω, MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * u T * v T

/-- The transfer operator `(T v)_{S'} = Σ_S T(S', S) v_S` on vectors indexed by the even
states. -/
noncomputable def bondApply (Ω : Finset Site) (𝔅 : Finset Bond) (v : Finset Site → BondSeries)
    (S' : Finset Site) : BondSeries :=
  ∑ S ∈ evenStates Ω, bondKernel 𝔅 S' S * v S

/-- The bilinear form is symmetric. -/
theorem bondPair_comm (Ω : Finset Site) (u v : Finset Site → BondSeries) :
    bondPair Ω u v = bondPair Ω v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The transfer operator is self-adjoint: `⟨u, T v⟩ = ⟨T u, v⟩`. -/
theorem bondPair_bondApply_comm (Ω : Finset Site) (𝔅 : Finset Bond)
    (u v : Finset Site → BondSeries) :
    bondPair Ω u (bondApply Ω 𝔅 v) = bondPair Ω (bondApply Ω 𝔅 u) v := by
  simp only [bondPair, bondApply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' _ ↦ ?_
  have h := bondKernel_symm 𝔅 S' S
  calc MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S'.card / 2)) * u S' * (bondKernel 𝔅 S' S * v S)
      = (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S'.card / 2)) * bondKernel 𝔅 S' S) *
          u S' * v S := by ring
    _ = (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) * bondKernel 𝔅 S S') *
          u S' * v S := by rw [h]
    _ = _ := by ring

/-- In terms of the transfer operator, the eigen-equation reads `T ξ = λ ξ` on the even
states. -/
theorem isBondEigenpair_bondApply {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) {S : Finset Site}
    (hS : S ∈ evenStates Ω) : bondApply Ω 𝔅 xi S = lam * xi S :=
  (h.eigen S hS).symm

/-- The variational identity: for an eigenpair `(λ, ξ)` and a splitting `ξ = a + b` on the even
states, `λ ⟨a, a⟩ = ⟨a, T a⟩ + (λ ⟨b, b⟩ - ⟨b, T b⟩)`. -/
theorem bondPair_variational {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi)
    (a b : Finset Site → BondSeries) (hab : ∀ S ∈ evenStates Ω, xi S = a S + b S) :
    lam * bondPair Ω a a =
      bondPair Ω a (bondApply Ω 𝔅 a) +
        (lam * bondPair Ω b b - bondPair Ω b (bondApply Ω 𝔅 b)) := by
  have hA : ∀ S ∈ evenStates Ω,
      bondApply Ω 𝔅 a S + bondApply Ω 𝔅 b S = lam * a S + lam * b S := by
    intro S hS
    rw [← mul_add, ← hab S hS, ← isBondEigenpair_bondApply h hS]
    simp only [bondApply, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun S' hS' ↦ by rw [hab S' hS']
  have hsa := bondPair_bondApply_comm Ω 𝔅 a b
  have key : ∀ T ∈ evenStates Ω,
      lam * (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * a T * a T) =
        MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * a T *
            bondApply Ω 𝔅 a T +
          (lam * (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * b T * b T) -
            MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * b T *
              bondApply Ω 𝔅 b T) +
          (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * a T *
              bondApply Ω 𝔅 b T -
            MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * bondApply Ω 𝔅 a T *
              b T) := by
    intro T hT
    linear_combination
      (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * (b T - a T)) * hA T hT
  simp only [bondPair] at hsa ⊢
  rw [Finset.mul_sum, Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsa, sub_self, add_zero]

/-! ### Coefficients of products of series vanishing below a degree -/

section Vanishing

variable {σ R : Type*} [CommSemiring R]

/-- If `f` vanishes below degree `m` and `g` below degree `n`, then `f * g` vanishes below
degree `m + n`. -/
theorem coeff_mul_eq_zero_of_degree_lt_add {f g : MvPowerSeries σ R} {m n : ℕ}
    (hf : ∀ α : σ →₀ ℕ, α.degree < m → MvPowerSeries.coeff α f = 0)
    (hg : ∀ β : σ →₀ ℕ, β.degree < n → MvPowerSeries.coeff β g = 0) {μ : σ →₀ ℕ}
    (hμ : μ.degree < m + n) : MvPowerSeries.coeff μ (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  by_cases h1 : p.1.degree < m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- If `g` vanishes below degree `d` and `|μ| = d`, then `[w^μ] (f * g) = f(0) [w^μ] g`. -/
theorem coeff_mul_eq_constantCoeff_mul_of_degree_eq {f g : MvPowerSeries σ R} {d : ℕ}
    (hg : ∀ β : σ →₀ ℕ, β.degree < d → MvPowerSeries.coeff β g = 0) {μ : σ →₀ ℕ}
    (hμ : μ.degree = d) :
    MvPowerSeries.coeff μ (f * g) = MvPowerSeries.constantCoeff f * MvPowerSeries.coeff μ g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, μ)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
    by_cases h2 : p.2.degree < d
    · rw [hg _ h2, mul_zero]
    · exfalso
      have h1 : p.1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      exact hne (Prod.ext h1 (by rw [← hp, h1, zero_add]))
  · intro h
    exact absurd (by simp) h

/-- If `f` and `g` vanish below degree `ν` and `|μ| = 2ν`, then only the splittings
`μ = α + β` with `|α| = |β| = ν` contribute to `[w^μ] (f * g)`. -/
theorem coeff_mul_eq_sum_filter_degree_eq [DecidableEq σ] {f g : MvPowerSeries σ R} {ν : ℕ}
    (hf : ∀ α : σ →₀ ℕ, α.degree < ν → MvPowerSeries.coeff α f = 0)
    (hg : ∀ β : σ →₀ ℕ, β.degree < ν → MvPowerSeries.coeff β g = 0) {μ : σ →₀ ℕ}
    (hμ : μ.degree = 2 * ν) :
    MvPowerSeries.coeff μ (f * g) =
      ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_filter_of_ne]
  intro p hp hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  by_contra h1
  rcases Nat.lt_or_gt_of_ne h1 with h1 | h1
  · exact hne (by rw [hf _ h1, zero_mul])
  · exact hne (by rw [hg _ (by omega), mul_zero])

end Vanishing

/-! ### Dividing by a series with constant coefficient `1` -/

section Divide

variable {σ : Type*}

/-- If `f(0) = 1`, then `[w^μ] (g * f) - [w^μ] g` only involves the coefficients of `g` below
degree `|μ|` and those of `f` up to degree `|μ|`: if these are regular, so is the
difference. -/
theorem coeff_mul_sub_coeff_mem_regAt {z : ℂ} {f g : MvPowerSeries σ (RatFunc ℚ)}
    (hf0 : MvPowerSeries.constantCoeff f = 1) (μ : σ →₀ ℕ) (hg : seriesRegBelow z μ.degree g)
    (hf : seriesRegBelow z (μ.degree + 1) f) :
    MvPowerSeries.coeff μ (g * f) - MvPowerSeries.coeff μ g ∈ regAt z := by
  classical
  have hmem : (μ, 0) ∈ antidiagonal μ := by simp
  rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_one, add_sub_cancel_left]
  refine Subring.sum_mem _ fun p hp ↦ ?_
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hp, map_add]
  have h2 : p.2.degree ≠ 0 := fun h0 ↦ by
    have h2 : p.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp h0
    exact hne (Prod.ext (by rw [← hp, h2, add_zero]) h2)
  exact Subring.mul_mem _ (hg _ (by omega)) (hf _ (by omega))

/-- If `g * f = h` with `f(0) = 1`, and `f`, `h` are regular below degree `k`, then so is
`g`. -/
theorem seriesRegBelow_of_mul_eq {z : ℂ} {k : ℕ} {f g h : MvPowerSeries σ (RatFunc ℚ)}
    (hgf : g * f = h) (hf0 : MvPowerSeries.constantCoeff f = 1) (hf : seriesRegBelow z k f)
    (hh : seriesRegBelow z k h) : seriesRegBelow z k g := by
  suffices H : ∀ n, ∀ μ : σ →₀ ℕ, μ.degree = n → n < k → MvPowerSeries.coeff μ g ∈ regAt z from
    fun μ hμ ↦ H _ μ rfl hμ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ hμn hnk
    have hB := coeff_mul_sub_coeff_mem_regAt hf0 μ
      (fun α hα ↦ ih _ (hμn ▸ hα) α rfl (by omega)) (seriesRegBelow_mono (by omega) hf)
    rw [hgf] at hB
    have hsub := Subring.sub_mem _ (hh μ (by omega)) hB
    rwa [sub_sub_cancel] at hsub

end Divide

/-! ### Truncating the eigenvector below degree `ν` -/

/-- The transfer kernel has coefficients regular at every `z`. -/
theorem seriesRegBelow_bondKernel (z : ℂ) (k : ℕ) (𝔅 : Finset Bond) (S' S : Finset Site) :
    seriesRegBelow z k (bondKernel 𝔅 S' S) := by
  unfold bondKernel bondSource bondMonomial
  exact seriesRegBelow_mul
    (seriesRegBelow_sum _ _ fun B _ ↦ seriesRegBelow_prod _ _ fun b _ ↦ seriesRegBelow_X z k b)
    (seriesRegBelow_C k (Subring.pow_mem _ (X_mem_regAt z) _))

/-- The variational identity with `a` the truncation of `ξ` below degree `ν > 0` and
`b = ξ - a`: `λ N = M + E`, where `N = ⟨a, a⟩` has constant coefficient `1`, `N` and
`M = ⟨a, T a⟩` have regular coefficients, and `E = λ ⟨b, b⟩ - ⟨b, T b⟩` vanishes below degree
`2ν` and is the polar sum at degree `2ν`. -/
theorem exists_bondLam_mul_eq_add {z : ℂ} {ν : ℕ} {Ω : Finset Site} {𝔅 : Finset Bond}
    (h : ∀ T, seriesRegBelow z ν (bondXi Ω 𝔅 T)) (hν : 0 < ν) :
    ∃ N M E : BondSeries, bondLam Ω 𝔅 * N = M + E ∧ MvPowerSeries.constantCoeff N = 1 ∧
      (∀ k, seriesRegBelow z k N) ∧ (∀ k, seriesRegBelow z k M) ∧
      (∀ μ : Bond →₀ ℕ, μ.degree < 2 * ν → MvPowerSeries.coeff μ E = 0) ∧
      ∀ μ : Bond →₀ ℕ, μ.degree = 2 * ν → MvPowerSeries.coeff μ E =
        ∑ T ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
            ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
              MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) *
                MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) := by
  classical
  let a : Finset Site → BondSeries := fun T μ ↦
    if μ.degree < ν then MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) else 0
  have ha : ∀ T μ, MvPowerSeries.coeff μ (a T) =
      if μ.degree < ν then MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) else 0 := fun _ _ ↦ rfl
  let b : Finset Site → BondSeries := fun T ↦ bondXi Ω 𝔅 T - a T
  have hab : ∀ S ∈ evenStates Ω, bondXi Ω 𝔅 S = a S + b S := fun S _ ↦ by simp [b]
  have haR : ∀ T k, seriesRegBelow z k (a T) := by
    intro T k μ _
    rw [ha]
    split_ifs with hμ
    · exact h T μ hμ
    · exact Subring.zero_mem _
  have hb0 : ∀ T, ∀ μ : Bond →₀ ℕ, μ.degree < ν → MvPowerSeries.coeff μ (b T) = 0 := by
    intro T μ hμ
    simp only [b, map_sub, ha, hμ, ↓reduceIte, sub_self]
  have hbξ : ∀ T, ∀ μ : Bond →₀ ℕ, ν ≤ μ.degree →
      MvPowerSeries.coeff μ (b T) = MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) := by
    intro T μ hμ
    simp only [b, map_sub, ha, not_lt.mpr hμ, ↓reduceIte, sub_zero]
  have hTb0 : ∀ T, ∀ μ : Bond →₀ ℕ, μ.degree < ν →
      MvPowerSeries.coeff μ (bondApply Ω 𝔅 b T) = 0 := by
    intro T μ hμ
    rw [bondApply, map_sum]
    exact Finset.sum_eq_zero fun S _ ↦ coeff_mul_eq_zero_of_degree_lt_add (m := 0)
      (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) (hb0 S) (by omega)
  have hTb : ∀ T ∈ evenStates Ω, ∀ μ : Bond →₀ ℕ, μ.degree = ν →
      MvPowerSeries.coeff μ (bondApply Ω 𝔅 b T) =
        (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) := by
    intro T hT μ hμ
    rw [bondApply, map_sum, Finset.sum_eq_single T]
    · rw [coeff_mul_eq_constantCoeff_mul_of_degree_eq (hb0 T) hμ, bondKernel, map_mul,
        constantCoeff_bondSource, MvPowerSeries.constantCoeff_C, symmDiff_self, hbξ T μ hμ.ge]
      simp
    · intro S _ hST
      rw [coeff_mul_eq_constantCoeff_mul_of_degree_eq (hb0 S) hμ, bondKernel, map_mul,
        constantCoeff_bondSource]
      have hne : symmDiff S T ≠ ∅ := fun h' ↦ hST (symmDiff_eq_bot.mp h')
      simp only [hne, ↓reduceIte, zero_mul]
    · exact fun hT' ↦ absurd hT hT'
  have hbb : ∀ μ : Bond →₀ ℕ, μ.degree < 2 * ν →
      MvPowerSeries.coeff μ (bondPair Ω b b) = 0 := by
    intro μ hμ
    rw [bondPair, map_sum]
    refine Finset.sum_eq_zero fun T _ ↦
      coeff_mul_eq_zero_of_degree_lt_add (m := ν) (n := ν) ?_ (hb0 T) (by omega)
    intro α hα
    rw [MvPowerSeries.coeff_C_mul, hb0 T α hα, mul_zero]
  have hbTb : ∀ μ : Bond →₀ ℕ, μ.degree < 2 * ν →
      MvPowerSeries.coeff μ (bondPair Ω b (bondApply Ω 𝔅 b)) = 0 := by
    intro μ hμ
    rw [bondPair, map_sum]
    refine Finset.sum_eq_zero fun T _ ↦
      coeff_mul_eq_zero_of_degree_lt_add (m := ν) (n := ν) ?_ (hTb0 T) (by omega)
    intro α hα
    rw [MvPowerSeries.coeff_C_mul, hb0 T α hα, mul_zero]
  refine ⟨bondPair Ω a a, bondPair Ω a (bondApply Ω 𝔅 a),
    bondLam Ω 𝔅 * bondPair Ω b b - bondPair Ω b (bondApply Ω 𝔅 b),
    bondPair_variational (isBondEigenpair_bond Ω 𝔅) a b hab, ?_, ?_, ?_, ?_, ?_⟩
  · have ha0 : ∀ T, MvPowerSeries.constantCoeff (a T) =
        MvPowerSeries.constantCoeff (bondXi Ω 𝔅 T) := by
      intro T
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha]
      simp [hν]
    rw [bondPair, map_sum, Finset.sum_eq_single ∅]
    · simp [ha0, bondXi_empty]
    · intro T _ hT
      rw [map_mul, ha0, constantCoeff_bondXi Ω 𝔅 hT, mul_zero]
    · exact fun h' ↦ absurd (empty_mem_evenStates Ω) h'
  · intro k
    exact seriesRegBelow_sum _ _ fun T _ ↦ seriesRegBelow_mul
      (seriesRegBelow_mul (seriesRegBelow_C k (Subring.pow_mem _ (X_mem_regAt z) _)) (haR T k))
      (haR T k)
  · intro k
    exact seriesRegBelow_sum _ _ fun T _ ↦ seriesRegBelow_mul
      (seriesRegBelow_mul (seriesRegBelow_C k (Subring.pow_mem _ (X_mem_regAt z) _)) (haR T k))
      (seriesRegBelow_sum _ _ fun S _ ↦
        seriesRegBelow_mul (seriesRegBelow_bondKernel z k 𝔅 T S) (haR S k))
  · intro μ hμ
    rw [map_sub, coeff_mul_eq_zero_of_degree_lt_add (m := 0) (n := 2 * ν)
      (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) hbb (by omega), hbTb μ hμ, sub_zero]
  · intro μ hμ
    rw [map_sub, coeff_mul_eq_constantCoeff_mul_of_degree_eq hbb hμ, constantCoeff_bondLam,
      one_mul, bondPair, bondPair, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, mul_assoc, MvPowerSeries.coeff_C_mul,
      coeff_mul_eq_sum_filter_degree_eq (hb0 T) (hb0 T) hμ,
      coeff_mul_eq_sum_filter_degree_eq (hb0 T) (hTb0 T) hμ, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1.degree = ν := (Finset.mem_filter.mp hp).2
    have hp2 : p.2.degree = ν := by
      have hpa := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hpa, map_add]
      omega
    rw [hbξ T p.1 hp1.ge, hbξ T p.2 hp2.ge, hTb T hT p.2 hp2]
    ring

/-- L3, regular part: if the coefficients of `ξ` below degree `ν` are regular at `z`, then the
coefficients of `λ` below degree `2ν` are regular at `z`. -/
theorem bondLam_seriesRegBelow_two_mul {z : ℂ} {ν : ℕ} {Ω : Finset Site} {𝔅 : Finset Bond}
    (h : ∀ T, seriesRegBelow z ν (bondXi Ω 𝔅 T)) : seriesRegBelow z (2 * ν) (bondLam Ω 𝔅) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact fun μ hμ ↦ absurd hμ (Nat.not_lt_zero _)
  obtain ⟨N, M, E, hNME, hN0, hN, hM, hE, -⟩ := exists_bondLam_mul_eq_add h hν
  refine seriesRegBelow_of_mul_eq hNME hN0 (hN _) fun μ hμ ↦ ?_
  rw [map_add, hE μ hμ, add_zero]
  exact hM _ μ hμ

/-- L3, polar part: if the coefficients of `ξ` below degree `ν` are regular at `z`, then for
`|μ| = 2ν` the coefficient `[w^μ] λ` differs by a function regular at `z` from
`Σ_T q^{|T|/2} (1 - q^{|T|/2}) Σ_{α + β = μ, |α| = |β| = ν} [w^α] ξ_T [w^β] ξ_T`. -/
theorem coeff_bondLam_sub_polar_mem_regAt {z : ℂ} {ν : ℕ} {Ω : Finset Site} {𝔅 : Finset Bond}
    (h : ∀ T, seriesRegBelow z ν (bondXi Ω 𝔅 T)) {μ : Bond →₀ ℕ} (hμ : μ.degree = 2 * ν) :
    MvPowerSeries.coeff μ (bondLam Ω 𝔅) -
        ∑ T ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
            ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
              MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈
      regAt z := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff _).mp hμ
    subst hμ0
    have hξ0 : ∀ T, MvPowerSeries.coeff 0 (bondXi Ω 𝔅 T) ∈ regAt z := by
      intro T
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      by_cases hT : T = ∅
      · rw [hT, bondXi_empty, map_one]
        exact Subring.one_mem _
      · rw [constantCoeff_bondXi Ω 𝔅 hT]
        exact Subring.zero_mem _
    have hX : ∀ T : Finset Site, (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) ∈ regAt z :=
      fun _ ↦ Subring.pow_mem _ (X_mem_regAt z) _
    refine Subring.sub_mem _ ?_ (Subring.sum_mem _ fun T _ ↦ Subring.mul_mem _
      (Subring.mul_mem _ (hX T) (Subring.sub_mem _ (Subring.one_mem _) (hX T)))
      (Subring.sum_mem _ fun p hp ↦ ?_))
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_bondLam]
      exact Subring.one_mem _
    · have hp0 : p = (0, 0) := by simpa using (Finset.mem_filter.mp hp).1
      rw [hp0]
      exact Subring.mul_mem _ (hξ0 T) (hξ0 T)
  obtain ⟨N, M, E, hNME, hN0, hN, hM, -, hE⟩ := exists_bondLam_mul_eq_add h hν
  rw [← hE μ hμ]
  have hB := coeff_mul_sub_coeff_mem_regAt hN0 μ
    (by rw [hμ]; exact bondLam_seriesRegBelow_two_mul h) (hN _)
  rw [hNME, map_add] at hB
  have hsub := Subring.sub_mem _ (hM _ μ (Nat.lt_succ_self _)) hB
  convert hsub using 1
  ring

end Ising3D
