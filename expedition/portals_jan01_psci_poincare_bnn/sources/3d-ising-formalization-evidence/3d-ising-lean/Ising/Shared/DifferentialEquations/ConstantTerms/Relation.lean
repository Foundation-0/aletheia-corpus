import Ising.Shared.DifferentialEquations.ConstantTerms.Numer

/-!
# The elimination step: a recurrence for a `v`-coefficient of a rational element

Let `Q G = A` in `E = K[v^{±1}]⟦x_s : s ∈ σ⟧` with `Q` a unit and `A`, `Q` supported in a box,
and fix a variable `y ∈ σ`.

* `ct_exists_operator` (Lipshitz's counting argument): for `N` large the
  `(N + 1)^{|σ| + 1 + |ι|}` series `x^t θ_y^b ∂_v^β G` (`t, b, β ≤ N`) all lie, after
  multiplication by `Q^{M + 1}`, `M = (|ι| + 1) N`, in a box with fewer than that many exponents;
  so they satisfy a non-trivial linear relation.
* `ct_core_relation` (the residue trick): reading that relation off at the `v`-exponent
  `-1 - β₀`, with `β₀` of minimal weight among the `β` that occur, only the terms with `β = β₀`
  survive, and they involve the coefficients `[v^{-1}] G` only.  The result is a non-trivial
  linear recurrence for `Φ(s) = [x^s v^{-1}] G` (`v^{-1} = ∏ v_i^{-1}`), with coefficients that are
  polynomials in `s_y` and with shifts `t ∈ [0, N]^σ`.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

section exponents

variable {σ : Type*} [Finite σ]

/-- The exponent `x^t` attached to a function `t : σ → Fin (N + 1)`. -/
def ctExp {N : ℕ} (t : σ → Fin (N + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦ (t x : ℕ)

/-- The values of `ctExp t`. -/
theorem ctExp_apply {N : ℕ} (t : σ → Fin (N + 1)) (x : σ) : ctExp t x = (t x : ℕ) :=
  rfl

end exponents

section monomial

variable {K ι σ : Type*} [CommRing K]

/-- Coefficients of a product with a monomial `x^t`. -/
theorem ctCoeff_monomial_mul (t : σ →₀ ℕ) (F : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.monomial t (1 : ctLaurent K ι) * F) s m =
      if t ≤ s then ctCoeff F (s - t) m else 0 := by
  classical
  rw [ctCoeff, MvPowerSeries.coeff_monomial_mul]
  by_cases h : t ≤ s
  · simp only [h, ↓reduceIte, one_mul, ctCoeff]
  · simp [h]

end monomial

/-- The counting inequality behind the pigeonhole argument: with
`N = (1 + (n + 1) d₀)^{σ₀} (2 (n + 1) (B₀ + 1) + 1)^n` the box of the numerators has fewer than
`(N + 1)^{σ₀ + 1 + n}` exponents. -/
theorem ct_count_lt (σ₀ n d₀ B₀ N : ℕ)
    (hN : N = (1 + (n + 1) * d₀) ^ σ₀ * (2 * (n + 1) * (B₀ + 1) + 1) ^ n) :
    (N + ((n + 1) * N + 1) * d₀ + 1) ^ σ₀ * (2 * (((n + 1) * N + 1) * (B₀ + 1)) + 1) ^ n <
      (N + 1) ^ σ₀ * ((N + 1) * (N + 1) ^ n) := by
  have h1 : N + ((n + 1) * N + 1) * d₀ + 1 ≤ (N + 1) * (1 + (n + 1) * d₀) := by
    nlinarith [Nat.zero_le (n * d₀), Nat.zero_le d₀]
  have h2 : 2 * (((n + 1) * N + 1) * (B₀ + 1)) + 1 ≤ (N + 1) * (2 * (n + 1) * (B₀ + 1) + 1) := by
    nlinarith [Nat.zero_le (n * B₀), Nat.zero_le B₀, Nat.zero_le n, Nat.zero_le N]
  calc (N + ((n + 1) * N + 1) * d₀ + 1) ^ σ₀ * (2 * (((n + 1) * N + 1) * (B₀ + 1)) + 1) ^ n
      ≤ ((N + 1) * (1 + (n + 1) * d₀)) ^ σ₀ * ((N + 1) * (2 * (n + 1) * (B₀ + 1) + 1)) ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
    _ = (N + 1) ^ σ₀ * (N * (N + 1) ^ n) := by
        rw [Nat.mul_pow, Nat.mul_pow, hN]
        ring
    _ < (N + 1) ^ σ₀ * ((N + 1) * (N + 1) ^ n) := by
        have hp : 0 < (N + 1) ^ σ₀ := pow_pos (Nat.succ_pos N) _
        have hq : 0 < (N + 1) ^ n := pow_pos (Nat.succ_pos N) _
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) hq) hp

section residue

variable {K ι σ : Type*} [CommRing K] [Fintype ι]

/-- **The residue trick, one term.** At the `v`-exponent `-1 - β₀` the series `θ_y^b ∂_v^β H`
contributes nothing unless `β = β₀`, as soon as `β` has weight at least that of `β₀`; and for
`β = β₀` it contributes a non-zero multiple of `s_y^b [x^s v^{-1}] H`. -/
theorem ct_residue_term (y : σ) (c : K) (b : ℕ) (β β₀ : ι → ℕ)
    (hmin : c ≠ 0 → ∑ i, β₀ i ≤ ∑ i, β i) (H : ctSeries K ι σ) (s : σ →₀ ℕ) :
    c * ctCoeff (ctOp y b β H) s (fun i ↦ -1 - (β₀ i : ℤ)) =
      if β = β₀ then c * (((s y : ℕ) : K) ^ b *
        ((ctWeight β₀ (fun i ↦ -1 - (β₀ i : ℤ)) : K) * ctCoeff H s (fun _ ↦ -1))) else 0 := by
  by_cases hβ : β = β₀
  · subst hβ
    have hsh : (fun i ↦ -1 - (β i : ℤ)) + ctShift β = fun _ ↦ -1 := by
      funext i
      simp [ctShift]
    simp only [↓reduceIte, ctCoeff_ctOp, hsh]
  · simp only [hβ, ↓reduceIte]
    by_cases hc : c = 0
    · rw [hc, zero_mul]
    · obtain ⟨i, hi⟩ : ∃ i, β₀ i < β i := by
        by_contra hcon
        push Not at hcon
        have hle : ∑ i, β i ≤ ∑ i, β₀ i := Finset.sum_le_sum fun i _ ↦ hcon i
        have heq : ∑ i, β i = ∑ i, β₀ i := le_antisymm hle (hmin hc)
        have := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hcon i).mp heq
        exact hβ (funext fun i ↦ this i (Finset.mem_univ i))
      rw [ctCoeff_ctOp, ctWeight_eq_zero hi]
      simp

end residue

section relation

variable {K ι σ : Type*} [Field K] [Fintype ι] [Fintype σ] [DecidableEq ι]
  [DecidableEq σ]

/-- **Lipshitz's counting argument.** If `Q G = A` with `Q` a unit and `A`, `Q` supported in a
box, then for some `N` the series `x^t θ_y^b ∂_v^β G` with `t ∈ [0, N]^σ`, `b ≤ N`,
`β ∈ [0, N]^ι` satisfy a non-trivial `K`-linear relation. -/
theorem ct_exists_operator (y : σ) {d₀ B₀ : ℕ} {A Q G : ctSeries K ι σ}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hQu : IsUnit Q) (hG : Q * G = A) :
    ∃ (N : ℕ) (g : (σ → Fin (N + 1)) × Fin (N + 1) × (ι → Fin (N + 1)) → K),
      (∃ idx, g idx ≠ 0) ∧
      ∑ idx, g idx • (MvPowerSeries.monomial (ctExp idx.1) (1 : ctLaurent K ι) *
        ctOp y (idx.2.1 : ℕ) (fun i ↦ (idx.2.2 i : ℕ)) G) = 0 := by
  classical
  set n := Fintype.card ι with hn
  set N := (1 + (n + 1) * d₀) ^ Fintype.card σ * (2 * (n + 1) * (B₀ + 1) + 1) ^ n with hN
  set M := (n + 1) * N with hM
  let X : (σ → Fin (N + 1)) × Fin (N + 1) × (ι → Fin (N + 1)) → ctSeries K ι σ := fun idx ↦
    MvPowerSeries.monomial (ctExp idx.1) (1 : ctLaurent K ι) *
      ctOp y (idx.2.1 : ℕ) (fun i ↦ (idx.2.2 i : ℕ)) G
  have hbox : ∀ idx, Q ^ (M + 1) * X idx ∈ ctBox (N + (M + 1) * d₀) ((M + 1) * (B₀ + 1)) := by
    intro idx
    set b : ℕ := (idx.2.1 : ℕ) with hb
    set β : ι → ℕ := fun i ↦ (idx.2.2 i : ℕ) with hβ
    have hbN : b ≤ N := Fin.is_le _
    have hβN : ∑ i, β i ≤ n * N := by
      calc ∑ i, β i ≤ ∑ _i : ι, N := Finset.sum_le_sum fun i _ ↦ Fin.is_le _
        _ = n * N := by simp [hn]
    have he : b + ∑ i, β i ≤ M := by
      rw [hM]
      nlinarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
    have hnum := ctBox_numerator y hA hQ hG b β
    have hprod := ctBox_monomial_mul (ctBox_mul (ctBox_pow hQ k) hnum) (ctExp idx.1)
      (N := N) fun x ↦ Fin.is_le _
    have heq : Q ^ (M + 1) * X idx = MvPowerSeries.monomial (ctExp idx.1) (1 : ctLaurent K ι) *
        (Q ^ k * (Q ^ (b + ∑ i, β i + 1) * ctOp y b β G)) := by
      rw [hk, show b + ∑ i, β i + k + 1 = k + (b + ∑ i, β i + 1) by ring, pow_add]
      simp only [X]
      ring
    rw [heq]
    refine ctBox_mono ?_ ?_ hprod
    · rw [hk]
      exact le_of_eq (by ring)
    · rw [hk]
      exact Nat.le.intro (k := k) (by ring)
  have hcard : (N + (M + 1) * d₀ + 1) ^ Fintype.card σ *
      (2 * ((M + 1) * (B₀ + 1)) + 1) ^ Fintype.card ι <
      Fintype.card ((σ → Fin (N + 1)) × Fin (N + 1) × (ι → Fin (N + 1))) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact ct_count_lt (Fintype.card σ) n d₀ B₀ N hN
  obtain ⟨g, hg, hrel⟩ := ctBox_exists_relation _ _ (fun idx ↦ Q ^ (M + 1) * X idx) hbox hcard
  refine ⟨N, g, hg, ?_⟩
  have h2 : Q ^ (M + 1) * ∑ idx, g idx • X idx = 0 := by
    rw [Finset.mul_sum, ← hrel]
    exact Finset.sum_congr rfl fun idx _ ↦ mul_smul_comm _ _ _
  exact ((hQu.pow (M + 1)).mul_right_eq_zero).mp h2

/-- **Core relation.** If `Q G = A` in `K[v^{±1}]⟦x⟧` with `Q` a unit and `A`, `Q` supported in
a box, then `Φ(s) = [x^s v^{-1}] G` (the coefficient at `v^{-1} = ∏ v_i^{-1}`) satisfies a
non-trivial linear recurrence
`∑_{t ∈ [0, N]^σ, t ≤ s} p_t((s - t)_y) Φ(s - t) = 0`, valid for all `s`, with coefficients
`p_t ∈ K[X]` not all zero. -/
theorem ct_core_relation [CharZero K] (y : σ) {d₀ B₀ : ℕ} {A Q G : ctSeries K ι σ}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hQu : IsUnit Q) (hG : Q * G = A) :
    ∃ (N : ℕ) (p : (σ → Fin (N + 1)) → K[X]), p ≠ 0 ∧ ∀ s : σ →₀ ℕ,
      ∑ t : σ → Fin (N + 1), (if ctExp t ≤ s then
        (p t).eval (((s - ctExp t) y : ℕ) : K) * ctCoeff G (s - ctExp t) (fun _ ↦ -1)
        else 0) = 0 := by
  classical
  obtain ⟨N, g, ⟨idx₁, hidx₁⟩, hrel⟩ := ct_exists_operator y hA hQ hQu hG
  obtain ⟨idx₀, hmem₀, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun idx ↦ g idx ≠ 0)
    (fun idx : (σ → Fin (N + 1)) × Fin (N + 1) × (ι → Fin (N + 1)) ↦ ∑ i, (idx.2.2 i : ℕ))
    ⟨idx₁, by simp [hidx₁]⟩
  have hg₀ : g idx₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
  set β₀ : ι → ℕ := fun i ↦ (idx₀.2.2 i : ℕ) with hβ₀
  have hW : (ctWeight β₀ (fun i ↦ -1 - (β₀ i : ℤ)) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (ctWeight_self_ne_zero β₀)
  refine ⟨N, fun t ↦ ∑ b : Fin (N + 1), Polynomial.C (g (t, b, idx₀.2.2)) *
    Polynomial.X ^ (b : ℕ), ?_, fun s ↦ ?_⟩
  · intro h0
    have h1 := congrArg (fun q : K[X] ↦ q.coeff (idx₀.2.1 : ℕ)) (congrFun h0 idx₀.1)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Pi.zero_apply, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single idx₀.2.1] at h1
    · simp only [↓reduceIte, mul_one] at h1
      exact hg₀ h1
    · intro b _ hb
      have : ¬ (idx₀.2.1 : ℕ) = (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hs := congrArg (fun R ↦ ctCoeff R s (fun i ↦ -1 - (β₀ i : ℤ))) hrel
    simp only [ctCoeff_sum, ctCoeff_smul, ctCoeff_zero, ctCoeff_monomial_mul] at hs
    have hterm : ∀ idx : (σ → Fin (N + 1)) × Fin (N + 1) × (ι → Fin (N + 1)),
        g idx * (if ctExp idx.1 ≤ s then
          ctCoeff (ctOp y (idx.2.1 : ℕ) (fun i ↦ (idx.2.2 i : ℕ)) G) (s - ctExp idx.1)
            (fun i ↦ -1 - (β₀ i : ℤ)) else 0) =
        if idx.2.2 = idx₀.2.2 then (if ctExp idx.1 ≤ s then
          g idx * ((((s - ctExp idx.1) y : ℕ) : K) ^ (idx.2.1 : ℕ) *
            ((ctWeight β₀ (fun i ↦ -1 - (β₀ i : ℤ)) : K) *
              ctCoeff G (s - ctExp idx.1) (fun _ ↦ -1))) else 0) else 0 := by
      intro idx
      by_cases hts : ctExp idx.1 ≤ s
      · simp only [hts, ↓reduceIte]
        rw [ct_residue_term y (g idx) _ _ β₀ (fun hc ↦ hmin idx (by simp [hc]))]
        have hiff : (fun i ↦ (idx.2.2 i : ℕ)) = β₀ ↔ idx.2.2 = idx₀.2.2 := by
          constructor
          · intro h
            funext i
            exact Fin.ext (congrFun h i)
          · intro h
            rw [h]
        simp only [hiff]
      · simp [hts]
    rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx, Fintype.sum_prod_type] at hs
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    refine mul_right_cancel₀ hW ?_
    rw [zero_mul, Finset.sum_mul]
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hts : ctExp t ≤ s
    · simp only [hts, ↓reduceIte, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    · simp [hts]

end relation

end Ising3D
