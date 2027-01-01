import Ising.PaperII.Results.CriticalPhenomena.MomentEdge
import Ising.PaperII.Results.CriticalPhenomena.ThreeTermFormula
import Ising.PaperII.Results.CriticalPhenomena.TemperatureAndHeatBounds

/-!
# Paper II, revision 6a8987da: section 8, part E

Theorems: critical_continued_fraction, alpha_continued_fraction.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- If infinitely many new values remain, or more than `k`, then `k` is below the cardinality in
the form used by `Nat.nth`. -/
theorem chR6aE_aux_lt_card (c : ℕ → ℝ) (n₀ k : ℕ)
    (h : (newValueIdx c n₀).Infinite ∨ k < (newValueIdx c n₀).ncard) :
    ∀ hf : (Set.ofPred (· ∈ newValueIdx c n₀)).Finite, k < hf.toFinset.card := by
  intro hf
  rcases h with h | h
  · exact absurd hf h
  · have := Set.ncard_eq_toFinset_card (newValueIdx c n₀) hf
    omega

/-- Consecutive remaining terms are distinct: `C_{k+1} ≠ C_k`. -/
theorem chR6aE_aux_dedup_ne (c : ℕ → ℝ) (n₀ k : ℕ)
    (h : (newValueIdx c n₀).Infinite ∨ k + 1 < (newValueIdx c n₀).ncard) :
    dedupTerm c n₀ (k + 1) ≠ dedupTerm c n₀ k := by
  have hc := chR6aE_aux_lt_card c n₀ (k + 1) h
  unfold dedupTerm
  set p : ℕ → Prop := (· ∈ newValueIdx c n₀) with hp
  have hb : p (Nat.nth p (k + 1)) := Nat.nth_mem _ hc
  have ha : p (Nat.nth p k) := Nat.nth_mem _ (fun hf ↦ (Nat.lt_succ_self k).trans (hc hf))
  have hab : Nat.nth p k < Nat.nth p (k + 1) := Nat.nth_lt_nth' (Nat.lt_succ_self k) hc
  have hn0 : n₀ ≤ Nat.nth p k := ha.1
  have hconst : ∀ j, Nat.nth p k + j < Nat.nth p (k + 1) →
      c (Nat.nth p k + j) = c (Nat.nth p k) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hnot : ¬ p (Nat.nth p k + (j + 1)) := fun hq ↦ by
        have := Nat.le_nth_of_lt_nth_succ hj hq
        omega
      have hnot' : ¬ (n₀ ≤ Nat.nth p k + (j + 1) ∧ (Nat.nth p k + (j + 1) = n₀ ∨
          c (Nat.nth p k + (j + 1)) ≠ c (Nat.nth p k + (j + 1) - 1))) := hnot
      push Not at hnot'
      rw [(hnot' (by omega)).2, show Nat.nth p k + (j + 1) - 1 = Nat.nth p k + j by omega]
      exact ih (by omega)
  intro heq
  rcases hb.2 with hb2 | hb2
  · omega
  · apply hb2
    have := hconst (Nat.nth p (k + 1) - 1 - Nat.nth p k) (by omega)
    rw [show Nat.nth p k + (Nat.nth p (k + 1) - 1 - Nat.nth p k) = Nat.nth p (k + 1) - 1 by
      omega] at this
    rw [heq, this]

/-- The `k`-th coefficient of `eulerCoeffs` is `eulerRatio c n₀ k` while it is defined. -/
theorem chR6aE_aux_coeff_get (c : ℕ → ℝ) (n₀ k : ℕ)
    (h : (newValueIdx c n₀).Infinite ∨ k + 1 < (newValueIdx c n₀).ncard) :
    (eulerCoeffs c n₀).get? k = some (eulerRatio c n₀ k) := by
  simp only [eulerCoeffs, Stream'.Seq.get?]
  exact ite_eq_left h

/-- The `k`-th coefficient stream terminates once `k + 1` reaches the number of remaining
terms. -/
theorem chR6aE_aux_coeff_none (c : ℕ → ℝ) (n₀ k : ℕ)
    (h : ¬ ((newValueIdx c n₀).Infinite ∨ k + 1 < (newValueIdx c n₀).ncard)) :
    (eulerCoeffs c n₀).get? k = none := by
  simp only [eulerCoeffs, Stream'.Seq.get?]
  exact ite_eq_right h

/-- The partial products of the Euler coefficients are the differences `C_{i+1} - C_i`. -/
theorem chR6aE_aux_prod (c : ℕ → ℝ) (n₀ k : ℕ)
    (h : (newValueIdx c n₀).Infinite ∨ k < (newValueIdx c n₀).ncard) :
    ∀ i < k, ∏ j ∈ Finset.range (i + 1), ((eulerCoeffs c n₀).get? j).getD 0 =
      dedupTerm c n₀ (i + 1) - dedupTerm c n₀ i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [Finset.prod_range_one, chR6aE_aux_coeff_get c n₀ 0 (h.imp_right fun h' ↦ by omega)]
    simp [eulerRatio]
  | succ i ih =>
    intro hi
    rw [Finset.prod_range_succ, ih (by omega),
      chR6aE_aux_coeff_get c n₀ (i + 1) (h.imp_right fun h' ↦ by omega)]
    have hne := chR6aE_aux_dedup_ne c n₀ i (h.imp_right fun h' ↦ by omega)
    have hne' : dedupTerm c n₀ (i + 1) - dedupTerm c n₀ i ≠ 0 := sub_ne_zero.mpr hne
    simp only [eulerRatio, Option.getD_some, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    field_simp

/-- Euler's transformation: the `k`-th convergent is the `k`-th remaining term. -/
theorem chR6aE_aux_convs (c : ℕ → ℝ) (n₀ k : ℕ)
    (h : (newValueIdx c n₀).Infinite ∨ k < (newValueIdx c n₀).ncard) :
    (eulerCF c n₀).convs k = dedupTerm c n₀ k := by
  rw [eulerCF, GenContFract.convs_euler,
    Finset.sum_congr rfl fun i hi ↦ chR6aE_aux_prod c n₀ k h i (Finset.mem_range.mp hi),
    Finset.sum_range_sub]
  ring

/-- If `n` is past the last remaining index (finitely many remain), `c n` equals the last
remaining term. -/
theorem chR6aE_aux_const_tail (c : ℕ → ℝ) (n₀ : ℕ) (hfin : (newValueIdx c n₀).Finite) :
    ∀ j, c (Nat.nth (· ∈ newValueIdx c n₀) ((newValueIdx c n₀).ncard - 1) + j) =
      dedupTerm c n₀ ((newValueIdx c n₀).ncard - 1) := by
  set p : ℕ → Prop := (· ∈ newValueIdx c n₀) with hp
  set m := (newValueIdx c n₀).ncard - 1 with hm
  have hpos : 0 < (newValueIdx c n₀).ncard :=
    (Set.ncard_pos hfin).mpr ⟨n₀, le_refl _, Or.inl rfl⟩
  have hcard := Set.ncard_eq_toFinset_card (newValueIdx c n₀) hfin
  have hmem : p (Nat.nth p m) :=
    Nat.nth_mem_of_lt_card (p := p) hfin (by rw [← hcard]; omega)
  have hn0 : n₀ ≤ Nat.nth p m := hmem.1
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hnot : ¬ p (Nat.nth p m + (j + 1)) := fun hq ↦ by
      obtain ⟨i, hi, hie⟩ := Nat.exists_lt_card_finite_nth_eq (p := p) hfin hq
      have := Nat.nth_le_nth_of_lt_card (p := p) hfin (show i ≤ m by
        have : i < (newValueIdx c n₀).ncard := by rw [hcard]; exact hi
        omega) (by rw [← hcard]; omega)
      omega
    have hnot' : ¬ (n₀ ≤ Nat.nth p m + (j + 1) ∧ (Nat.nth p m + (j + 1) = n₀ ∨
        c (Nat.nth p m + (j + 1)) ≠ c (Nat.nth p m + (j + 1) - 1))) := hnot
    push Not at hnot'
    rw [(hnot' (by omega)).2, show Nat.nth p m + (j + 1) - 1 = Nat.nth p m + j by omega]
    exact ih

/-- If `c → L`, the convergents of the Euler fraction of `(c n)_{n ≥ n₀}` tend to `L`. -/
theorem chR6aE_aux_tendsto (c : ℕ → ℝ) (n₀ : ℕ) (L : ℝ) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto (eulerCF c n₀).convs atTop (𝓝 L) := by
  by_cases hinf : (newValueIdx c n₀).Infinite
  · have hfun : (eulerCF c n₀).convs = fun k ↦ c (Nat.nth (· ∈ newValueIdx c n₀) k) :=
      funext fun k ↦ chR6aE_aux_convs c n₀ k (Or.inl hinf)
    rw [hfun]
    exact hc.comp (Nat.nth_strictMono hinf).tendsto_atTop
  · have hfin : (newValueIdx c n₀).Finite := Set.not_infinite.mp hinf
    have hpos : 0 < (newValueIdx c n₀).ncard :=
      (Set.ncard_pos hfin).mpr ⟨n₀, le_refl _, Or.inl rfl⟩
    set m := (newValueIdx c n₀).ncard - 1 with hm
    have hconv : (eulerCF c n₀).convs m = dedupTerm c n₀ m :=
      chR6aE_aux_convs c n₀ m (Or.inr (by omega))
    have hterm : (eulerCF c n₀).TerminatedAt m := by
      rw [eulerCF, GenContFract.terminatedAt_euler]
      exact chR6aE_aux_coeff_none c n₀ m (by rintro (h | h) <;> [exact hinf h; omega])
    have hL : L = dedupTerm c n₀ m := by
      refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
      refine eventually_atTop.mpr ⟨Nat.nth (· ∈ newValueIdx c n₀) m, fun n hn ↦ ?_⟩
      have := chR6aE_aux_const_tail c n₀ hfin (n - Nat.nth (· ∈ newValueIdx c n₀) m)
      rw [Nat.add_sub_cancel' hn] at this
      exact this.symm
    rw [hL]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
    rw [GenContFract.convs_stable_of_terminated hk hterm, hconv]

/-- **C107 (eq:critical-continued-fraction, 08:248-262).** (i) Euler's transformation: for any
real sequence, after the consecutive repetitions of `(c n)_{n ≥ n₀}` are omitted, the `k`-th
convergent of `C₀ + d₁/(1 - r₂/(1 + r₂ - ⋯))` is `C_k` with denominator `1`, for every `k` up to
the last remaining term (and the fraction is constant from there on: it terminates); hence its
value is `lim c` whenever `c` converges. (ii) For `L = k_B T_c/J` with `c_n = 4/log(1/ŷ_n)`: for
large `n` these are upper bounds (`0 < ŷ_n < 1`), and the fraction of `(c_n)_{n ≥ n₀}` has value
`1/K_c` for every starting index `n₀`. (`L = α` is C108.) -/
theorem critical_continued_fraction :
    (∀ (c : ℕ → ℝ) (n₀ k : ℕ), ((newValueIdx c n₀).Infinite ∨ k < (newValueIdx c n₀).ncard) →
      (eulerCF c n₀).convs k = dedupTerm c n₀ k ∧ (eulerCF c n₀).dens k = 1) ∧
    (∀ (c : ℕ → ℝ) (n₀ : ℕ) (L : ℝ), Tendsto c atTop (𝓝 L) →
      Tendsto (eulerCF c n₀).convs atTop (𝓝 L)) ∧
    (∀ᶠ n : ℕ in atTop, 0 < critRowY n ∧ critRowY n < 1 ∧
      1 / critCoupling ≤ 4 / Real.log (1 / critRowY n)) ∧
    ∀ n₀ : ℕ, Tendsto (eulerCF (fun n ↦ 4 / Real.log (1 / critRowY n)) n₀).convs atTop
      (𝓝 (1 / critCoupling)) := by
  have hK : 0 < critCoupling := chCr_aux_critCoupling_eq ▸ Ising3D.criticalCoupling_pos
  obtain ⟨-, -, hle, -, hlim, -⟩ := critical_row
  have hyc0 : 0 < Real.exp (-4 * critCoupling) := Real.exp_pos _
  have hyc1 : Real.exp (-4 * critCoupling) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlogc : Real.log (1 / Real.exp (-4 * critCoupling)) = 4 * critCoupling := by
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  refine ⟨fun c n₀ k h ↦ ⟨chR6aE_aux_convs c n₀ k h,
    GenContFract.IsEuler.dens_eq_one GenContFract.isEuler_euler⟩,
    chR6aE_aux_tendsto, ?_, fun n₀ ↦ chR6aE_aux_tendsto _ n₀ _ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hyc1)] with n hn hn1
    have h0 : 0 < critRowY n := hyc0.trans_le (hle n hn)
    refine ⟨h0, hn1, ?_⟩
    have hlog : 0 < Real.log (1 / critRowY n) := by
      rw [one_div, Real.log_inv, neg_pos]
      exact Real.log_neg h0 hn1
    have hlog' : Real.log (1 / critRowY n) ≤ 4 * critCoupling := by
      rw [← hlogc]
      exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hyc0 (hle n hn))
    rw [div_le_div_iff₀ hK hlog]
    linarith
  · have hl : Tendsto (fun n ↦ Real.log (1 / critRowY n)) atTop (𝓝 (4 * critCoupling)) := by
      rw [← hlogc]
      simp only [one_div]
      exact (hlim.inv₀ hyc0.ne').log (inv_ne_zero hyc0.ne')
    convert tendsto_const_nhds.div hl (by positivity) using 2
    field_simp

/-- **C108 (eq:critical-continued-fraction for `L = α`; conditional on eq:heat-singularity).**
Under the hypotheses of C106, the fraction built from `(A_n)_{n ≥ n₀}` has value `α`, for every
starting index `n₀`. -/
theorem alpha_continued_fraction (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∀ n₀ : ℕ, Tendsto (eulerCF (heatThree heatB) n₀).convs atTop (𝓝 α) := fun n₀ ↦
  chR6aE_aux_tendsto _ n₀ _ (heat_three_terms A α hA hα hsing).2.2

end IsingGalois
