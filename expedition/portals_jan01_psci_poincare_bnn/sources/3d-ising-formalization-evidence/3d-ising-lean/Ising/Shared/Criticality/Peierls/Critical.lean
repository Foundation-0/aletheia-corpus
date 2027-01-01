import Ising.Shared.Criticality.Peierls.Bound
import Ising.Shared.Criticality.Susceptibility.Critical
import Ising.Shared.Criticality.Susceptibility.GermMain

/-!
# Peierls argument, part 5: the critical coupling is finite and positive

For `β ≥ 5` the infinite-volume free two-point function is at least `1/2` at every site of the
coordinate axis `e₀` (`peierls_twoPoint_ge_half`), so it is not summable
(`not_summable_twoPoint_of_large`). Hence the set of couplings of finite susceptibility is bounded
above (`bddAbove_summable_twoPoint`), its supremum `criticalCoupling` is a genuine supremum, and
`0 < criticalCoupling ≤ 5` (`criticalCoupling_pos`, `criticalCoupling_le`). In particular the
susceptibility is infinite at the critical coupling, unconditionally
(`peierls_not_summable_twoPoint_criticalCoupling`).
-/

open Filter Topology

namespace Ising3D

/-- **Long-range order on an axis.** For `β ≥ 5` the two-point function is at least `1/2` at
every site `k e₀` of the first coordinate axis. -/
theorem peierls_twoPoint_ge_half {β : ℝ} (hβ : 5 ≤ β) (k : ℕ) :
    1 / 2 ≤ twoPoint β (k • unitVec 0) := by
  have hβ0 : 0 ≤ β := by linarith
  have ht := tendsto_twoPoint_of_sandwich β hβ0 (k • unitVec 0) (fun n ↦ cube n) 0
    (fun _ ↦ subset_rfl) (fun _ ↦ subset_rfl)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact peierls_gibbs_ge_half hn hβ

/-- **Infinite susceptibility at low temperature.** For `β ≥ 5` the two-point function is not
summable. -/
theorem not_summable_twoPoint_of_large {β : ℝ} (hβ : 5 ≤ β) : ¬ Summable (twoPoint β) := by
  intro h
  have hinj : Function.Injective fun k : ℕ ↦ (k • unitVec 0 : Site) := by
    intro a b hab
    have h0 := congrFun hab 0
    simpa [unitVec] using h0
  have h0 : Tendsto (fun k : ℕ ↦ twoPoint β (k • unitVec 0)) atTop (𝓝 0) :=
    (h.comp_injective hinj).tendsto_atTop_zero
  have hle : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto h0 (Eventually.of_forall fun k ↦ peierls_twoPoint_ge_half hβ k)
  linarith

/-- A coupling of finite susceptibility is at most `5`. -/
theorem peierls_le_five_of_summable {β : ℝ} (h : Summable (twoPoint β)) : β ≤ 5 := by
  by_contra hβ
  push Not at hβ
  exact not_summable_twoPoint_of_large hβ.le h

/-- **The couplings of finite susceptibility are bounded above**, so `criticalCoupling` is a
genuine supremum (not the junk value of `sSup` on an unbounded set). -/
theorem bddAbove_summable_twoPoint : BddAbove {β : ℝ | 0 ≤ β ∧ Summable (twoPoint β)} :=
  ⟨5, fun _ hβ ↦ peierls_le_five_of_summable hβ.2⟩

/-- **The critical coupling is at most `5`.** -/
theorem criticalCoupling_le : criticalCoupling ≤ 5 :=
  csSup_le ⟨0, le_rfl, summable_twoPoint_zero⟩ fun _ hβ ↦ peierls_le_five_of_summable hβ.2

/-- Every coupling `artanh v` with `0 ≤ v < 1/10` is at most the critical coupling. -/
theorem peierls_artanh_le_criticalCoupling {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1 / 10) :
    Real.artanh v ≤ criticalCoupling :=
  le_csSup bddAbove_summable_twoPoint
    ⟨Real.artanh_nonneg h0, suscGerm_summable_twoPoint_artanh h0 h1⟩

/-- **The critical coupling is positive.** -/
theorem criticalCoupling_pos : 0 < criticalCoupling :=
  (Real.artanh_pos ⟨by norm_num, by norm_num⟩ : 0 < Real.artanh (1 / 20)).trans_le
    (peierls_artanh_le_criticalCoupling (by norm_num) (by norm_num))

/-- **The susceptibility is infinite at the critical coupling**, unconditionally. -/
theorem peierls_not_summable_twoPoint_criticalCoupling :
    ¬ Summable (twoPoint criticalCoupling) :=
  not_summable_twoPoint_criticalCoupling criticalCoupling_pos

end Ising3D
