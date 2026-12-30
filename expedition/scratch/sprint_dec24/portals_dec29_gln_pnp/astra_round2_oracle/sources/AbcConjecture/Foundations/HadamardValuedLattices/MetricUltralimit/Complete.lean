module

public import AbcConjecture.Foundations.HadamardValuedLattices.MetricUltralimit.Basic

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.MetricUltralimit
open MetricUltralimit₂ Hadamard
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}

theorem exists_near_of_geometric {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (c : ℝ) (z : ℕ → Z)
    (h : ∀ n, |c| * dist (z n) (z (n + 1)) ≤ 1 / 2 ^ n) : ∃ y, ∀ n, |c| * dist (z n) y ≤ 2 / 2 ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨z 0, fun n => by rw [abs_zero, zero_mul]; positivity⟩
  have hpos : 0 < |c| := abs_pos.2 hc
  have hstep : ∀ n, dist (z n) (z (n + 1)) ≤ 2 / |c| / 2 / 2 ^ n := fun n =>
    ((le_div_iff₀' hpos).2 (h n)).trans_eq (by field_simp)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hstep)
  refine ⟨y, fun n => (le_div_iff₀' hpos).1 ?_⟩
  exact (dist_le_of_le_geometric_two_of_tendsto hstep hy n).trans_eq (by field_simp)

theorem exists_diagonal [∀ i, CompleteSpace (X i)] (u : ℕ → ∀ i, X i)
    (hu : ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (u (n + 1) i) ≤ 1 / 2 ^ n) :
    ∃ y : ∀ i, X i, ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (y i) ≤ 2 / 2 ^ n := by
  obtain ⟨m, hm, hstep⟩ := exists_diag_top 𝒰 _ hu
  have hcut : ∀ i (n : ℕ), n ≤ m i → (min (n : ℕ∞) (m i)).toNat = n := fun i n hn => by
    rw [min_eq_left hn, ENat.toNat_natCast]
  have hnear : ∀ i, ∃ y, ∀ n : ℕ, |s i| * dist (u (min (n : ℕ∞) (m i)).toNat i) y ≤ 2 / 2 ^ n := fun i => by
    refine exists_near_of_geometric (s i) (fun n : ℕ => u (min (n : ℕ∞) (m i)).toNat i) fun n => ?_
    rcases lt_or_ge (n : ℕ∞) (m i) with hn | hn
    · rw [hcut i n hn.le, hcut i (n + 1) (Order.add_one_le_of_lt hn)]
      exact hstep i n hn
    · rw [min_eq_right hn, min_eq_right (hn.trans (Nat.cast_le.2 n.le_succ)), dist_self, mul_zero]
      positivity
  choose y hy using hnear
  exact ⟨y, fun n => (hm n).mono fun i hi => by simpa only [hcut i n hi] using hy i n⟩

theorem completeSpace_metricUltralimit [∀ i, CompleteSpace (X i)] : CompleteSpace (MetricUltralimit₂ 𝒰 X o s) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / 2 ^ n) (fun n => by positivity)
    fun p hp => ?_
  choose u hu using fun n => SeparationQuotient.surjective_mk (p n)
  obtain rfl : p = fun n => mk (u n) := funext fun n => (hu n).symm
  obtain ⟨y, hy⟩ := exists_diagonal (s := s) (fun n => (u n).val) fun n =>
    (tendsto_dist (u n) (u (n + 1))).eventually_le_const (hp n n (n + 1) le_rfl n.le_succ)
  let q : PreULim 𝒰 X o s := ⟨y, bdd_of_near (u 0) ((hy 0).mono fun i hi => by rwa [dist_comm])⟩
  refine ⟨mk q, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => le_of_tendsto (tendsto_dist (u n) q) (hy n)) ?_)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

end AbcFoundations.MetricUltralimit
