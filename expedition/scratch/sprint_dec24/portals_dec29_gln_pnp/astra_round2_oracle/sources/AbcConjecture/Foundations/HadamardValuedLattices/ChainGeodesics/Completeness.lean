module

public import AbcConjecture.Foundations.Preliminaries.Chains.Lattice
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Analysis

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations.ChainGeodesics
open Chain ShiftLat ValLat
variable {L : Type*} [Lattice L] [ShiftLat L]

theorem d1_shift (s : ℝ) (a b : L) : d1 (ShiftLat.shift s a) (ShiftLat.shift s b) = d1 a b := by
  rw [d1_eq, d1_eq, rel_shift, rel_shift]

theorem abs_rel_sub_le (a a' b b' : L) : |rel a b - rel a' b'| ≤ d1 a a' + d1 b b' := by
  have h₁ := rel_triangle a a' b
  have h₂ := rel_triangle a' b' b
  have h₃ := rel_triangle a' a b'
  have h₄ := rel_triangle a b b'
  rw [d1_eq, d1_eq, abs_le]
  constructor <;> linarith [rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

private theorem fatou_rel {A : ℕ → Chain L} {a : L} (lim : Tendsto (fun n => d1 (A n).pt a) atTop (𝓝 0))
    (H : Chain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ShiftLat.shift r a) + rel a (ShiftLat.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ShiftLat.shift r a) + rel a (ShiftLat.shift r H.pt)) ≤ c / 2 := by
  refine fatou_real (f := fun n r => ell H (A n) r + ell (A n) H r)
    (fun n => (integrableOn_ell ..).add (integrableOn_ell ..))
    (fun n r => add_nonneg (ell_nonneg ..) (ell_nonneg ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [dist_sq] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, ell, d1_self, zero_add, d1_shift] using
      abs_rel_sub_le H.pt H.pt (ShiftLat.shift r (A n).pt) (ShiftLat.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, ell, d1_self, add_zero] using
      abs_rel_sub_le (A n).pt a (ShiftLat.shift r H.pt) (ShiftLat.shift r H.pt)

theorem dist_sq_le_of_tendsto {A : ℕ → Chain L} {B : Chain L} (lim : Tendsto (fun n => d1 (A n).pt B.pt) atTop (𝓝 0))
    (H : Chain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (fatou_rel lim H hc).2
  rw [dist_sq]
  simp only [ell]
  linarith

theorem exists_chain_of_tendsto {A : ℕ → Chain L} {a : L} (lim : Tendsto (fun n => d1 (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : Chain L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ ShiftLat.shift s a := fun s hs =>
    le_of_tendsto_d1 (b := fun n => ShiftLat.shift s (A n).pt) lim (by simpa only [d1_shift] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (fatou_rel lim o hc).1
  exact ⟨⟨a, chain, integrableOn_rel_of_le _ base_chain int fun r => le_add_of_nonneg_left (rel_nonneg ..),
    integrableOn_rel_of_le _ chain int fun r => le_add_of_nonneg_right (rel_nonneg ..)⟩, rfl⟩

theorem completeSpace : CompleteSpace (Chain L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have cauchy := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := exists_lim (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := cauchy (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (d1_le ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := exists_chain_of_tendsto lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := cauchy (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := dist_sq_le_of_tendsto lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end AbcFoundations.ChainGeodesics
