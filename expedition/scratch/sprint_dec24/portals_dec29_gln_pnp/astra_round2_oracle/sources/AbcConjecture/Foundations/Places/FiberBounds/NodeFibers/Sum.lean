module

public import AbcConjecture.Foundations.Places.FiberBounds.NodeFibers.Level
import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Jets
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace NodeFibers
open HCone Arith HarderNarasimhan
variable {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k) {p : ℤ × ℤ}

theorem D_fib_eq (hp : IsCoprime p.1 p.2) :
    d.D (E.hn.fib (qq p)) = ∑ j ∈ Finset.range (2 * E.RR), -d.deg ((E.hn.fib (qq p)).step (E.RR - j)) := by
  have ne := cast_ne_zero ℚ hp
  have sum := d.Dnu_eq_sum (Twist.triv A) (fin_h_fib E.toData E.fin ne) (E.intLab_fib ne)
  simp only [d.Dnu_triv, d.degTw_triv] at sum
  rw [Finset.sum_neg_distrib, ← SectionHeight.sum_levels _ fun a => d.deg ((E.hn.fib (qq p)).step a)]
  exact sum

theorem dist_sq_le (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : Red E P) :
    dist (A.reduceFiltration P (E.hn.fib (qq p))) (E'.1.hn.fib (p.1, p.2)) ^ 2 ≤ 4 * E.RR * ∑ j ∈ Finset.range (2 * E.RR),
      ValLat.d1 (A.red P ((E.hn.fib (qq p)).step (E.RR - j))) ((E'.1.hn.fib (p.1, p.2)).step (E.RR - j)) := by
  have ne : qq p ≠ 0 := cast_ne_zero ℚ hp
  have ne' := cast_ne_zero (Kbar P) hp
  have hx : Mesh (A.reduceFiltration P (E.hn.fib (qq p))) 1 E.RR := mesh_reduceFiltration P (mesh_iff_intLab.2 (E.intLab_fib ne))
  have hy : Mesh (E'.1.hn.fib (p.1, p.2)) 1 E.RR := mesh_iff_intLab.2 (totalRange_reduction E E' ▸ E'.1.intLab_fib ne')
  have mean : (A.reduceFiltration P (E.hn.fib (qq p))).mean = (E'.1.hn.fib (p.1, p.2)).mean := by
    simp only [E.mean_fib ne, E'.1.mean_fib ne', E'.2.2.1, reduceFil_mean]
  have law := (Fil.dist_sq_le_of_within hx.within hy.within).1
  rw [Fil.integral_abs_sub_of_mean_eq mean, integral_of_mesh one_pos (r := E.RR) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => ValLat.rel_of_le (by rw [hy.within.low a (mul_one (E.RR : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => ValLat.rel_of_le (by rw [hx.2.2 a (mul_one (E.RR : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [SectionHeight.sum_levels _ fun a =>
    ValLat.rel ((A.reduceFiltration P (E.hn.fib (qq p))).step a) ((E'.1.hn.fib (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact ValLat.rel_le_d1 _ _

theorem level_le {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.RR * level d E C₀ p) ≤ d.nodeBound C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  have hh := ht_nonneg p
  have hL : 0 ≤ Real.log (2 * E.H * (E.RR + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.RR + 1))
  rw [Degree.nodeBound, level, base]
  rcases Nat.eq_zero_or_pos E.RR with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (SectionHeight.one_le_H E hR)
  have hR' : (1 : ℝ) ≤ E.RR := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.RR) ≤ Real.log (2 * E.H * (E.RR + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have log₀ : 0 ≤ Real.log (2 * E.H * E.RR) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.RR) = L₀, Real.log (2 * E.H * (E.RR + 1)) = L,
    ht p = h at *
  generalize (E.RR : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem node_bounds {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.GamRedLaw C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.hn.fib (qq p)) ≤ d.nodeBound C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeBound C E p) ∧
      ∀ P (E' : Data (A.res P).M k), E.IsRed P E' →
        dist (A.reduceFiltration P (E.hn.fib (qq p))) (E'.hn.fib (p.1, p.2)) ^ 2 ≤ 4 * E.RR * err P := by
  choose! ε track using fun j (hj : j ∈ Finset.range (2 * E.RR)) => track_step d E gam hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.RR), f j ≤ level d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.RR), f j ≤ d.nodeBound C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [level_le d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.RR), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (track j hj).nonneg P), fun s => ?_,
    fun P E' h => (dist_sq_le E hp ⟨E', h⟩).trans ?_⟩
  · have twice := total fun j hj => (track j hj).neg_deg_le
    rw [← D_fib_eq d E hp] at twice
    linarith [d.D_nonneg (fin_h_fib E.toData E.fin (show qq p ≠ 0 from cast_ne_zero ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (track j hj).sum_le s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (track j hj).near P ⟨E', h⟩

end NodeFibers
end AbcFoundations
