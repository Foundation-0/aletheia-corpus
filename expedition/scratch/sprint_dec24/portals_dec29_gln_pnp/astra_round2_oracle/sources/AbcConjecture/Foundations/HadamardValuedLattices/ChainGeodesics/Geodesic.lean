module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainMetric
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Analysis
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Completeness
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Staircases

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations.ChainGeodesics
open Chain ShiftLat ValLat
variable {L : Type*} [Lattice L] [ShiftLat L]

private theorem tendsto_d1_of_isLUB {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => d1 (J n) M) atTop (𝓝 0) := by
  have joins : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => rel_nonneg ..) (fun _ => rel_sup_left_le ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', lub', val'⟩ := exists_isLUB supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact val_mono (lub.1 hx)⟩
  obtain rfl := lub.unique lub'
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (d1_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, near, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(joins hx).eventually_lt_const (half_pos hε)] with n hn
  rw [d1_of_le (le n)]
  linarith [val_sub_val x (J n), rel_nonneg (J n) x]

variable (F G : Chain L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem exists_join : ∃ M : Chain L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.sup G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.shift_mono (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shift_zero] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.shift_mono (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shift_zero] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := exists_isLUB (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.sup G).pt, by rintro _ ⟨x, hx, rfl⟩; exact val_mono (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := fin_of_between (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftLat.shift r).monotone (lub.1 (mem_range_self s)))

private theorem of_isLUB {M : Chain L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : Chain L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have big : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos mesh start stop sum using fun n : ℕ =>
    exists_grid (continuous_dist_term_sq F G H τ) (continuous_staircase_pot F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => d1 (stair F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_d1_of_isLUB (range_nonempty _) hM (fun n => stair_le F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [big.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n far one
    obtain ⟨j, hj, near⟩ := exists_near_grid (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (rel_anti_right _ (term_le_stair F G τ _ _ hj)).trans ((rel_term_le F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (near.trans (mesh n)) rank_nonneg
  have bound := ((tendsto_bound F G H τ).comp big).add small
  refine le_of_forall_pos_le_add fun ε hε => dist_sq_le_of_tendsto lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (dist_stair_sq_le F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem exists_chain_cn_inequality : ∃ M : Chain L,
    IsLUB (range fun s => ShiftLat.shift (τ * s) F.pt ⊓ ShiftLat.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (exists_join F G hτ).imp fun _ hM => ⟨hM, of_isLUB F G hτ hM⟩

end AbcFoundations.ChainGeodesics
