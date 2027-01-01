import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Trials with a fixed background and later removals

Section 5 of the Gaussian perturbation paper. These implications cover
weighted exceptional sets, the count after arbitrary removals and the
second moment estimate on a finite probability space. The trace and
variance bounds are inputs. The PDE and Gaussian construction are separate.
-/

noncomputable section
namespace GaussianProbes
open Filter Topology
open scoped BigOperators
variable {ι : Type*}

def rejected (s : Finset ι) (d : ι → ℝ) (a : ℝ) :=
  s.filter (fun i => a < d i)

theorem mark (s : Finset ι) (d : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    ((rejected s d a).card : ℝ) * a^2 ≤ ∑ i ∈ s, (d i)^2 := by
  have h : ∀ i ∈ rejected s d a, a^2 ≤ (d i)^2 := by
    intro i hi
    have ht := (Finset.mem_filter.mp hi).2
    exact pow_le_pow_left₀ ha ht.le _
  have t := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at t
  exact t.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => sq_nonneg _))

/-- One failed level costs a fixed fraction of its weight. -/
theorem pay (s : Finset ι) (d : ι → ℝ) (a r w : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (floor : w ≤ 2*r*s.card) (loss : s.card ≤ 2*(rejected s d a).card) :
    w*a^2 ≤ 4 * (r * ∑ i ∈ s, (d i)^2) := by
  have h : (s.card : ℝ) ≤ 2 * (rejected s d a).card := by exact_mod_cast loss
  have h' := (mul_le_mul_of_nonneg_right h (sq_nonneg a))
  have h'' : (s.card:ℝ)*a^2 ≤ 2*(∑ i ∈ s, (d i)^2) := by
    linarith only [h', mark s d a ha]
  linarith only [mul_le_mul_of_nonneg_right floor (sq_nonneg a),
    mul_le_mul_of_nonneg_left h'' hr]

def lossWeight (s : Finset ι) (d : ι → ℝ) (a w : ℝ) : ℝ :=
  if s.card ≤ 2*(rejected s d a).card then w else 0

/-- Centers, weights and costs can all vary with the level. -/
theorem exceptional (s : ℕ → Finset ι) (d : ℕ → ι → ℝ) (a : ℝ) (r w : ℕ → ℝ)
    (ha : 0 < a) (hr : ∀ j, 0 ≤ r j) (hw : ∀ j, 0 ≤ w j)
    (floor : ∀ j, w j ≤ 2*r j*(s j).card)
    (total : Summable fun j => r j * ∑ i ∈ s j, (d j i)^2) :
    Summable fun j => lossWeight (s j) (d j) a (w j) := by
  have pos : 0 < a^2 := by positivity
  refine Summable.of_nonneg_of_le ?_ ?_ ((total.mul_left 4).div_const (a^2))
  · intro j
    unfold lossWeight
    split
    · exact hw j
    · exact le_rfl
  · intro j
    apply (le_div_iff₀ pos).mpr
    unfold lossWeight
    split
    · next h => exact pay _ _ _ _ _ ha.le (hr j) (floor j) h
    · rw [zero_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (hr j)
        (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- If the harmonic weight of a set of levels is finite, its relative
size in [0,n) tends to zero. We use n+1 to avoid a special case at zero. -/
theorem thin (b : ℕ → Bool)
    (hs : Summable fun j : ℕ => if b j then 1/((j:ℝ)+1) else 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (((Finset.range n).filter fun j => b j).card : ℝ) < ε*n := by
  intro ε hε
  let f (j : ℕ) : ℝ := if b j then 1/((j:ℝ)+1) else 0
  have hf (j : ℕ) : 0 ≤ f j := by unfold f; split <;> positivity
  obtain ⟨k,hk⟩ := ((tendsto_sum_nat_add f).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
  obtain ⟨m,hm⟩ := exists_nat_gt ((k:ℝ)/(ε/2))
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop m] with n hkn hmn
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have small : (k:ℝ) < n*(ε/2) := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hm.trans_le mn)
  have tail : ∑ j ∈ Finset.Ico k n, f j ≤ ε/2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have u := (hs.comp_injective (add_left_injective k)).sum_le_tsum
      (Finset.range (n-k)) (fun j _ => hf (j+k))
    simpa only [add_comm k] using u.trans hk.le
  let s := (Finset.Ico k n).filter (fun j => b j)
  have one : ∀ i ∈ s, (1:ℝ) ≤ n * f i := by
    intro i hi
    obtain ⟨h,bi⟩ := Finset.mem_filter.mp hi
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast (Finset.mem_Ico.mp h).2
    simp only [f, bi, if_true, ← mul_div_assoc, mul_one]
    exact (one_le_div (by positivity : (0:ℝ) < i+1)).mpr hi'
  have c := Finset.sum_le_sum one
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at c
  have cost : (s.card:ℝ) ≤ n * (ε/2) := c.trans
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun i _ _ => hf i)).trans tail) (Nat.cast_nonneg _))
  have cover : ((Finset.range n).filter fun j => b j) ⊆ Finset.range k ∪ s := by
    intro j hj
    obtain ⟨hj,bj⟩ := Finset.mem_filter.mp hj
    rcases lt_or_ge j k with left | right
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr left)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨right,Finset.mem_range.mp hj⟩,bj⟩)
  have p := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at p
  have p' : (((Finset.range n).filter fun j => b j).card:ℝ) ≤ (k:ℝ)+s.card := by
    exact_mod_cast p
  linarith only [cost, small, p']

/-- Second moment step for a sum of indicators on a finite probability
space. We only use the variance bound, so the summands need not be iid. -/
theorem small_count (Ω : Finset ι) (p y : ι → ℝ) (μ : ℝ)
    (hp : ∀ i ∈ Ω, 0 ≤ p i) (hμ : 0 < μ)
    (var : ∑ i ∈ Ω, p i * (y i - μ)^2 ≤ μ) :
    (∑ i ∈ Ω.filter (fun i => y i ≤ μ/2), p i) ≤ 4/μ := by
  let s := Ω.filter (fun i => y i ≤ μ/2)
  have pt : ∀ i ∈ s, p i * (μ/2)^2 ≤ p i * (y i-μ)^2 := by
    intro i hi
    obtain ⟨u,h⟩ := Finset.mem_filter.mp hi
    apply mul_le_mul_of_nonneg_left _ (hp i u)
    rw [← neg_sq (y i-μ)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have t := Finset.sum_le_sum pt
  rw [← Finset.sum_mul] at t
  have upper : (∑ i ∈ s, p i) * (μ/2)^2 ≤ μ := t.trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => mul_nonneg (hp i hi) (sq_nonneg _))).trans var)
  apply (le_div_iff₀ hμ).mpr
  apply le_of_mul_le_mul_right _ hμ
  change (∑ i ∈ s, p i) * μ * μ ≤ 4 * μ
  linarith only [upper]

/-- The last removals may be chosen after observing all the hits. -/
theorem survive [DecidableEq ι] (hit discard : Finset ι) (μ : ℝ)
    (many : μ/2 ≤ hit.card) (few : (discard.card:ℝ) ≤ μ/4) :
    μ/4 ≤ ((hit \ discard).card:ℝ) := by
  have cover : hit ⊆ (hit \ discard) ∪ discard := by
    intro i hi
    by_cases h : i ∈ discard
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have p := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have p' : (hit.card:ℝ) ≤ ((hit \ discard).card:ℝ) + discard.card := by
    exact_mod_cast p
  linarith only [many, few, p']

#print axioms mark
#print axioms pay
#print axioms exceptional
#print axioms thin
#print axioms small_count
#print axioms survive
end GaussianProbes
