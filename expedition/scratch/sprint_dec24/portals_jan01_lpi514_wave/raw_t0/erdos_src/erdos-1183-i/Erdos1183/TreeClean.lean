import Erdos1183.TreeCheap
import Erdos1183.TreeMark

/-! The one-grid clean-scale estimate under an active *logarithmic*
ideal-count hypothesis. No bound on the cardinality of that active
subposet is needed. -/

namespace Erdos1183.Tree.Nest
open Finset Block
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {i j k t b m : ℕ} {S : Finset α}

noncomputable def long (α : Type*) [PartialOrder α] [Fintype α] (m : ℕ) :=
  univ.filter fun x : α => m ≤ span x

noncomputable def busy (α : Type*) [PartialOrder α] [Fintype α] (m t : ℕ) :=
  (long α m).filter fun x => first x ≤ t ∧ t ≤ last x

omit [DecidableEq α] in
theorem core_busy (α : Type*) [PartialOrder α] [Fintype α] (m t : ℕ) {d : ℕ} (hd : 0 < d) :
    core (long α m) d t ⊆ busy α m t := by
  intro x hx
  obtain ⟨hx,hl,hr⟩ := mem_core.mp hx
  have := bounds hd t
  exact mem_filter.mpr ⟨hx,by omega⟩

theorem base_comparison (hk : 4 ≤ k) : gainBase^k ≤ q^(k/4) := by
  have hb : gainBase^8 ≤ q := by norm_num [gainBase,q]
  have hk' : k ≤ 8*(k/4) := by omega
  refine le_trans (pow_le_pow_right₀ gainBase_gt.le hk') ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans gainBase_gt.le) _) hb _

theorem mem_count {P : ℕ → Prop} (h : i ∈ range k) (hp : P i) : i ∈ (range k).filter P :=
  mem_filter.mpr ⟨h,hp⟩

namespace Rows

variable (r : Rows)

def cells (b i : ℕ) := r.D (b+i+1)

theorem nested (hk : b+k ≤ r.N) : Nested (r.cells b) k := by
  refine ⟨fun i hi => r.pos (b+i+1) (by omega),?_⟩
  intro i j hij hj
  unfold cells
  rw [← r.step (b+j) (by omega)]
  exact r.divides (by omega) (by omega)

omit [DecidableEq α] in
theorem tagged_paid (hi : b+i < r.N) (hm : m ≤ 2*r.cells b i)
    (ht : Tagged α (r.cells b i) t) : r.Paid (long α m) (b+i) t := by
  obtain ⟨x,hx,hl,hr,hn⟩ := ht
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,hm.trans hx⟩,⟨hl,hr⟩,?_⟩
  rw [r.step (b+i) hi]
  unfold Contains right left
  rw [← Nat.div_div_eq_div_mul]
  exact hn

theorem tag_bound (hk : b+k ≤ r.N) (hm : ∀ i < k, m ≤ 2*r.cells b i)
    (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (t : ℕ) :
    tagCount α (r.cells b) k t ≤
      r.expense (long α m) t (b+k) + r.tally (long α m) b (b+k) t := by
  let S := long α m
  rw [expense,tally,count_card,count_card]
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card_of_injOn (fun i => b+i)
  · intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    have hb : b+i ∈ range (b+k) := mem_range.mpr (by omega)
    by_cases he : r.Costly S (b+i) t
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,he⟩)
    · have hp := r.tagged_paid (show b+i < r.N by omega) (hm i hi) ht
      exact mem_union_right _ (mem_count (P := fun j => b ≤ j ∧ r.Cheap S j t)
        hb ⟨Nat.le_add_right b i,hp,he⟩)
  · intro i _ j _ he
    exact Nat.add_left_cancel he

theorem little_expense {z : ℕ} (hk : b+k ≤ r.N)
    (h : (traces (busy α m t)).card ^ (8*z) ≤ 2^k) :
    z * r.expense (long α m) t (b+k) ≤ k := by
  have h1 := r.expense_bound (long α m) t hk
  have h2 : R (long α m) (r.D (b+k)) t ≤ (traces (busy α m t)).card :=
    trace_card_mono (core_busy α m t (r.pos _ hk))
  have h3 := Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_left h2 _)) z
  rw [← pow_mul,← pow_mul,Nat.mul_comm _ z] at h3
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (h3.trans h)


/-- The unshifted one-grid concentration estimate. All sites considered
have few good levels and a prescribed upper bound on active traces. -/
theorem clean_exception (hk : b+k ≤ r.N) (hk' : 4 ≤ k)
    (hr : Fintype.card α + 1 ≤ r.D 0) (hm : ∀ i < k, m ≤ 2*r.cells b i)
    {X : Finset ℕ} (hx : X ⊆ range (Fintype.card α+1))
    (hf : ∀ t ∈ X, goodCount α (r.cells b) k t < k/4)
    (hl : ∀ t ∈ X, (traces (busy α m t)).card ^ (8*16384) ≤ 2^k) :
    X.card * gainBase^k ≤ 3 * (r.D 0 : ℝ) := by
  let S := long α m
  let P t := k ≤ 16384 * r.tally S b (b+k) t
  let W := X.filter P
  let Z := X.filter fun t => ¬P t
  have hW : W.card * gainBase^k ≤ (r.D 0 : ℝ) :=
    r.cheap_exception hk (by omega) ((filter_subset _ _).trans (hx.trans (range_mono hr)))
      (fun _ ht => (mem_filter.mp ht).2)
  have hne : 0 < k := by omega
  have hN := r.nested hk
  let a (i : ℕ) := multiplier α (r.cells b i)
  have hg : ∀ t ∈ Z, q^(k/4) ≤ wealth (r.cells b) a k t := by
    intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    have he := r.little_expense hk (hl _ ht)
    have hq := r.tag_bound hk hm α t
    have hy := hf _ ht
    change ¬ k ≤ 16384 * r.tally (long α m) b (b+k) t at hp
    apply gain
    omega
  have hZ := hN.exception hne (a := a) (fun i j => multiplier_nn α _ _)
    (fun i hi => budget α (hN.positive i hi)) ((filter_subset _ _).trans hx) hg
  have hZ' := (mul_le_mul_of_nonneg_left (base_comparison hk')
    (Nat.cast_nonneg Z.card)).trans hZ
  have h1 : r.cells b 0 * 512 ≤ r.D 0 := by
    rw [cells,Nat.add_zero,← r.step b (by omega)]
    exact Nat.le_of_dvd (r.pos _ (Nat.zero_le _)) (r.divides (Nat.zero_le b) (by omega))
  have h2 : ((Fintype.card α + r.cells b 0 * 512 : ℕ) : ℝ) ≤ 2 * (r.D 0 : ℝ) := by
    exact_mod_cast (show Fintype.card α + r.cells b 0 * 512 ≤ 2*r.D 0 by omega)
  have hs : X.card = W.card + Z.card := (card_filter_add_card_filter_not P).symm
  rw [hs,Nat.cast_add,add_mul]
  linarith only [hW,hZ',h2]

end Rows
end Erdos1183.Tree.Nest




