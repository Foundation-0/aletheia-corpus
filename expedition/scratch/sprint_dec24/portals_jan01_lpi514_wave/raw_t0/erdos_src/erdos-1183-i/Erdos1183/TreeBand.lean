import Erdos1183.TreeReference

/-! Bands in the 512-adic schedule. Every strong good level gives an
ordinary good tile length, uniformly in the origin. -/

namespace Erdos1183.Tree
open Finset Nest Block
open scoped Classical BigOperators

structure Band where
  rows : Rows
  b : ℕ
  n : ℕ
  deep : b+n ≤ rows.N
  many : 4 ≤ n

namespace Band

variable (s : Band)
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {i j m M Q : ℕ}

def period (i : ℕ) := if i < s.n then 16*s.rows.cells s.b i else 0

theorem at_level (hi : i < s.n) : s.period i = 16*s.rows.cells s.b i := ite_eq_left hi

theorem size (hi : i < s.n) : 0 < s.period i := by
  rw [s.at_level hi]
  exact Nat.mul_pos (by decide) ((s.rows.nested s.deep).positive i hi)

theorem divides (h : i ≤ j) (hj : j < s.n) : s.period j ∣ s.period i := by
  rw [s.at_level (h.trans_lt hj),s.at_level hj]
  have := s.deep
  exact Nat.mul_dvd_mul_left _ (s.rows.divides (by omega) (by omega))

theorem decreasing : Antitone s.period := by
  intro i j hij
  by_cases h : j < s.n
  · exact Nat.le_of_dvd (s.size (hij.trans_lt h)) (s.divides hij h)
  rw [period,ite_eq_right h]
  exact Nat.zero_le _

theorem strict (h : i < j) (hj : j < s.n) : s.period j < s.period i := by
  refine (s.decreasing (Nat.succ_le_of_lt h)).trans_lt ?_
  have hs : i+1 < s.n := by omega
  rw [s.at_level hs,s.at_level (h.trans hj),Rows.cells,Rows.cells]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  have hd := s.deep
  rw [← Nat.add_assoc,s.rows.step (s.b+i+1) (by omega)]
  have := s.rows.pos (s.b+i+1+1) (by omega)
  omega

theorem scaled (hi : i < s.n) (k : ℕ) : s.period (i+k) * 512^k ≤ s.period i := by
  by_cases h : i+k < s.n
  · have hd := s.deep
    rw [s.at_level h,s.at_level hi,Rows.cells,Rows.cells, Nat.mul_assoc]
    rw [s.rows.expand (show s.b+i+1 ≤ s.b+(i+k)+1 by omega) (by omega),
      show s.b+(i+k)+1-(s.b+i+1) = k by omega]
  rw [period,ite_eq_right h,zero_mul]
  exact Nat.zero_le _

theorem gap (h : i < j) (hj : j < s.n) : 2*s.period j ≤ s.period i := by
  have he := s.scaled (h.trans hj) (j-i)
  rw [Nat.add_sub_of_le h.le, Nat.mul_comm] at he
  exact (Nat.mul_le_mul_right _ ((by decide : 2 ≤ 512).trans
    (Nat.le_self_pow (by omega : j-i ≠ 0) _))).trans he

theorem epsilon {A k : ℕ} (hi : i < s.n) (hh : (2*A+1)*512^k ≤ s.period i) :
    ((2*s.period (i+k)+2*A+1 : ℕ) : ℝ) / s.period i ≤ (3:ℝ) / 512^k := by
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (s.size hi)) (by positivity)).mpr
  have h : (2*s.period (i+k)+2*A+1) * 512^k ≤ 3*s.period i := by
    rw [Nat.add_assoc,Nat.add_mul,Nat.mul_assoc]
    have := s.scaled hi k
    omega
  exact_mod_cast h

def scales : Scales where
  D := s.period
  n := s.n
  R := s.n/4
  positive := by have := s.many;omega
  nonempty := by have := s.many;omega
  decreasing := s.decreasing
  size := fun _ hi => s.size hi
  strict := fun _ _ hi hj => s.strict hi hj
  divides := fun _ _ hi hj => s.divides hi hj

noncomputable def sparse (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (m M : ℕ) := (range (Fintype.card α+1)).filter fun t =>
      (traces (busy α m t)).card ≤ M ∧ (s.scales.goodLevels α t).card < s.scales.R

omit [DecidableEq α] in
theorem good (α : Type*) [PartialOrder α] [Fintype α] (t : ℕ) :
    goodCount α (s.rows.cells s.b) s.n t ≤ (s.scales.goodLevels α t).card := by
  apply card_le_card
  intro k hk
  obtain ⟨hk,hg⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk,?_⟩
  change Tile.Good α t (s.period k)
  rw [s.at_level (mem_range.mp hk)]
  exact hg.good

theorem pow_bound {x y z a : ℕ} (hx : x ≤ y) (hy : y^z ≤ a) : x^z ≤ a :=
  (Nat.pow_le_pow_left hx z).trans hy

theorem sparse_card (hr : Fintype.card α+1 ≤ s.rows.D 0)
    (hm : ∀ i < s.n, m ≤ 2*s.rows.cells s.b i)
    (hM : M^(8*16384) ≤ 2^s.n)
    (hQ : 3*(s.rows.D 0 : ℝ) ≤ Q * gainBase^s.n) :
    (s.sparse α m M).card ≤ Q := by
  have hp := s.rows.clean_exception s.deep s.many hr hm
    (X := s.sparse α m M) (filter_subset _ _)
    (fun t ht => (s.good α t).trans_lt (mem_filter.mp ht).2.2)
    (fun _ ht => pow_bound (mem_filter.mp ht).2.1 hM)
  exact Nat.cast_le.mp (le_of_mul_le_mul_right (hp.trans hQ)
    (pow_pos (zero_lt_one.trans gainBase_gt) _))

end Band
end Erdos1183.Tree

