import Erdos1183.TerminalPeriod

/-! A blocked rectangle of horizontal starts and vertical rows.
An overlap of two short rows bounds both the order and the span
needed to refine the full rows at every residue. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {S B : Finset ℕ} {a d s r K M C A x f : ℕ}

structure Strip (S B : Finset ℕ) (d s r K M C A : ℕ) : Prop where
  pos : 0 < d
  short : r ≤ s
  vertical : ∀ a ∈ B, row a d s ⊆ S
  blocked : ∀ a x, row a x K ⊆ B → ∃ i j, i < j ∧ j ≤ K ∧
    (row (a+i*x) d r ∩ row (a+j*x) d r).Nonempty
  bound : ∀ b e, b ≤ max K M → b*e = d → RowBound S e A
  strict : A < (s-r)*(C+1)

theorem Strip.overlap (h : Strip S B d s r K M C A) (ha : row a x K ⊆ B) :
    ∃ j, 0 < j ∧ j ≤ K ∧ d ∣ j*x ∧ j*x ≤ r*d := by
  obtain ⟨i,j,hij,hj,y,hy⟩ := h.blocked _ _ ha
  obtain ⟨u,hu,hu'⟩ := mem_row.mp (mem_inter.mp hy).1
  obtain ⟨v,-,hv'⟩ := mem_row.mp (mem_inter.mp hy).2
  have hi : j*x = i*x+(j-i)*x := by rw [← Nat.add_mul,Nat.add_sub_of_le hij.le]
  have hu'' := Nat.mul_le_mul_right d hu
  refine ⟨j-i,by omega,by omega,?_,by omega⟩
  rw [show (j-i)*x = u*d - v*d by omega]
  exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)

theorem Strip.stride (h : Strip S B d s r K M C A) (ha : row a x (M*K) ⊆ B) :
    M*x ≤ r*d := by
  have hsub : row a (M*x) K ⊆ B := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_row.mp hy
    have hi' : i*M ≤ M*K := by rw [Nat.mul_comm M K]; exact Nat.mul_le_mul_right _ hi
    exact ha (mem_row.mpr ⟨i*M,hi',by rw [Nat.mul_assoc]⟩)
  obtain ⟨j,hj,-,-,hle⟩ := h.overlap hsub
  exact (Nat.le_mul_of_pos_left _ hj).trans hle

theorem Strip.refined (h : Strip S B d s r K M C A)
    (hrow : ∀ i < period d x, ∃ w, w ≤ r*d ∧ w ≡ i*x [MOD d] ∧ a+w ∈ B) :
    row (a+r*d) (Nat.gcd d x) ((s-r)*period d x) ⊆ S := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_row.mp hy
  let v := r*d + i*Nat.gcd d x
  have hv : Nat.gcd d x ∣ v :=
    dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (dvd_mul_left _ _)
  obtain ⟨j,hj,he⟩ := lift_multiple (period_pos h.pos x) (period_zero d x) hv
  obtain ⟨w,hw,hw',hb⟩ := hrow j hj
  have hwv : w ≤ v := hw.trans (Nat.le_add_right _ _)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hwv).mp (hw'.trans he)
  rw [Nat.mul_comm d t] at ht
  have hvi := Nat.mul_le_mul_right (Nat.gcd d x) hi
  rw [Nat.mul_assoc,period_mul] at hvi
  have hmul : (s-r)*d+r*d = s*d := by rw [← Nat.add_mul,Nat.sub_add_cancel h.short]
  have hvu : v ≤ s*d := by dsimp [v]; omega
  have hts : t ≤ s := Nat.le_of_mul_le_mul_right (by omega : t*d ≤ s*d) h.pos
  apply h.vertical _ hb
  exact mem_row.mpr ⟨t,hts,by rw [Nat.add_assoc,← ht,Nat.add_assoc]⟩

theorem Strip.order_bound (h : Strip S B d s r K M C A)
    (hsize : period d x ≤ max K M)
    (hrow : ∀ i < period d x, ∃ w, w ≤ r*d ∧ w ≡ i*x [MOD d] ∧ a+w ∈ B) :
    period d x ≤ C := by
  have hl := h.bound _ _ hsize (period_mul _ _) (h.refined hrow)
  by_contra! hn
  exact Nat.not_le_of_gt h.strict ((Nat.mul_le_mul_left (s-r) hn).trans hl)

theorem Strip.horizontal_order (h : Strip S B d s r K M C A) (ha : row a x K ⊆ B) :
    period d x ≤ C := by
  obtain ⟨j,hj,hj',hd,hle⟩ := h.overlap ha
  have hper := Nat.le_of_dvd hj (period_dvd h.pos hd)
  apply h.order_bound (a := a) ((hper.trans hj').trans (le_max_left _ _))
  intro i hi
  have hi' := hi.le.trans hper
  exact ⟨i*x,(Nat.mul_le_mul_right _ hi').trans hle,Nat.ModEq.rfl,
    ha (mem_row.mpr ⟨i,hi'.trans hj',rfl⟩)⟩

variable {α : Type*} [DecidableEq α] {X : Finset α} {wt : α → ℕ}

/-- Repeated residues with small individual offsets also generate
an entire fine row, without requiring a horizontal progression. -/
theorem Strip.repetition (h : Strip S B d s r K M C A)
    (hweights : ∀ Z ⊆ X, a+weight wt Z ∈ B)
    (hsize : period d x ≤ M) (hX : period d x ≤ X.card)
    (hw : ∀ y ∈ X, M * wt y ≤ r*d ∧ wt y ≡ x [MOD d]) :
    period d x ≤ C := by
  have hM := (period_pos h.pos x).trans_le hsize
  apply h.order_bound (a := a) (hsize.trans (le_max_right _ _))
  intro i hi
  obtain ⟨Z,hz,he⟩ := exists_subset_card_eq (hi.le.trans hX)
  have hs : Z.card ≤ M := he.le.trans (hi.le.trans hsize)
  have hm := uniform_sum (X := Z) (fun y hy => (hw y (hz hy)).2)
  rw [he] at hm
  exact ⟨_,weight_cap hM hs (fun y hy => (hw y (hz hy)).1),hm,hweights Z hz⟩

end Erdos1183.Terminal
