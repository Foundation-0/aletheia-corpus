import Erdos1183.TreeCollarTier

/-! Every legal address with a small aggregate bill admits the
required rightward extensions at every step scale. -/

namespace Erdos1183.Tree.Collar
open Finset Growth Growth.Design Growth.Time Word Erdos1183.Tree.Dyadic
open Compare.Clock Filter
open scoped Classical BigOperators
noncomputable section

variable {U : Layout} {H B L N C n x i k : ℕ} {v : Kit H}
    {A : Address} {F : Profile B} {e₀ : ℕ → ℕ}
    {w : ℕ → Bool} {b : Bool} {f : ℕ → ℕ → ℝ}

def hit (v : Kit H) (C N L B x n i : ℕ) : ℝ :=
  if L ≤ n ∧ idx n-C ≤ i ∧
    x ∈ walls (v.book.D (border i)) (width (span v n i)) N then (n:ℝ)^(exponent B+2) else 0

def bill (v : Kit H) (C N L B x n : ℕ) : ℝ :=
  ∑ j ∈ range (idx (N+1)+1), hit v C N L B x n (j+1)

theorem hit_nn (v : Kit H) (C N L B x n i : ℕ) : 0 ≤ hit v C N L B x n i := by
  unfold hit
  split <;> positivity

theorem bill_nn (v : Kit H) (C N L B x n : ℕ) : 0 ≤ bill v C N L B x n :=
  sum_nonneg fun _ _ => hit_nn ..

theorem price (v : Kit H) (C N L B : ℕ) (hl : 2 ≤ L)
    (hp : ∀ n ≥ L, Wide v C B n) :
    ∑ x ∈ range (N+1), Defect.bill N (bill v C N L B) x ≤ ((N+1:ℕ):ℝ) := by
  unfold Defect.bill
  rw [sum_comm]
  apply Defect.total (q := fun n => ∑ x ∈ range (N+1), bill v C N L B x n) (by positivity)
  intro n hn _
  unfold bill
  rw [sum_comm,sum_mul]
  apply Defect.total (q := fun i => (∑ x ∈ range (N+1), hit v C N L B x n i) *
    ((n:ℝ)*(n+1:ℕ))) (by positivity)
  intro i hi _
  by_cases he : L ≤ n ∧ idx n-C ≤ i
  · let T := walls (v.book.D (border i)) (width (span v n i)) N
    have hh : T ⊆ range (N+1) := filter_subset _ _
    have hx : ∑ x ∈ range (N+1), hit v C N L B x n i =
        T.card*(n:ℝ)^(exponent B+2) := by
      simp only [hit,he.1,he.2,true_and,← sum_filter]
      rw [show ((range (N+1)).filter (fun x => x ∈ T)) = T from filter_mem_eq_inter.trans
        (inter_eq_right.mpr hh),sum_const,nsmul_eq_mul]
    rw [hx]
    exact_mod_cast tier_total (hl.trans he.1) (hp n he.1) he.2 N
  simp only [hit,← and_assoc,he,false_and,ite_false,sum_const_zero,zero_mul]
  positivity

def Safe (U : Layout) (C N : ℕ) (A : Address) :=
  ∀ y ∈ A.region, ∀ i, idx A.n-C ≤ i → i ≤ idx (N+1) →
    ∀ k ≤ A.n^4 + Time.pad i*U.D (i+1),
    U.Q (border i) ((y+k:ℕ):ℤ) = U.Q (border i) y

theorem safe (h : Address.Eligible F e₀ N L w b f A) (hl : 2 ≤ L)
    (hw : Wide v C B A.n)
    (hc : ∀ x n, bill v C N L B x n ≤ f x n) : Safe v.book C N A := by
  intro y hy i hi hi' j hj
  obtain ⟨a,ha,z,hz,rfl⟩ := Address.region_mem.mp hy
  have hn := h.enough
  have hu := h.inside _ ha
  have hh : A.x+a ∉ walls (v.book.D (border i)) (width (span v A.n i)) N := by
    intro hw'
    apply (h.cheap a ha).not_ge
    refine le_trans ?_ (hc _ _)
    have hg : i-1+1 = i := by have := hw.1; omega
    refine le_trans ?_ (single_le_sum
      (f := fun j => hit v C N L B (A.x+a) A.n (j+1)) (fun _ _ => hit_nn ..)
      (mem_range.mpr (by omega : i-1 < idx (N+1)+1)))
    rw [hg,hit,ite_eq_left (And.intro hn (And.intro hi hw'))]
  have hb : A.n^4 ≤ (span v A.n i)^4 := Nat.pow_le_pow_left (by unfold span;omega) _
  have hs := steady (by omega : A.x+a ≤ N) hh (Nat.le_add_right _ z)
    (by unfold width;unfold span at *;omega : A.x+a+z+j ≤ A.x+a+width (span v A.n i))
  unfold Layout.Q
  rw [← Int.natCast_ediv,← Int.natCast_ediv,hs]

end
end Erdos1183.Tree.Collar
