import Erdos1183.TreeCollar
import Erdos1183.GrowthBook
import Erdos1183.TimeBorder

/-! Every legal address with a small bill admits all its natural
rightward extensions up to n^4 in the same quotient block. -/

namespace Erdos1183.Tree.Collar
open Finset Growth Growth.Design Growth.Time Word Erdos1183.Tree.Dyadic
open Compare.Clock Filter
open scoped Classical BigOperators
noncomputable section

variable {U : Layout} {H B L N C n x k : ℕ} {v : Kit H}
    {A : Address} {F : Profile B} {e₀ : ℕ → ℕ}
    {w : ℕ → Bool} {b : Bool} {f : ℕ → ℕ → ℝ}

def index (C n : ℕ) := border (idx n-C)

theorem eventually (v : Kit H) (C B : ℕ) :
    ∀ᶠ n in atTop, n^(exponent B+15) ≤ v.book.D (index C n) := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (eventually_ge_atTop (2*C+exponent B+16))] with n hn
  have hh : idx n+1+(exponent B+15) ≤ index C n := by
    unfold index border
    have hx := Nat.mul_le_mul_left (idx n-C)
      (by omega : 2 ≤ lg (idx n-C)+2)
    omega
  have hu : Bits (lg n+1) (idx n+1) := lg_hi _
  have he := (hu.mul (Bits.nat (exponent B+15))).mono hh
  apply le_trans _ (v.place (show 0 < index C n by omega)).1
  exact (((show Bits n (lg n+1) from (lg_hi _).le).pow _).mono he.le).le

def fee (v : Kit H) (C N L B x n : ℕ) : ℝ :=
  if L ≤ n ∧ x ∈ walls (v.book.D (index C n)) (width n) N then (n:ℝ)^(exponent B+2) else 0

theorem fee_nn (v : Kit H) (C N L B x n : ℕ) : 0 ≤ fee v C N L B x n := by
  unfold fee
  split <;> positivity

theorem cost (v : Kit H) (C N L B : ℕ) (hl : 2 ≤ L)
    (hp : ∀ n ≥ L, n^(exponent B+15) ≤ v.book.D (index C n)) :
    ∑ x ∈ range (N+1), Defect.bill N (fee v C N L B) x ≤ ((N+1:ℕ):ℝ) := by
  unfold Defect.bill
  rw [sum_comm]
  apply Defect.total (q := fun n => ∑ x ∈ range (N+1), fee v C N L B x n) (by positivity)
  intro n hn _
  by_cases he : L ≤ n
  · let T := walls (v.book.D (index C n)) (width n) N
    have hh : T ⊆ range (N+1) := filter_subset _ _
    have hx : ∑ x ∈ range (N+1), fee v C N L B x n =
        T.card*(n:ℝ)^(exponent B+2) := by
      simp only [fee,he,true_and,← sum_filter]
      rw [show ((range (N+1)).filter (fun x => x ∈ T)) = T from filter_mem_eq_inter.trans
        (inter_eq_right.mpr hh),sum_const,nsmul_eq_mul]
    rw [hx]
    exact_mod_cast total (hl.trans he) (hp n he) N
  simp [fee,he]
  positivity


def Clear (U : Layout) (C : ℕ) (A : Address) :=
  ∀ y ∈ A.region, ∀ k ≤ A.n^4,
    U.Q (index C A.n) ((y+k:ℕ):ℤ) = U.Q (index C A.n) y

theorem eligible (h : Address.Eligible F e₀ N L w b f A) (_hl : 2 ≤ L)
    (hc : ∀ x n, fee v C N L B x n ≤ f x n) : Clear v.book C A := by
  intro y hy j hj
  obtain ⟨a,ha,i,hi,rfl⟩ := Address.region_mem.mp hy
  have hn := h.enough
  have hu := h.inside _ ha
  have hh : A.x+a ∉ walls (v.book.D (index C A.n)) (width A.n) N := by
    intro hw
    apply (h.cheap a ha).not_ge
    refine le_trans ?_ (hc _ _)
    rw [fee,ite_eq_left (And.intro hn hw)]
  have hs := steady (by omega : A.x+a ≤ N) hh (Nat.le_add_right _ i)
    (by unfold width;omega : A.x+a+i+j ≤ A.x+a+width A.n)
  unfold Layout.Q
  rw [← Int.natCast_ediv,← Int.natCast_ediv,hs]

end
end Erdos1183.Tree.Collar


