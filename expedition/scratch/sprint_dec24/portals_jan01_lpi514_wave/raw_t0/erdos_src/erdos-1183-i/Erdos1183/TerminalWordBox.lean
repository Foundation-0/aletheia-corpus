import Erdos1183.TerminalDifferenceBox
import Erdos1183.WordCover
import Erdos1183.WordMoving

/-! Every coincidence in two vertical rows of a physical slow key
gives a signed difference in a sparse box. Only the raw and rough
constraints up to one local cutoff are used. -/

namespace Erdos1183.Word.Layout

open Finset Erdos1183.Terminal Erdos1183.Terminal.Neighbourhood Erdos1183.Digits
open scoped Classical
noncomputable section

variable {U : Layout} {a b c e H i j M n : ℕ} {x y d : ℤ}

def differenceBox (U : Layout) (a c : ℕ) (d : ℤ) (M : ℕ) : Neighbourhood :=
  verticalBox (fun i : ↥(Ico a c) => (U.D i:ℤ)) (fun i => U.P i-1) d M (U.D a-1)

theorem differenceBox_card (U : Layout) (a c : ℕ) (d : ℤ) (M n : ℕ) :
    ((U.differenceBox a c d M).sets n).card ≤
      (2*(n*M)+1)*(2*(n*(U.D a-1))+1)*∏ i ∈ Ico a c, (2*(n*(U.P i-1))+1) := by
  have hh := card_verticalBox (fun i : ↥(Ico a c) => (U.D i:ℤ))
    (fun i => U.P i-1) d M (U.D a-1) n
  rw [prod_coe_sort (Ico a c) (fun i => 2*(n*(U.P i-1))+1)] at hh
  exact hh

theorem telescope_between (ha : a ≤ c) (h : ∀ i, a ≤ i → i < c → U.raw i x = U.raw i y) :
    (U.D a:ℤ)*(U.Q a x-U.Q a y) = (∑ i ∈ Ico a c, U.diff x y i) +
      (U.D c:ℤ)*(U.Q c x-U.Q c y) := by
  induction c, ha using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    have he : Ico a (c+1) = insert c (Ico a c) := by
      ext z
      simp only [mem_Ico,mem_insert]
      omega
    have hn : c ∉ Ico a c := by simp
    rw [he,sum_insert hn,ih (fun i hi hj => h i hi (by omega)),step_diff (h c hc (by omega))]
    ring

theorem physical_between (ha : a ≤ c) (h : ∀ i, a ≤ i → i < c → U.raw i x = U.raw i y)
    (he : U.Q c x = U.Q c y) :
    x-y = (x%(U.D a:ℤ)-y%(U.D a:ℤ)) + ∑ i ∈ Ico a c, U.diff x y i := by
  have ht := telescope_between ha h
  rw [he,sub_self,mul_zero,add_zero,Q,Q,mul_sub] at ht
  have h1 := Int.emod_add_mul_ediv x (U.D a:ℤ)
  have h2 := Int.emod_add_mul_ediv y (U.D a:ℤ)
  omega

theorem emod_gap {m : ℕ} (hm : 0 < m) (x y : ℤ) :
    (x%(m:ℤ)-y%(m:ℤ)).natAbs ≤ m-1 := by
  have h : (0:ℤ) < m := by omega
  have h1 := Int.emod_nonneg x h.ne'
  have h2 := Int.emod_nonneg y h.ne'
  have h3 := Int.emod_lt_of_pos x h
  have h4 := Int.emod_lt_of_pos y h
  omega

theorem differenceBox_of_quot (ha : a ≤ c)
    (hi : i ≤ M) (hj : j ≤ M)
    (h : ∀ t, a ≤ t → t < c → U.raw t (x+i*d) = U.raw t (y+j*d))
    (he : U.Q c (x+i*d) = U.Q c (y+j*d)) :
    x-y ∈ (U.differenceBox a c d M).sets 1 := by
  let X := x+i*d
  let Y := y+j*d
  let f := fun t : ↥(Ico a c) => U.val t X-U.val t Y
  have hf : ∀ t, (f t).natAbs ≤ U.P t-1 := by
    intro t
    exact emod_gap (U.ppos t) _ _
  have hu : ((j:ℤ)-i).natAbs ≤ M := by omega
  have hv := emod_gap (U.pos a) X Y
  have hm := mem_verticalBox (d := d) (g := fun t : ↥(Ico a c) => (U.D t:ℤ)) hu hv hf
  have hh := physical_between ha h he
  have heq : x-y = d*((j:ℤ)-i) + (X%(U.D a:ℤ)-Y%(U.D a:ℤ)) +
      ∑ t : ↥(Ico a c), (U.D t:ℤ)*f t := by
    have hsum : ∑ t : ↥(Ico a c), (U.D t:ℤ)*f t = ∑ t ∈ Ico a c, U.diff X Y t :=
      sum_coe_sort (Ico a c) (U.diff X Y)
    rw [hsum,add_assoc]
    have h' : X-Y = _ := hh
    rw [← h']
    unfold X Y
    ring
  exact heq.symm ▸ hm

theorem Agree.differenceBox (ha : a ≤ c) (hc : c < H)
    (hi : i ≤ M) (hj : j ≤ M)
    (hr : n+1 < U.R c) (hg : U.P c ≠ 1 → (U.slot c).Separate (n+1))
    (hd : |(x+i*d)-(y+j*d)| ≤ (n:ℤ)*U.D c)
    (h : Agree U H a b e (x+i*d) (y+j*d)) :
    x-y ∈ (U.differenceBox a c d M).sets 1 :=
  differenceBox_of_quot ha hi hj (fun t ht ht' => h.raw t ht (ht'.trans hc))
    (no_jump hr hg hd (h.raw c ha hc) (h.rough c ha hc))

end
end Erdos1183.Word.Layout
