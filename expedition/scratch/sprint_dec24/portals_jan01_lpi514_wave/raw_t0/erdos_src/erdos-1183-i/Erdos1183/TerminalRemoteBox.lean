import Erdos1183.TerminalWrap

/-! Arbitrary vertical steps can be tested with just the physical
slots up to c. Only horizontal displacements need fit that place. -/

namespace Erdos1183.Word.Layout

open Finset Erdos1183.Terminal Erdos1183.Terminal.Neighbourhood
open scoped Classical
noncomputable section

variable {U : Layout} {a b c e H M n i j k : ℕ} {x y d : ℤ}

def remoteBox (U : Layout) (a c : ℕ) (d : ℤ) (M : ℕ) :=
  (U.differenceBox a c d M).wrap (U.D c)

theorem remoteBox_card (U : Layout) (a c : ℕ) (d : ℤ) (M n : ℕ) :
    ((U.remoteBox a c d M).sets n).card ≤
      ((2*(n*M)+1)*(2*(n*(U.D a-1))+1)*∏ i ∈ Ico a c, (2*(n*(U.P i-1))+1))*(2*n+1) :=
  (card_wrap _ n (U.pos c)).trans (Nat.mul_le_mul_right _ (differenceBox_card U a c d M n))

theorem physical_mod (ha : a ≤ c) (h : ∀ i, a ≤ i → i < c → U.raw i x = U.raw i y) :
    x-y = (x%(U.D a:ℤ)-y%(U.D a:ℤ)) + (∑ i ∈ Ico a c, U.diff x y i) +
      (U.D c:ℤ)*(U.Q c x-U.Q c y) := by
  have ht := telescope_between ha h
  rw [Q,Q,mul_sub] at ht
  have h1 := Int.emod_add_mul_ediv x (U.D a:ℤ)
  have h2 := Int.emod_add_mul_ediv y (U.D a:ℤ)
  omega

theorem Agree.remote (ha : a ≤ c) (hc : c ≤ H)
    (hi : i ≤ M) (hj : j ≤ M) (hd : (x-y).natAbs ≤ U.D c)
    (h : Agree U H a b e (x+i*d) (y+j*d)) :
    x-y ∈ (U.remoteBox a c d M).sets 1 := by
  let X := x+i*d
  let Y := y+j*d
  let f := fun t : ↥(Ico a c) => U.val t X-U.val t Y
  have hf : ∀ t, (f t).natAbs ≤ U.P t-1 := fun t => emod_gap (U.ppos t) _ _
  have hu : ((j:ℤ)-i).natAbs ≤ M := by omega
  have hv := emod_gap (U.pos a) X Y
  have hm := mem_verticalBox (d := d) (g := fun t : ↥(Ico a c) => (U.D t:ℤ)) hu hv hf
  have hh := physical_mod ha (fun t ht ht' => h.raw t ht (ht'.trans_le hc))
  refine wrapped (m := U.D c) (by simpa using hd) hm ?_
  have hsum : ∑ t : ↥(Ico a c), (U.D t:ℤ)*f t = ∑ t ∈ Ico a c, U.diff X Y t :=
    sum_coe_sort (Ico a c) (U.diff X Y)
  refine ⟨U.Q c X-U.Q c Y,?_⟩
  rw [hsum]
  have hx : X-Y = _ := hh
  unfold X Y at *
  linear_combination hx

theorem guard_remote {S : Finset ℕ} {d : ℕ} (ha : a ≤ c) (hc : c ≤ H)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ U.D c)
    (h : SquareLaw (U.key H a b e) S k M d) :
    (U.remoteBox a c d M).Guard S k := by
  intro t X Y hX hY hj hs
  refine h t X Y hX hY hs ?_
  intro x hx y hy x' hx' y' hy' i hi j hj' he
  have hm := Agree.remote ha hc hi hj' (hdiam _ (hs _ hx _ hy) _ (hs _ hx' _ hy')) (key_eq.mp he)
  apply hj _ hx _ hy _ hx' _ hy'
  have heq : ((x:ℤ)+y)-(x'+y') = ((t+x+y:ℕ):ℤ)-((t+x'+y':ℕ):ℤ) := by omega
  rwa [heq]

end
end Erdos1183.Word.Layout
