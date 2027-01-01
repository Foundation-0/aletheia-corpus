import Erdos1183.TerminalLightBox

/-! The two opposite sweeps can spend only twice the residual
weight allowance, measured in units of the progression step. -/
namespace Erdos1183.Terminal
open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q T A M N a e R : ℕ} {B U C V G H X Y I : Finset α}

theorem Near.coordinate (hn : Near wt C V G e T A M)
    (hi : I ∈ box C V) : ∃ j, weight wt I = weight wt C + j*e := by
  obtain ⟨_,hl,hu⟩ := mem_box.mp hi
  have hd : e ∣ weight wt (I \ C) :=
    dvd_sum fun x hx => (hn.light x (varying_sub (Subset.refl _) hu hx)).1
  obtain ⟨j,hj⟩ := hd
  rw [Nat.mul_comm] at hj
  have := weight_sdiff_add wt hl
  exact ⟨j,by omega⟩

theorem Near.room (hn : Near wt C V G e T A M) (hh : H ⊆ G)
    (h : Anchor wt S C V a e R) (he : 0 < e) (ht : T ≤ R)
    (hc : RowBound S e A) :
    (∀ k b, b+k*e = a+weight wt (floorBox C H) →
      row b e (k+(H.card+R)) ⊆ S → k ≤ 2*M) ∧
    (∀ k, row (a+weight wt (ceilBox V H)) e (k+(H.card+R)) ⊆ S → k ≤ 2*M) := by
  obtain ⟨w,hw,hrow⟩ := hn.light.span h hn.valid he ht
  have hl : G.card ≤ w := by
    have hm := weight_mono wt hn.inside
    rw [hn.flat.weight_eq] at hm
    have := weight_sdiff_add wt hn.valid.sub
    exact Nat.le_of_mul_le_mul_right (by omega : G.card*e ≤ w*e) he
  have ha : A ≤ w + M := hn.large.trans (Nat.add_le_add_right hl _)
  have hv := hn.valid.free (hn.flat.sub hh).anti (hh.trans hn.inside)
  have sub : box (floorBox C H) (ceilBox V H) ⊆ box C V := box_sub floor_sub ceil_sub
  constructor
  · obtain ⟨i,hi⟩ := hn.coordinate (sub hv.lower)
    have h₁ := weight_sdiff_add wt (show C ⊆ floorBox C H from floor_sub)
    have h₂ := hn.base hh
    have hi' : i ≤ M := Nat.le_of_mul_le_mul_right (by omega : i*e ≤ M*e) he
    intro k b hb hr
    exact hc.down_room hrow (i := i) (by omega) (by omega) hb hr
  obtain ⟨j,hj⟩ := hn.coordinate (sub hv.upper)
  have h₁ := weight_sdiff_add wt (show ceilBox V H ⊆ V from ceil_sub)
  have h₂ := hn.tip hh
  have h₃ : H ⊆ V \ ceilBox V H :=
    fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp (hn.inside (hh hx))).1,
      fun h' => (mem_sdiff.mp h').2 (sub_upSet hx)⟩
  have h₄ := weight_mono wt h₃
  rw [(hn.flat.sub hh).weight_eq] at h₄
  have hu : j + H.card ≤ w := Nat.le_of_mul_le_mul_right
    (by rw [Nat.add_mul];omega : (j+H.card)*e ≤ w*e) he
  have hd : w ≤ j + H.card + M := Nat.le_of_mul_le_mul_right
    (by rw [Nat.add_mul,Nat.add_mul];omega : w*e ≤ (j+H.card+M)*e) he
  intro k hr
  refine hc.up_room hrow (i := j+H.card+R) (by omega) (by omega) ?_ hr
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end Erdos1183.Terminal
