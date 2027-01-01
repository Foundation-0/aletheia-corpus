import Erdos1183.WordCounts
import Erdos1183.WordMeasure

/-! A single partially traversed slot. For short ranges use the
gap between equal coarse readings. For longer ranges fix the raw
digit immediately above the slot. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


variable {s : Finset ℤ} {v G k l : ℕ} {x y : ℤ}


theorem spaced (hd : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ (v:ℤ))
    (hg : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ (G:ℤ) → x = y) :
    s.card * (G+1) ≤ v+2*(G+1) := by
  let D := ((G+1:ℕ):ℤ)
  have hp : 0 < D := by unfold D; omega
  let f := fun x : ℤ => x/D
  have hi : Set.InjOn f (s:Set ℤ) := by
    intro x hx y hy he
    apply hg _ hx _ hy
    have h1 := Int.emod_nonneg x hp.ne'
    have h2 := Int.emod_nonneg y hp.ne'
    have h3 := Int.emod_lt_of_pos x hp
    have h4 := Int.emod_lt_of_pos y hp
    have hv : x-y = x%D-y%D := by
      rw [Int.emod_def,Int.emod_def]; unfold f at he; rw [he]; ring
    unfold D at *
    rw [abs_le]; omega
  have h : ((s.image f).card:ℤ)*D ≤ (v:ℤ)+D+D := by
    apply width_count hp.le (by positivity)
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans
    exact (Angle.floor_move (Nat.succ_pos G) x y).trans (add_le_add (hd _ hx _ hy) le_rfl)
  rw [card_image_of_injOn hi] at h
  unfold D at h
  omega

theorem short_count (hm : s.card * (G+1) ≤ 2*v+1+2*(G+1))
    (hv : 0 < v) (hk : k ≤ l*(G+1)) (hl : 0 < l) :
    s.card * min v k ≤ 5*v*l := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < G+1 by omega)
  rw [mul_right_comm s.card]
  apply (Nat.mul_le_mul_right _ hm).trans
  calc
    _ = (2*v+1)*min v k + 2*(G+1)*min v k := by ring
    _ ≤ (3*v)*(l*(G+1)) + 2*(G+1)*(v*l) :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) ((min_le_right v k).trans hk))
        (Nat.mul_le_mul_left _ ((min_le_left v k).trans (Nat.le_mul_of_pos_right _ hl)))
    _ = _ := by ring

theorem long_count {P C B : ℕ} (_hp : 0 < P) (hv : P ≤ v)
    (hc : k*C ≤ l*P) (hb : B ≤ 4*C) :
    B*(min G (v/P+1)*min v k) ≤ 8*v*l := by
  have hm : (v/P+1)*P ≤ 2*v := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hv
  calc
    _ ≤ 4*C*((v/P+1)*k) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul (min_le_right ..) (min_le_right ..))
    _ = 4*(v/P+1)*(k*C) := by ring
    _ ≤ 4*(v/P+1)*(l*P) := Nat.mul_le_mul_left _ hc
    _ = 4*l*((v/P+1)*P) := by ring
    _ ≤ 4*l*(2*v) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring


namespace Pane
variable {A : Pane}

def gap (A : Pane) := gapSize A.P A.q A.L A.m
def fee (A : Pane) := A.q * 8^A.m

structure Sparse (A : Pane) : Prop extends Proper A where
  qpos : 0 < A.q
  spacing : A.P ≠ 1 → A.Separate A.gap

theorem Sparse.fee_ge (h : A.Sparse) : 2^A.m ≤ A.fee := by
  unfold fee
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 8) A.m).trans
    (Nat.le_mul_of_pos_left _ h.qpos)

theorem Sparse.labels (h : A.Sparse) : A.labels ≤ A.fee*(A.gap+1) := by
  have hl := h.pos
  have hp : 0 < A.count := pow_pos h.pos _
  have hd : 0 < A.q*(4*A.L)^A.m := by have := h.qpos; positivity
  have hh : A.P ≤ (A.gap+1)*(A.q*(4*A.L)^A.m) :=
    ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le
  apply Nat.le_of_mul_le_mul_right _ hp
  refine h.upper.trans ((Nat.mul_le_mul_left _ hh).trans_eq ?_)
  unfold count fee
  rw [mul_pow,show 8 = 2*4 from rfl,mul_pow]
  ring

theorem Sparse.short (h : A.Sparse) (hv : 0 < v) (hr : v < A.P)
    (hd : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ ((2*v+1:ℕ):ℤ)) (he : Fixed s A.rough) :
    s.card * min v A.labels ≤ 5*v*A.fee := by
  have hm := spaced (G := A.gap) hd
    (fun x hx y hy => h.spacing (by omega) x y (he x hx y hy))
  exact short_count hm hv h.labels ((pow_pos (by decide : 0 < (2:ℕ)) _).trans_le h.fee_ge)

theorem sparse_empty : empty.Sparse :=
  ⟨proper_empty,by decide,fun h => (h empty_P).elim⟩

variable {a m L w R z : ℕ} [NeZero R] {banned : Finset ℕ} {S : Slot.Data a m L w R banned}

theorem Fits.sparse (h : Fits S z) (hL : L ≤ S.q) : h.pane.Sparse := by
  have hq := h.hL.trans_le hL
  exact ⟨⟨S.isPrime,S.inj,h.hL,fun j => hL.trans (S.narrow j).1⟩,hq,
    fun _ => h.separate _ le_rfl⟩

end Pane

namespace Layout

variable {U : Layout} {i a H : ℕ}

theorem few_value (h : (U.slot i).Proper) (he : Fixed s (U.rough i)) :
    Few s (U.val i) (U.slot i).count := by
  have hh := h.few (F := U.Q i) he
  exact hh.of_fibers fun x _ y _ he => ((U.slot i).cast_residue (U.Q i x)).symm.trans
    ((congrArg Nat.cast he).trans ((U.slot i).cast_residue (U.Q i y)))

theorem short_quot (h : (U.slot i).Sparse) (hv : 0 < v) (hr : v < U.P i)
    (hd : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ ((2*v:ℕ):ℤ)*U.D i)
    (he : Fixed s (U.rough i)) :
    (s.image (U.Q i)).card * Rows.tail U i v ≤ 8*v*(U.slot i).fee := by
  have hh : ∀ x ∈ s.image (U.Q i), ∀ y ∈ s.image (U.Q i), |x-y| ≤ ((2*v+1:ℕ):ℤ) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact Q_bound (hd u hu z hz)
  have hf : Fixed (s.image (U.Q i)) (U.slot i).rough := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact he u hu z hz
  rw [Rows.tail,Nat.div_eq_of_lt hr,zero_add,min_eq_right (U.raw_pos i),one_mul]
  exact (h.short hv hr hh hf).trans (by gcongr; norm_num)

theorem long_quot (h : (U.slot i).Sparse) (hr : U.P i ≤ v)
    (hd : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ (2:ℤ)*U.D (i+1))
    (he : Fixed s (U.rough i)) (hf : Fixed s (U.raw i)) :
    (s.image (U.Q i)).card * Rows.tail U i v ≤ 8*v*(U.slot i).fee := by
  have ht : Few s (U.Q (i+1)) 4 := by
    apply few_int (k := 3)
    intro x hx y hy
    have h' := Q_bound (M := 2) (U := U) (i := i+1) (x := x) (y := y)
      (by simpa using hd x hx y hy)
    exact (abs_le.mp h').2
  have hh : Few s (U.Q i) (4*(U.slot i).count) := by
    refine (ht.pair (few_value h.toProper he)).of_fibers ?_
    intro x hx y hy hxy
    obtain ⟨hu,hv⟩ := Prod.mk.inj hxy
    rw [U.parts i x,U.parts i y,hf x hx y hy,hu,hv]
  exact long_count (U.ppos i) hr (h.upper.trans (Nat.mul_le_mul_right _ h.fee_ge)) hh.card

end Layout
end
end Erdos1183.Word
