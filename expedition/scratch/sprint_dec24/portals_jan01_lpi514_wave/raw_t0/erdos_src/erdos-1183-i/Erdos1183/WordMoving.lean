import Erdos1183.WordSource

/-! A repeated coarse key on a row can only move the current
nontrivial slot. The integer quotient at the next band stays fixed. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {M : ℕ}
open Erdos1183.Angle

theorem Q_bound (hd : |x-y| ≤ (M:ℤ)*U.D i) :
    |U.Q i x - U.Q i y| ≤ ((M+1:ℕ):ℤ) := by
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < U.D i by exact_mod_cast U.pos i)
  apply le_trans (floor_move (U.pos i) x y)
  push_cast; linarith only [hd]

theorem Q_distinct (hd : (U.D i:ℤ) ≤ |x-y|) : U.Q i x ≠ U.Q i y := by
  intro he
  have hh : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  have ht : x-y = x%(U.D i:ℤ)-y%(U.D i:ℤ) := by rw [Int.emod_def,Int.emod_def]; unfold Q at he; rw [he]; ring
  have h1 := Int.emod_nonneg x hh.ne'
  have h2 := Int.emod_nonneg y hh.ne'
  have h3 := Int.emod_lt_of_pos x hh
  have h4 := Int.emod_lt_of_pos y hh
  rw [ht] at hd
  exact hd.not_gt (abs_lt.mpr (by constructor <;> omega))

theorem no_jump (hr : M+1 < U.R i)
    (hg : U.P i ≠ 1 → (U.slot i).Separate (M+1))
    (hd : |x-y| ≤ (M:ℤ)*U.D i)
    (hu : U.raw i x = U.raw i y) (hv : U.rough i x = U.rough i y) :
    U.Q i x = U.Q i y := by
  have hb := Q_bound hd
  by_cases hp : U.P i = 1
  · rw [U.raw_eq,U.raw_eq,hp,Nat.cast_one,Int.ediv_one,Int.ediv_one] at hu
    have hmod : U.Q i y ≡ U.Q i x [ZMOD (U.R i:ℤ)] := hu.symm
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hmod)
      (hb.trans_lt (by exact_mod_cast hr)))
  exact hg hp _ _ hv hb

structure Moving (U : Layout) (H i M : ℕ) : Prop where
  room : i+1 < H
  gap : M+1 < U.R (i+1)
  skip : U.P (i+1) ≠ 1 → (U.slot (i+1)).Separate (M+1)
  valid : U.P i ≠ 1 → (U.slot i).Valid M

structure Alias (U : Layout) (i : ℕ) (x y : ℤ) : Prop where
  active : U.P i ≠ 1
  upper : U.Q (i+1) x = U.Q (i+1) y
  rough : U.rough i x = U.rough i y
  same : U.Q i x-U.Q i y = U.val i x-U.val i y
  nonwrap : ¬ (U.P i:ℤ) ∣ U.Q i x-U.Q i y

theorem Moving.detect (h : U.Moving H i M) (ha : a ≤ i)
    (hl : (U.D i:ℤ) ≤ |x-y|) (hu : |x-y| ≤ (M:ℤ)*U.D (i+1))
    (he : U.V H a i x = U.V H a i y) : U.Alias i x y := by
  have ht := key_eq.mp he
  have hb := h.room
  have hr := ht.raw i ha (by omega)
  have hf := no_jump h.gap h.skip hu (ht.raw (i+1) (by omega) hb)
    (ht.rough (i+1) (by omega) hb)
  have hs : U.Q i x-U.Q i y = U.val i x-U.val i y := by
    rw [U.parts i x,U.parts i y,hr,hf,add_sub_add_right_eq_sub]
  have hn : ¬ (U.P i:ℤ) ∣ U.Q i x-U.Q i y := by
    intro hd
    rw [hs] at hd
    have hz := Int.eq_zero_of_abs_lt_dvd hd (change_bound (U.ppos i) (U.D i) x y)
    exact Q_distinct hl (sub_eq_zero.mp (hs.trans hz))
  exact ⟨fun hp => hn (by rw [hp,Nat.cast_one]; exact one_dvd _),hf,
    ht.rough i ha (by omega),hs,hn⟩

theorem plus_V (h : U.plus H a i x = U.plus H a i y) : U.V H a i x = U.V H a i y :=
  key_eq.mpr ((key_eq.mp h).mono le_rfl (Nat.le_succ _) le_rfl)

theorem later (h : U.V H a i x = U.V H a i y) (hc : a ≤ c) (hj : i < j) :
    U.plus H c j x = U.plus H c j y :=
  key_eq.mpr ((key_eq.mp h).mono hc hj le_rfl)

end Layout
end
end Erdos1183.Word
