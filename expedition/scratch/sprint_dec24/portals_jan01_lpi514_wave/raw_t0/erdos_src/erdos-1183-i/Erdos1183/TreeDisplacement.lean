import Erdos1183.TreeMove
import Erdos1183.TreeProject

/-! Fixed projected weights determine at most one integer displacement.
The common required rank may vary between times and cancels inside
each compared pair. -/

namespace Erdos1183.Tree.Angle
open Finset Row Slot
open scoped Classical BigOperators

variable {m a L w R : ℕ} [NeZero R] {banned : Finset ℕ}
    {U : Data a m L w R banned} {D T A : ℕ} {B τ x y x' y' : ℤ} {r r' : Motion}

structure Geometry (U : Data a m L w R banned) (D T A : ℕ) (B : ℤ) : Prop where
  fine : 0 < L
  wide : 2*L ≤ w
  positive : 0 < B
  small : 2*B < (radix U.prime : ℤ)
  place : 0 < D
  threshold : D ≤ T
  movement : D*radix U.prime ≤ (gapSize (radix U.prime) U.q w m + 1)*T
  unique : 2*((A+1)*T) + 2*D ≤ D * gapSize (radix U.prime) U.q w m

theorem Motion.Witness.error (h : Motion.Witness U D B τ x y r) (hd : 0 < D) :
    |(x-y)-D*r.g| ≤ D := by
  have hd' : 0 < (D : ℤ) := by exact_mod_cast hd
  have hx := Int.emod_add_mul_ediv (x+τ) (D:ℤ)
  have hy := Int.emod_add_mul_ediv (y+τ) (D:ℤ)
  have hx1 := Int.emod_nonneg (x+τ) hd'.ne'
  have hx2 := Int.emod_lt_of_pos (x+τ) hd'
  have hy1 := Int.emod_nonneg (y+τ) hd'.ne'
  have hy2 := Int.emod_lt_of_pos (y+τ) hd'
  rw [h.travel,mul_sub,abs_le]
  omega

theorem Geometry.agree (h : Geometry U D T A B)
    (h1 : Motion.Witness U D B τ x y r) (h2 : Motion.Witness U D B τ x' y' r')
    (he : |(x-y)-(x'-y')| ≤ ((2*((A+1)*T) : ℕ) : ℤ)) : r = r' := by
  apply h1.unique h2 h.fine h.wide h.small
  have hu : |D*(r.g-r'.g)| ≤ ((2*((A+1)*T)+2*D : ℕ) : ℤ) := by
    have h3 := h1.error h.place
    have h4 := h2.error h.place
    rw [abs_le] at h3 h4 he
    rw [mul_sub,abs_le]
    omega
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg D),← Int.natCast_natAbs] at hu
  apply Nat.le_of_mul_le_mul_left _ h.place
  exact le_trans (by exact_mod_cast hu) h.unique

theorem Geometry.agree_of_close (h : Geometry U D T A B)
    (h1 : Motion.Witness U D B τ x y r) (h2 : Motion.Witness U D B τ x' y' r')
    (he : |(x-y)-(x'-y')| + 2*(D:ℤ) ≤ (D:ℤ) * gapSize (radix U.prime) U.q w m) :
    r = r' := by
  apply h1.unique h2 h.fine h.wide h.small
  have hu : |D*(r.g-r'.g)| ≤ (D:ℤ) * gapSize (radix U.prime) U.q w m := by
    have h3 := h1.error h.place
    have h4 := h2.error h.place
    rw [abs_le] at h3 h4
    have h5 := abs_le.mp (le_sub_iff_add_le.mpr he)
    rw [mul_sub,abs_le]
    omega
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg D),← Int.natCast_natAbs] at hu
  apply Nat.le_of_mul_le_mul_left _ h.place
  exact_mod_cast hu

variable {S : Axis} {base j p p' : ℕ}

def Realized (U : Data a m L w R banned) (D T A : ℕ) (B τ : ℤ)
    (S : Axis) (base j p p' : ℕ) (r : Motion) : Prop :=
  ∃ t ≤ S.h, S.groupAt t = j ∧ ∃ u v : ℕ, S.Inside base A T t p u ∧
    S.Inside base A T t p' v ∧ Motion.Witness U D B τ v u r

theorem Realized.unique (h : Realized U D T A B τ S base j p p' r)
    (h' : Realized U D T A B τ S base j p p' r') (hg : Geometry U D T A B) : r = r' := by
  obtain ⟨t,_,_,u,v,hu,hv,h1⟩ := h
  obtain ⟨s,_,_,u',v',hu',hv',h2⟩ := h'
  apply hg.agree h1 h2
  unfold Axis.Inside at hu hv hu' hv'
  rw [abs_le]
  omega

theorem Realized.valid (h : Realized U D T A B τ S base j p p' r) (hg : Geometry U D T A B) :
    r.Valid D T (radix U.prime) B := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h
  exact he.valid hg.place hg.movement

noncomputable def one (F : Motion → Prop) : Finset Motion :=
  if h : ∃ r, F r then {h.choose} else ∅

theorem one_card (F : Motion → Prop) : (one F).card ≤ 1 := by
  unfold one
  split <;> simp

theorem one_true {F : Motion → Prop} (h : r ∈ one F) : F r := by
  unfold one at h
  split at h
  · next he =>
      rw [mem_singleton] at h
      exact h.symm ▸ he.choose_spec
  · exact (notMem_empty _ h).elim

variable {names : ℕ → Finset ℕ}

noncomputable def motions (U : Data a m L w R banned) (D T A : ℕ) (B τ : ℤ)
    (S : Axis) (base : ℕ) (names : ℕ → Finset ℕ) (j p : ℕ) :=
  (names j).biUnion fun p' => one (Realized U D T A B τ S base j p p')

theorem motions_card :
    (motions U D T A B τ S base names j p).card ≤ (names j).card := by
  simpa only [motions,Nat.mul_one] using (union_cost (names j)
    (fun p' => one (Realized U D T A B τ S base j p p')) (fun _ _ => one_card _))

theorem motions_valid (hg : Geometry U D T A B)
    (h : r ∈ motions U D T A B τ S base names j p) :
    r.Valid D T (radix U.prime) B := by
  obtain ⟨_,_,hr⟩ := mem_biUnion.mp h
  exact Realized.valid (one_true hr) hg

theorem Realized.mem (h : Realized U D T A B τ S base j p p' r)
    (hg : Geometry U D T A B) (hn : p' ∈ names j) :
    r ∈ motions U D T A B τ S base names j p := by
  refine mem_biUnion.mpr ⟨_,hn,?_⟩
  have hx : ∃ s, Realized U D T A B τ S base j p p' s := ⟨r,h⟩
  rw [one,dite_eq_left hx,mem_singleton]
  exact h.unique hx.choose_spec hg

end Erdos1183.Tree.Angle

