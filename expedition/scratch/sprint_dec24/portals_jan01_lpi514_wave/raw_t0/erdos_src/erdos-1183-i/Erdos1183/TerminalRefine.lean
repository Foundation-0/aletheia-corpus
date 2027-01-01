import Erdos1183.TerminalSums
import Erdos1183.TerminalAnchor

/-! A noninjective small subgrid in a long product of progressions
either rules out the new direction or increases the length by 3/2. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {S V : Finset ℕ} {a b e y N T M A B : ℕ}

def Rectangle (S : Finset ℕ) (a e y N T : ℕ) : Prop :=
  ∀ j ≤ T, row (a+j*y) e N ⊆ S

def Collision (M e y : ℕ) : Prop :=
  ∃ i ≤ M, ∃ j ≤ M, ∃ p ≤ M, ∃ q ≤ M,
    (i ≠ p ∨ j ≠ q) ∧ i*e+j*y = p*e+q*y

structure GridTests (S : Finset ℕ) (M T A : ℕ) : Prop where
  cap : ∀ e, 0 < e → RowBound S e A
  collide : ∀ a e y, 0 < e → 0 < y → Rectangle S a e y T T → Collision M e y

theorem GridTests.sub (h : GridTests S M T A) (hv : V ⊆ S) : GridTests V M T A := by
  refine ⟨fun e he _ _ hrow => h.cap e he (hrow.trans hv),?_⟩
  intro a e y he hy hgrid
  exact h.collide a e y he hy (fun j hj => (hgrid _ hj).trans hv)

theorem Collision.stride (hc : Collision M e y) (he : 0 < e) :
    ∃ u, 0 < u ∧ u ≤ M ∧ e ∣ u*y ∧ u*y ≤ M*e := by
  obtain ⟨i,hi,j,hj,p,hp,q,hq,hn,heq⟩ := hc
  have hne : j ≠ q := by
    intro h
    subst q
    have := Nat.eq_of_mul_eq_mul_right he (Nat.add_right_cancel heq)
    omega
  have aux : ∀ i j p q : ℕ, p ≤ M → j ≤ M → q < j →
      i*e+j*y = p*e+q*y → ∃ u, 0 < u ∧ u ≤ M ∧ e ∣ u*y ∧ u*y ≤ M*e := by
    intro i j p q hp hj hlt h
    have hx : j*y = q*y + (j-q)*y := by rw [← Nat.add_mul,Nat.add_sub_of_le hlt.le]
    have hh := Nat.mul_le_mul_right e hp
    refine ⟨j-q,by omega,by omega,?_,by omega⟩
    rw [show (j-q)*y = p*e - i*e by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux p q i j hi hq h heq.symm
  · exact aux i j p q hp hj h heq

theorem Rectangle.fine (h : Rectangle S a e y N T) (he : 0 < e)
    (hm : M ≤ N) {u : ℕ} (hu : 0 < u) (ht : u ≤ T)
    (hd : e ∣ u*y) (hs : u*y ≤ M*e) :
    row (a+M*e) (Nat.gcd e y) ((N-M)*(e/Nat.gcd e y)) ⊆ S := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_row.mp hz
  let v := M*e+i*Nat.gcd e y
  have hv : Nat.gcd e y ∣ v :=
    dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (dvd_mul_left _ _)
  obtain ⟨j,hj,heq⟩ := lift_multiple hu hd hv
  have hj' := (Nat.mul_le_mul_right y hj.le).trans hs
  have hv' : j*y ≤ v := hj'.trans (Nat.le_add_right _ _)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hv').mp heq
  rw [Nat.mul_comm e k] at hk
  have hi' := Nat.mul_le_mul_right (Nat.gcd e y) hi
  rw [Nat.mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hi'
  have hsum : M*e+(N-M)*e = N*e := by rw [← Nat.add_mul,Nat.add_sub_of_le hm]
  have hvu : v ≤ N*e := by dsimp [v]; omega
  have hk' : k ≤ N := Nat.le_of_mul_le_mul_right (by omega : k*e ≤ N*e) he
  apply h j (hj.le.trans ht)
  exact mem_row.mpr ⟨k,hk',by rw [Nat.add_assoc,← hk,Nat.add_assoc]⟩

def GoodDirection (e B y : ℕ) : Prop := e ∣ y ∧ y ≤ B*e

theorem GridTests.refine (h : GridTests S M T A) (he : 0 < e) (hy : 0 < y)
    (ht : 0 < T) (hm : 4*M ≤ T) (hn : T ≤ N) (hb : A ≤ T*B)
    (hbad : ¬GoodDirection e B y) (hgrid : Rectangle S a e y N T) :
    ∃ a' e' N', 0 < e' ∧ e' < e ∧ 3*N ≤ 2*N' ∧ row a' e' N' ⊆ S := by
  have hc := h.collide a e y he hy (fun j hj => (row_sub hn).trans (hgrid j hj))
  obtain ⟨u,hu,hu',hd,hs⟩ := hc.stride he
  by_cases hv : e ∣ y
  · obtain ⟨q,hq⟩ := hv
    rw [Nat.mul_comm] at hq
    have hle : y ≤ M*e := (Nat.le_mul_of_pos_left y hu).trans hs
    have hqM : q ≤ M := Nat.le_of_mul_le_mul_right (by omega : q*e ≤ M*e) he
    have hr : row a e (T*q+N) ⊆ S := by
      refine row_columns (show q ≤ N by omega) ?_
      intro i hi
      have h := hgrid i hi
      rwa [hq,← Nat.mul_assoc] at h
    have hcap := h.cap _ he hr
    have hl : q ≤ B := Nat.le_of_mul_le_mul_left (by omega : T*q ≤ T*B) ht
    exact (hbad ⟨⟨q,by rw [hq,Nat.mul_comm]⟩,
      by rw [hq]; exact Nat.mul_le_mul_right _ hl⟩).elim
  have hf := hgrid.fine he (show M ≤ N by omega) hu (by omega) hd hs
  have hg := Nat.gcd_pos_of_pos_left y he
  have hlt : Nat.gcd e y < e := by
    refine lt_of_le_of_ne (Nat.le_of_dvd he (Nat.gcd_dvd_left _ _)) ?_
    intro heq
    exact hv (heq ▸ Nat.gcd_dvd_right e y)
  have h2 : 2 ≤ e/Nat.gcd e y := by
    have hq : 0 < e/Nat.gcd e y := Nat.div_pos hlt.le hg
    by_contra! hn
    have h1 : e/Nat.gcd e y = 1 := by
      generalize e / Nat.gcd e y = b at hq hn ⊢
      omega
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left e y)
    rw [h1,Nat.one_mul] at this
    omega
  have hlen := Nat.mul_le_mul_left (N-M) h2
  exact ⟨_,_,_,hg,hlt,by omega,hf⟩

end Erdos1183.Terminal
