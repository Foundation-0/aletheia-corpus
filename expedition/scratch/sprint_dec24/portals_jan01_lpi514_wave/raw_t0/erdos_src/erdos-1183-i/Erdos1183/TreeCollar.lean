import Erdos1183.TreeClockFlexible

/-! Right extensions at physical sites. Charge all windows within
one width of a quotient boundary. The cost is deterministic and is
summed over starting sites before summing the lengths. -/

namespace Erdos1183.Tree.Collar
open Finset Growth Growth.Design Word Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {x y D K n N b a : ℕ}

def walls (D K N : ℕ) :=
  (range (N+1)).filter fun x => x/D ≠ (x+K)/D

theorem bounds (h : x ∈ walls D K N) (hd : 0 < D) :
    x/D < (N+K)/D ∧ x < D*(x/D+1) ∧ D*(x/D+1) ≤ x+K := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp h
  have hh : x/D+1 ≤ (x+K)/D :=
    lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_add_right _ _)) hx'
  exact ⟨hh.trans (Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.le_of_lt_succ (mem_range.mp hx)) _)),Nat.lt_mul_div_succ x hd,
    (Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_le _ _)⟩

theorem count (hd : 0 < D) (K N : ℕ) : (walls D K N).card ≤ (N+K)/D*K := by
  rw [← (show (range ((N+K)/D) ×ˢ range K).card = (N+K)/D*K by simp)]
  refine card_le_card_of_injOn (fun x => (x/D,D*(x/D+1)-x-1)) ?_ ?_
  · intro x hx
    obtain ⟨hy,h₀,h₁⟩ := bounds hx hd
    exact mem_product.mpr ⟨mem_range.mpr hy,mem_range.mpr (by omega : D*(x/D+1)-x-1 < K)⟩
  intro x hx y hy he
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
  have hx' := (bounds hx hd).2.1
  have hy' := (bounds hy hd).2.1
  rw [← h₀] at h₁ hy'
  omega

def width (n : ℕ) := n+n^4

theorem margin (hn : 2 ≤ n) (hb : n^(b+15) ≤ D) :
    width n * width n * n^(b+2) * (n*(n+1)) ≤ D := by
  have h₀ : width n ≤ 2*n^4 := by
    have := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) n
    unfold width
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₀ h₀))
    (Nat.mul_le_mul_left n (show n+1 ≤ 2*n by omega))).trans ?_
  have h₁ : 8 ≤ n^3 := Nat.pow_le_pow_left hn 3
  calc
    _ = 8*n^(b+12) := by ring
    _ ≤ n^3*n^(b+12) := Nat.mul_le_mul_right _ h₁
    _ = n^(b+15) := by rw [← pow_add];congr 1;omega
    _ ≤ D := hb



theorem total (hn : 2 ≤ n) (hb : n^(b+15) ≤ D) (N : ℕ) :
    (walls D (width n) N).card*n^(b+2)*(n*(n+1)) ≤ N+1 := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hb
  have hw : 0 < width n := by unfold width;omega
  have hx := Nat.div_mul_le_self (N+width n) D
  have hy : N+width n ≤ (N+1)*width n := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hw) _
  apply Nat.le_of_mul_le_mul_right _ hd
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (count hd _ _)))).trans ?_
  let T := width n*n^(b+2)*(n*(n+1))
  calc
    _ = ((N+width n)/D*D)*T := by unfold T; ring
    _ ≤ ((N+1)*width n)*T := Nat.mul_le_mul_right _ (hx.trans hy)
    _ = (N+1)*(width n*width n*n^(b+2)*(n*(n+1))) := by unfold T;ring
    _ ≤ (N+1)*D := Nat.mul_le_mul_left _ (margin hn hb)

theorem steady (hx : x ≤ N) (hh : x ∉ walls D K N)
    (hy : x ≤ y) (ha : y+a ≤ x+K) : (y+a)/D = y/D := by
  have he : x/D = (x+K)/D := by
    by_contra ht
    exact hh (mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩)
  have h₀ : x/D ≤ y/D := Nat.div_le_div_right hy
  have h₁ : (y+a)/D ≤ (x+K)/D := Nat.div_le_div_right ha
  have h₂ : y/D ≤ (y+a)/D := Nat.div_le_div_right (Nat.le_add_right y a)
  omega

end
end Erdos1183.Tree.Collar


