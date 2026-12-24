import EvenRows
namespace EvenRows.Ten
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def base (n : Nat) := 4*n/18 - (if n%18 = 5 ∨ n%18 = 9 then 1 else 0)
def extra (n : Nat) := if n%18 = 5 then 16 else if n%18 = 9 then 10 else if n%18 = 13 then 6 else 0
def score (n t : Nat) := value 5 n (base n) (extra n) t

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    score n t ≤ copies 5 t x ∧
    (profile 5 n (base n) (extra n) x → copies 5 t x = score n t) := by
  apply universal _ _ _ _ _ _ _ _ hn
  · rw [show slots 5 = 90 by decide, show massK 5 = 20 by decide]
    unfold base
    split <;> omega
  · rw [show slots 5 = 90 by decide, show massK 5 = 20 by decide]
    unfold extra bump base
    repeat' first | omega | split

def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [
    [587, 395, 563, 173, 341, 662, 358, 796, 248, 992],
    [31, 775, 211, 357, 569, 713, 110, 426, 850, 412, 692],
    [787, 227, 93, 557, 397, 865, 598, 678, 314, 458, 436, 728],
    [527, 87, 391, 229, 313, 617, 913, 806, 186, 458, 626, 348, 668],
    [583, 283, 555, 179, 205, 421, 849, 118, 902, 458, 316, 668, 872, 752],
    [31, 583, 659, 451, 285, 805, 121, 681, 110, 182, 794, 426, 716, 468, 880],
    [583, 539, 451, 173, 341, 677, 185, 793, 398, 310, 218, 618, 818, 364, 724, 992],
    [551, 583, 91, 403, 301, 453, 793, 233, 689, 398, 182, 810, 714, 370, 124, 668, 852],
    [647, 59, 355, 835, 205, 565, 421, 601, 409, 286, 110, 214, 906, 690, 812, 852, 744, 496],
    [55, 551, 539, 395, 707, 93, 173, 453, 313, 849, 94, 782, 406, 362, 242, 668, 868, 744, 944],
    [47, 327, 179, 899, 565, 229, 357, 601, 409, 793, 62, 654, 790, 218, 362, 866, 716, 468, 936, 752],
    [527, 331, 115, 787, 899, 301, 565, 229, 709, 185, 409, 174, 310, 662, 454, 218, 618, 348, 604, 936, 880],
    [295, 59, 331, 659, 899, 557, 205, 597, 789, 425, 241, 158, 558, 342, 230, 602, 738, 412, 868, 376, 968, 944],
    [271, 527, 651, 307, 211, 61, 213, 341, 793, 425, 737, 865, 110, 566, 406, 838, 122, 458, 690, 668, 236, 932, 856],
    [271, 87, 587, 307, 675, 157, 661, 837, 313, 233, 617, 465, 206, 566, 358, 422, 186, 794, 722, 124, 908, 932, 856, 992],
    [87, 279, 107, 563, 451, 899, 173, 589, 309, 229, 313, 665, 905, 158, 206, 678, 806, 570, 602, 362, 412, 844, 852, 496, 752],
    [527, 327, 91, 179, 179, 611, 157, 109, 789, 421, 809, 457, 913, 302, 654, 342, 710, 570, 426, 962, 124, 820, 740, 472, 856, 752],
    [327, 391, 283, 171, 651, 179, 595, 541, 117, 805, 453, 409, 617, 617, 94, 302, 566, 678, 710, 362, 850, 188, 220, 796, 968, 496, 944]]
  data[n-10]!.map Nat.testBit

theorem starts : ∀ i : Fin 18, profile 5 (i.val+10) (base (i.val+10)) (extra (i.val+10))
    (seed (i.val+10)) := by decide +kernel

def build (n : Nat) : Grid :=
  if n < 28 then seed n else seed 18 ++ build (n-18)

theorem good (n : Nat) (h : 10 ≤ n) : profile 5 n (base n) (extra n) (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · have z := starts ⟨n-10, by omega⟩
      simpa [Nat.sub_add_cancel h] using z
    · have z := extend (r := 18) (d := 4) (y := seed 18)
        (ih (n-18) (by omega) (by omega)) (by decide) (by decide +kernel) (by decide)
      have a : base (18+(n-18)) = 4 + base (n-18) := by
        unfold base
        rw [Nat.add_mod_left]
        split <;> omega
      have b : extra (18+(n-18)) = extra (n-18) := by unfold extra; rw [Nat.add_mod_left]
      rwa [← a, ← b, Nat.add_sub_of_le (show 18 ≤ n by omega)] at z

/-- The very same colouring attains the minimum at every target size t+2. -/
theorem exactTen (n t : Nat) (h : 10 ≤ n) :
    (build n).length = n ∧ copies 5 t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies 5 t x := by
  have p := good n h
  have l := p
  simp only [profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (law n t _ l.1.1.1).2 p, fun x hx => (law n t x hx).1⟩

#print axioms exactTen
end EvenRows.Ten
