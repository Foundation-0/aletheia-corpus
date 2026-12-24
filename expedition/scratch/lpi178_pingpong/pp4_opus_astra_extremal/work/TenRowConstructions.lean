/-! Ten-row bipartite Ramsey multiplicity: kernel-checked constructions (prototype, Round 1).
  Columns are 10-bit masks of red rows (each has exactly 5 bits). Pure `Init`. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TenRow

def bit (c i : Nat) : Bool := (c >>> i) % 2 == 1
def red (cols : List Nat) (i j : Nat) : Nat := (cols.filter fun c => bit c i && bit c j).length
def blue (cols : List Nat) (i j : Nat) : Nat := (cols.filter fun c => !bit c i && !bit c j).length
def pairs : List (Nat × Nat) := (List.range 10).flatMap fun i => ((List.range 10).filter (i < ·)).map (i, ·)
/-- the 90 red/blue codegrees -/
def prof (cols : List Nat) : List Nat := pairs.flatMap fun p => [red cols p.1 p.2, blue cols p.1 p.2]
def balanced (cols : List Nat) : Bool := cols.all fun c => ((List.range 10).filter (bit c)).length == 5
/-- law profile multiplicities at (q-1, q, q+1, q+2) for n, computed from the closed form -/
def lawCounts (n : Nat) : Nat × Nat × Nat × Nat :=
  let s := 20*n % 90; let r := n % 18
  if n % 2 == 1 && (r == 5 || r == 13) then (if s < 20 then (6, 90-(s+6)-6, s+6, 0) else (0, (90-s)+6, 90-((90-s)+6)-6, 6))
  else if n % 2 == 1 && r == 9 then (10, 90-(s+10)-10, s+10, 0)
  else (0, 90-s, s, 0)
def cnt (l : List Nat) (v : Nat) : Nat := (l.filter (· == v)).length
def fits (n : Nat) (cols : List Nat) : Bool :=
  let q := 20*n/90; let (a,b,c,d) := lawCounts n; let p := prof cols
  cols.length == n && balanced cols && p.length == 90 &&
  (if a == 0 then true else cnt p (q-1) == a) && cnt p q == b && cnt p (q+1) == c && cnt p (q+2) == d &&
  a + b + c + d == 90
def block : List Nat := [647, 59, 355, 835, 205, 565, 421, 601, 409, 286, 110, 214, 906, 690, 812, 852, 744, 496]
theorem block_uniform : prof block = List.replicate 90 4 := by decide
def seed10 : List Nat := [587, 395, 563, 173, 341, 662, 358, 796, 248, 992]
theorem seed10_ok : fits 10 seed10 = true := by decide
def seed11 : List Nat := [31, 775, 211, 357, 569, 713, 110, 426, 850, 412, 692]
theorem seed11_ok : fits 11 seed11 = true := by decide
def seed12 : List Nat := [787, 227, 93, 557, 397, 865, 598, 678, 314, 458, 436, 728]
theorem seed12_ok : fits 12 seed12 = true := by decide
def seed13 : List Nat := [527, 87, 391, 229, 313, 617, 913, 806, 186, 458, 626, 348, 668]
theorem seed13_ok : fits 13 seed13 = true := by decide
def seed14 : List Nat := [583, 283, 555, 179, 205, 421, 849, 118, 902, 458, 316, 668, 872, 752]
theorem seed14_ok : fits 14 seed14 = true := by decide
def seed15 : List Nat := [31, 583, 659, 451, 285, 805, 121, 681, 110, 182, 794, 426, 716, 468, 880]
theorem seed15_ok : fits 15 seed15 = true := by decide
def seed16 : List Nat := [583, 539, 451, 173, 341, 677, 185, 793, 398, 310, 218, 618, 818, 364, 724, 992]
theorem seed16_ok : fits 16 seed16 = true := by decide
def seed17 : List Nat := [551, 583, 91, 403, 301, 453, 793, 233, 689, 398, 182, 810, 714, 370, 124, 668, 852]
theorem seed17_ok : fits 17 seed17 = true := by decide
def seed18 : List Nat := [647, 59, 355, 835, 205, 565, 421, 601, 409, 286, 110, 214, 906, 690, 812, 852, 744, 496]
theorem seed18_ok : fits 18 seed18 = true := by decide
def seed19 : List Nat := [55, 551, 539, 395, 707, 93, 173, 453, 313, 849, 94, 782, 406, 362, 242, 668, 868, 744, 944]
theorem seed19_ok : fits 19 seed19 = true := by decide
def seed20 : List Nat := [47, 327, 179, 899, 565, 229, 357, 601, 409, 793, 62, 654, 790, 218, 362, 866, 716, 468, 936, 752]
theorem seed20_ok : fits 20 seed20 = true := by decide
def seed21 : List Nat := [527, 331, 115, 787, 899, 301, 565, 229, 709, 185, 409, 174, 310, 662, 454, 218, 618, 348, 604, 936, 880]
theorem seed21_ok : fits 21 seed21 = true := by decide
def seed22 : List Nat := [295, 59, 331, 659, 899, 557, 205, 597, 789, 425, 241, 158, 558, 342, 230, 602, 738, 412, 868, 376, 968, 944]
theorem seed22_ok : fits 22 seed22 = true := by decide
def seed23 : List Nat := [271, 527, 651, 307, 211, 61, 213, 341, 793, 425, 737, 865, 110, 566, 406, 838, 122, 458, 690, 668, 236, 932, 856]
theorem seed23_ok : fits 23 seed23 = true := by decide
def seed24 : List Nat := [271, 87, 587, 307, 675, 157, 661, 837, 313, 233, 617, 465, 206, 566, 358, 422, 186, 794, 722, 124, 908, 932, 856, 992]
theorem seed24_ok : fits 24 seed24 = true := by decide
def seed25 : List Nat := [87, 279, 107, 563, 451, 899, 173, 589, 309, 229, 313, 665, 905, 158, 206, 678, 806, 570, 602, 362, 412, 844, 852, 496, 752]
theorem seed25_ok : fits 25 seed25 = true := by decide
def seed26 : List Nat := [527, 327, 91, 179, 179, 611, 157, 109, 789, 421, 809, 457, 913, 302, 654, 342, 710, 570, 426, 962, 124, 820, 740, 472, 856, 752]
theorem seed26_ok : fits 26 seed26 = true := by decide
def seed27 : List Nat := [327, 391, 283, 171, 651, 179, 595, 541, 117, 805, 453, 409, 617, 617, 94, 302, 566, 678, 710, 362, 850, 188, 220, 796, 968, 496, 944]
theorem seed27_ok : fits 27 seed27 = true := by decide

/-! Additivity: codegrees of a concatenation add, so `seed ++ block^m` has profile shifted by `4m`. -/
theorem red_append (a b : List Nat) (i j : Nat) : red (a ++ b) i j = red a i j + red b i j := by
  simp [red, List.filter_append]
theorem blue_append (a b : List Nat) (i j : Nat) : blue (a ++ b) i j = blue a i j + blue b i j := by
  simp [blue, List.filter_append]
theorem block_all4 : pairs.all (fun p => red block p.1 p.2 == 4 && blue block p.1 p.2 == 4) = true := by
  decide

end TenRow
