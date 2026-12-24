import EvenRowBipartiteRamsey

namespace EvenRows.Fourteen
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

/-- The same anchor and gain as in the universal formula, in period-26 coordinates. -/
def base (n : Nat) := 3*n/13 - (if n%26 = 5 ∨ n%26 = 9 ∨ n%26 = 13 then 1 else 0)
def extra (n : Nat) := if n%26 = 5 then 36 else if n%26 = 9 then 28 else if n%26 = 13 then 22
  else if n%26 = 17 then 14 else if n%26 = 21 then 8 else 0

theorem parameters (n : Nat) : anchor 7 n = base n ∧ gain 7 n (base n) = extra n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 26
    · exact (show ∀ i : Fin 26, anchor 7 i.val = base i.val ∧
        gain 7 i.val (base i.val) = extra i.val by decide +kernel) ⟨n, hn⟩
    let m := n-26
    obtain ⟨ha, he⟩ := ih m (by omega)
    have b : base (26+m) = 6 + base m := by
      unfold base
      rw [Nat.add_mod_left]
      split <;> omega
    have e : extra (26+m) = extra m := by unfold extra; rw [Nat.add_mod_left]
    rw [show n = 26+m by omega, b, e, ← he]
    constructor
    · rw [← ha]
      unfold anchor
      rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      dsimp only
      split <;> split <;> omega
    · unfold gain bump
      rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      simp only [show (26+m)%2 = m%2 by omega,
        show (6+base m+1)%2 = (base m+1)%2 by omega]
      split <;> omega

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    formula 7 n t ≤ copies 7 t x ∧
    (profile 7 n (base n) (extra n) x → copies 7 t x = formula 7 n t) := by
  have h := formulaBound 7 n t x hn
  rw [lawProfile, (parameters n).1, (parameters n).2] at h
  exact h

/-- The entry in position three starts at 43 instead of 17. -/
def width (i : Nat) := if i = 3 then 43 else i+14

def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [
    [3367,6734,13341,10426,4596,9065,1747,12963,9670,2957,5914,11828,7400,14673],
    [11287,6318,12636,8889,1522,2917,5707,12583,8910,1437,2874,5748,11369,6355,16256],
    [127,10407,4558,8989,1722,3444,6761,13395,5923,11846,7309,14618,12980,9704,3025,16256],
    [127,10511,4766,9532,2808,5489,10851,5319,7207,14414,12445,8634,1012,1897,3667,1927,3854,7708,15416,14576,12769,9155,4507,9014,1772,3417,6707,13414,10445,12843,9430,2477,4954,9781,3306,6485,13961,11666,7076,14152,11921,7586,15172],
    [8647,859,3379,12963,7363,10397,5901,3685,12409,6206,1694,9326,15110,4596,3048,15752,10160,15952],
    [8903,4555,11787,883,6323,1261,2861,5685,10645,13401,8318,12590,3414,6022,3258,6748,10136,15072,15712],
    [14272,12192,8032,15000,3420,1274,2790,12630,4526,8766,505,1941,4725,10445,13357,7315,10547,6923,9803,15367],
    [3623,5453,8987,4551,8861,3243,9427,2485,4841,14449,16129,14478,4918,9836,3418,13366,10604,6746,9186,3796,5560],
    [127,11399,6542,13084,9912,3568,7009,13891,939,1878,3629,7258,14389,12522,8661,6803,13606,10956,5529,11058,5860,11593],
    [127,127,1703,3406,6685,13370,10484,4585,9043,3747,7494,14861,13466,10676,5096,10065,14627,12998,9613,2970,5940,11880,7377],
    [16256,16192,4064,7736,4600,9460,8666,12902,9014,5294,3358,2654,10361,11413,4821,1869,14381,941,2531,6803,5427,9867,13387,14599],
    [15968,15640,12536,1016,3044,1882,9670,5782,6710,12590,3246,10334,3257,10645,5333,9013,6733,9805,5421,3427,12515,6483,9779,10891,5003],
    [16256,15968,15640,12536,1016,3044,1882,9670,5782,6710,12590,3246,10334,3257,10645,5333,9013,6733,9805,5421,3427,12515,6483,9779,10891,5003],
    [16256,15968,15640,12536,1016,3044,1882,9670,5782,6710,12590,3246,10334,3257,10645,5333,9013,6733,9805,5421,3427,12515,6483,9779,10891,5003,127],
    [16256,16256,15968,4048,5496,2552,9068,8442,5350,998,3638,14366,13342,926,1721,4949,9429,10421,6349,6701,9517,12707,12883,6451,5771,10827,3403,11527],
    [127,2447,4894,9788,3320,6513,12899,9415,11307,6358,12589,8922,1461,2922,5717,3859,7718,15436,14489,12722,9188,1993,5795,11590,6797,13594,10932,5608,11089],
    [9487,2718,5436,10872,5361,10595,4807,8871,1486,2845,5690,11380,6377,12627,14363,12470,8684,985,1843,3686,7245,11413,6570,13140,9897,3538,6949,13898,16256,16256],
    [16256,16256,15968,14456,3448,1528,9116,4954,9062,12502,5302,6318,2670,3614,9502,4793,997,3669,6485,10421,9421,5677,12589,1507,4819,9779,10547,2955,13387,10443,7431],
    [16256,16256,15968,8016,10616,12536,1528,3308,4794,2918,8934,8662,5422,7198,9758,2846,2745,6357,1749,10805,12597,1933,4941,13357,1955,4579,9555,7219,10635,11339,12875,14471],
    [16256,15968,15640,12536,10488,1016,5092,1882,9670,3494,9814,12854,6446,9326,6686,6302,1465,10901,5461,2901,5301,12621,10445,9773,3629,2915,4835,3283,12595,10547,5771,9099,7243],
    [16256,16256,15968,15448,12664,1528,1016,3044,2970,10054,4966,6358,3382,12462,9390,7198,8798,1721,10901,5525,4821,9781,9549,10445,6701,6445,5347,3299,10579,12851,10547,5899,12683,3659],
    [16256,16256,15968,15448,12728,2552,1016,1908,2746,3430,9062,12502,6350,5294,12830,3614,9502,9337,1941,6485,4821,10421,9421,10797,6701,5421,5347,8931,3667,7219,12595,1931,10571,4939,10631],
    [16256,16256,16192,15968,6584,12536,3320,1016,2548,1882,1958,3430,1750,8878,12398,11294,6686,12574,9785,5781,9045,10453,5429,2893,5325,10797,5421,4835,8675,12627,11315,6707,9611,2955,7243,14471],
    [16256,16192,15776,12920,12920,10488,2552,5788,1498,2918,9446,8934,6806,5462,5422,2862,14366,11294,1465,1765,9109,9557,2901,6325,3661,12493,7213,12589,4579,6355,11315,9779,4915,3723,9099,5707,10571],
    [16256,16256,16192,8032,14520,9464,1528,1016,12956,2906,10854,9446,4582,10582,4822,5422,3246,5662,10526,889,1957,3733,9557,6357,12597,9805,6349,10797,6445,2787,3475,11315,12851,5683,12683,9099,13387,7243],
    [14411,4339,5717,10693,3907,11384,5096,1742,8566,1341,2745,8751,13705,6430,7334,16160,14996,10130,3623,5453,8987,4551,8861,3243,9427,2485,4841,14449,16129,14478,4918,9836,3418,13366,10604,6746,9186,3796,5560]]
  data[(n-14)%26]!.map Nat.testBit

theorem starts : ∀ i : Fin 26, profile 7 (width i.val) (base (width i.val)) (extra (width i.val))
    (seed (width i.val)) := by decide +kernel

def build (n : Nat) : Grid :=
  if n < 40 ∨ n = 43 then seed n else seed 26 ++ build (n-26)

theorem good (n : Nat) (h : 14 ≤ n) (hne : n ≠ 17) :
    profile 7 n (base n) (extra n) (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · have z := starts ⟨(n-14)%26, Nat.mod_lt _ (by decide)⟩
      have e : width ((n-14)%26) = n := by unfold width; split <;> omega
      simpa only [e] using z
    · have z := extend (r := 26) (d := 6) (y := seed 26)
        (ih (n-26) (by omega) (by omega) (by omega)) (by decide) (by decide +kernel) (by decide)
      have a : base (26+(n-26)) = 6 + base (n-26) := by
        unfold base
        rw [Nat.add_mod_left]
        split <;> omega
      have b : extra (26+(n-26)) = extra (n-26) := by unfold extra; rw [Nat.add_mod_left]
      rwa [← a, ← b, Nat.add_sub_of_le (show 26 ≤ n by omega)] at z

/-- A common minimizer at every target size t+2, with width 17 excluded. -/
theorem exactFourteen (n t : Nat) (h : 14 ≤ n) (hne : n ≠ 17) :
    (build n).length = n ∧ copies 7 t (build n) = formula 7 n t ∧
    ∀ x : Grid, x.length = n → formula 7 n t ≤ copies 7 t x := by
  have p := good n h hne
  have l := p
  simp only [profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (law n t _ l.1.1.1).2 p, fun x hx => (law n t x hx).1⟩

theorem optimal_iff (n : Nat) (h : 14 ≤ n) (hne : n ≠ 17) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies 7 0 x ≤ copies 7 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies 7 t x ≤ copies 7 t y) := by
  refine ⟨fun H => ?_, fun H => H 0⟩
  obtain ⟨l,e,lb⟩ := exactFourteen n 0 h hne
  have p := H _ l
  rw [e] at p
  have hp : 0 < anchor 7 n := by
    rw [(parameters n).1]
    unfold base
    split <;> omega
  have eq := (all_iff_rectangles 7 n hp x hx).2 (Nat.le_antisymm p (lb x hx))
  intro t y hy
  rw [eq t]
  exact (formulaBound 7 n t y hy).1

end EvenRows.Fourteen
