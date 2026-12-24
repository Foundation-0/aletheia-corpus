import EvenRowBipartiteRamsey

namespace EvenRows.Fourteen
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

def base (n : Nat) := 3*n/13 - (if n%26 = 5 ∨ n%26 = 9 ∨ n%26 = 13 then 1 else 0)
def extra (n : Nat) := if n%26 = 5 then 36 else if n%26 = 9 then 28 else if n%26 = 13 then 22
  else if n%26 = 17 then 14 else if n%26 = 21 then 8 else 0
def score (n t : Nat) := value 7 n (base n) (extra n) t

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    score n t ≤ copies 7 t x ∧
    (profile 7 n (base n) (extra n) x → copies 7 t x = score n t) := by
  apply universal _ _ _ _ _ _ _ _ hn
  · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    unfold base
    split <;> omega
  · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    unfold extra bump base
    repeat' first | omega | split

/-- First width of each residue class modulo 26 that carries a seed. -/
def start (r : Nat) : Nat := [26, 79, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 64, 65, 66, 41, 42, 43, 44, 45, 20, 47, 74, 49, 24, 25][r]!

/-- Seed colourings indexed by residue; the residue-0 seed is the uniform block. -/
def table : List (List Nat) := [
    [16256,  15968,  15640,  12536,  1016,  3044,  1882,  9670,  5782,  6710,  12590,  3246,  10334,  3257,  10645,  5333,  9013,  6733,  9805,  5421,  3427,  12515,  6483,  9779,  10891,  5003],
    [9487,  2718,  5436,  10872,  5361,  10595,  4807,  8871,  1486,  2845,  5690,  11380,  6377,  12627,  14363,  12470,  8684,  985,  1843,  3686,  7245,  11413,  6570,  13140,  9897,  3538,  6949,  13898,  16256,  16256,  14897,  15472,  16144,  13874,  7736,  11828,  16032,  11105,  14690,  14618,  13342,  5788,  1717,  3809,  2670,  10668,  14471,  12505,  5461,  2002,  1835,  4972,  2486,  11403,  12877,  4596,  3475,  9803,  4903,  2298,  11533,  12998,  4537,  3159,  10184,  7050,  8255,  7372,  9109,  5347,  2905,  9574,  6791,  8441,  7493,  9170,  5419,  2654,  9644],
    [16256,  16256,  15968,  4048,  5496,  2552,  9068,  8442,  5350,  998,  3638,  14366,  13342,  926,  1721,  4949,  9429,  10421,  6349,  6701,  9517,  12707,  12883,  6451,  5771,  10827,  3403,  11527],
    [127,  2447,  4894,  9788,  3320,  6513,  12899,  9415,  11307,  6358,  12589,  8922,  1461,  2922,  5717,  3859,  7718,  15436,  14489,  12722,  9188,  1993,  5795,  11590,  6797,  13594,  10932,  5608,  11089],
    [9487,  2718,  5436,  10872,  5361,  10595,  4807,  8871,  1486,  2845,  5690,  11380,  6377,  12627,  14363,  12470,  8684,  985,  1843,  3686,  7245,  11413,  6570,  13140,  9897,  3538,  6949,  13898,  16256,  16256],
    [16256,  16256,  15968,  14456,  3448,  1528,  9116,  4954,  9062,  12502,  5302,  6318,  2670,  3614,  9502,  4793,  997,  3669,  6485,  10421,  9421,  5677,  12589,  1507,  4819,  9779,  10547,  2955,  13387,  10443,  7431],
    [16256,  16256,  15968,  8016,  10616,  12536,  1528,  3308,  4794,  2918,  8934,  8662,  5422,  7198,  9758,  2846,  2745,  6357,  1749,  10805,  12597,  1933,  4941,  13357,  1955,  4579,  9555,  7219,  10635,  11339,  12875,  14471],
    [16256,  15968,  15640,  12536,  10488,  1016,  5092,  1882,  9670,  3494,  9814,  12854,  6446,  9326,  6686,  6302,  1465,  10901,  5461,  2901,  5301,  12621,  10445,  9773,  3629,  2915,  4835,  3283,  12595,  10547,  5771,  9099,  7243],
    [16256,  16256,  15968,  15448,  12664,  1528,  1016,  3044,  2970,  10054,  4966,  6358,  3382,  12462,  9390,  7198,  8798,  1721,  10901,  5525,  4821,  9781,  9549,  10445,  6701,  6445,  5347,  3299,  10579,  12851,  10547,  5899,  12683,  3659],
    [16256,  16256,  15968,  15448,  12728,  2552,  1016,  1908,  2746,  3430,  9062,  12502,  6350,  5294,  12830,  3614,  9502,  9337,  1941,  6485,  4821,  10421,  9421,  10797,  6701,  5421,  5347,  8931,  3667,  7219,  12595,  1931,  10571,  4939,  10631],
    [16256,  16256,  16192,  15968,  6584,  12536,  3320,  1016,  2548,  1882,  1958,  3430,  1750,  8878,  12398,  11294,  6686,  12574,  9785,  5781,  9045,  10453,  5429,  2893,  5325,  10797,  5421,  4835,  8675,  12627,  11315,  6707,  9611,  2955,  7243,  14471],
    [16256,  16192,  15776,  12920,  12920,  10488,  2552,  5788,  1498,  2918,  9446,  8934,  6806,  5462,  5422,  2862,  14366,  11294,  1465,  1765,  9109,  9557,  2901,  6325,  3661,  12493,  7213,  12589,  4579,  6355,  11315,  9779,  4915,  3723,  9099,  5707,  10571],
    [14272,  12192,  8032,  15000,  3420,  1274,  2790,  12630,  4526,  8766,  505,  1941,  4725,  10445,  13357,  7315,  10547,  6923,  9803,  15367,  2363,  1912,  4286,  9323,  2727,  14659,  3861,  14744,  13082,  5689,  7338,  1507,  2263,  10573,  11060,  9526,  8859,  6761,  7462,  9619,  2777,  6508,  5909,  15512,  2024,  4342,  9295,  10917,  15170,  4565,  11356,  9132,  12914,  5647,  15521,  4034,  9102,  12913,  7694,  13729,  3794,  4557,  11380,  14020],
    [14272,  12192,  8032,  15000,  3420,  1274,  2790,  12630,  4526,  8766,  505,  1941,  4725,  10445,  13357,  7315,  10547,  6923,  9803,  15367,  6761,  6761,  6761,  6926,  7221,  12505,  939,  3436,  13936,  10947,  14996,  6547,  5517,  9529,  9450,  9062,  3670,  11787,  14382,  4215,  733,  3000,  7648,  14145,  10932,  6610,  6021,  11545,  13482,  8551,  1630,  11940,  14674,  5767,  10525,  5306,  8677,  1882,  13070,  3127,  12508,  947,  3532,  14128,  11459],
    [16256,  16192,  4064,  7736,  4600,  9460,  8666,  12902,  9014,  5294,  3358,  2654,  10361,  11413,  4821,  1869,  14381,  941,  2531,  6803,  5427,  9867,  13387,  14599,  6362,  2001,  13962,  5462,  8946,  7876,  5683,  4345,  3992,  13699,  9310,  998,  15968,  6679,  12700,  9652,  11430,  3175,  2667,  6985,  13081,  14513,  3229,  1451,  11594,  9031,  12908,  6964,  7536,  10899,  5325,  1850,  14786,  9813,  4782,  13605,  10302,  2533,  11817,  6415,  8569,  11148],
    [16256,  16256,  15968,  15640,  14456,  12536,  3320,  1016,  9188,  5466,  12998,  3494,  4966,  2902,  9526,  6318,  9326,  9758,  3614,  6302,  953,  3733,  10581,  5461,  5333,  12469,  2893,  10445,  9773,  5677,  6445,  3299,  1507,  8915,  10803,  6707,  12595,  9611,  5003,  5707,  10571],
    [4279,  8558,  733,  1339,  2678,  5229,  10331,  10407,  4558,  8989,  1722,  3444,  6761,  13395,  1927,  3854,  7708,  15416,  14576,  12769,  9155,  14855,  13454,  10652,  5048,  10096,  3809,  7491,  6443,  12886,  9389,  2522,  4917,  9834,  3285,  12041,  7826,  15652,  15048,  13713,  11170,  6084],
    [127,  10511,  4766,  9532,  2808,  5489,  10851,  5319,  7207,  14414,  12445,  8634,  1012,  1897,  3667,  1927,  3854,  7708,  15416,  14576,  12769,  9155,  4507,  9014,  1772,  3417,  6707,  13414,  10445,  12843,  9430,  2477,  4954,  9781,  3306,  6485,  13961,  11666,  7076,  14152,  11921,  7586,  15172],
    [127,  5391,  10782,  5308,  10616,  4849,  9571,  2759,  919,  1838,  3676,  7225,  14450,  12517,  8651,  9371,  2486,  4972,  9817,  3251,  6502,  12877,  10019,  3782,  7437,  14874,  13492,  10728,  5073,  14883,  13510,  10637,  5018,  10036,  3816,  7505,  10645,  5034,  10068,  3753,  7506,  14885,  13514,  16256],
    [127,  127,  127,  2455,  4910,  9820,  3257,  6514,  12901,  9419,  9991,  3726,  7452,  14904,  13552,  10721,  5059,  12443,  8630,  1004,  1881,  3635,  7270,  14413,  10019,  3782,  7437,  14874,  13492,  10728,  5073,  13603,  10950,  5517,  11034,  5812,  11624,  6865,  10645,  5034,  10068,  3753,  7506,  14885,  13514],
    [14272,  12192,  8032,  15000,  3420,  1274,  2790,  12630,  4526,  8766,  505,  1941,  4725,  10445,  13357,  7315,  10547,  6923,  9803,  15367],
    [127,  1615,  1615,  1335,  487,  487,  15367,  6299,  10451,  7315,  13091,  6019,  12573,  13341,  6925,  10917,  15429,  8889,  3641,  11561,  5065,  10865,  9169,  7521,  10526,  10894,  13078,  11430,  6746,  1946,  12522,  6570,  11594,  6770,  10034,  13922,  5308,  12908,  2988,  6516,  5812,  12756,  3796,  4036,  3448,  9688,  13544],
    [15968,  15640,  12536,  1016,  3044,  1882,  9670,  5782,  6710,  12590,  3246,  10334,  3257,  10645,  5333,  9013,  6733,  9805,  5421,  3427,  12515,  6483,  9779,  10891,  5003,  12162,  14240,  8065,  16192,  15748,  15240,  16016,  10915,  9953,  1989,  5964,  7452,  14618,  14514,  10476,  8861,  1754,  1846,  5419,  6513,  14407,  11309,  8665,  4822,  3630,  9529,  4563,  6758,  11339,  8692,  4751,  3704,  9495,  4586,  6709,  3285,  9038,  5308,  2843,  13426,  2471,  12905,  3290,  9014,  5291,  2929,  13383,  2540,  12829],
    [8255,  254,  381,  635,  1143,  2159,  4191,  8591,  926,  1852,  3704,  7281,  14435,  12487,  3719,  7438,  14876,  13496,  10736,  5089,  10051,  3475,  6950,  13900,  11417,  6578,  13156,  9929,  11027,  5798,  11596,  6809,  13618,  10980,  5577,  5909,  11818,  7380,  14633,  13010,  9637,  3018,  14869,  13482,  10708,  5033,  10066,  3749,  7498],
    [16256,  16192,  4064,  7736,  4600,  9460,  8666,  12902,  9014,  5294,  3358,  2654,  10361,  11413,  4821,  1869,  14381,  941,  2531,  6803,  5427,  9867,  13387,  14599],
    [15968,  15640,  12536,  1016,  3044,  1882,  9670,  5782,  6710,  12590,  3246,  10334,  3257,  10645,  5333,  9013,  6733,  9805,  5421,  3427,  12515,  6483,  9779,  10891,  5003]]

def seed (r : Nat) : Grid := table[r]!.map Nat.testBit

theorem start0 : start 0 % 26 = 0 ∧ 20 ≤ start 0 ∧ start 0 ≤ 0 + 52 ∧
    profile 7 (start 0) (base (start 0)) (extra (start 0)) (seed 0) := by decide +kernel
theorem start1 : start 1 % 26 = 1 ∧ 20 ≤ start 1 ∧ start 1 ≤ 1 + 52 ∧
    profile 7 (start 1) (base (start 1)) (extra (start 1)) (seed 1) := by decide +kernel
theorem start2 : start 2 % 26 = 2 ∧ 20 ≤ start 2 ∧ start 2 ≤ 2 + 52 ∧
    profile 7 (start 2) (base (start 2)) (extra (start 2)) (seed 2) := by decide +kernel
theorem start3 : start 3 % 26 = 3 ∧ 20 ≤ start 3 ∧ start 3 ≤ 3 + 52 ∧
    profile 7 (start 3) (base (start 3)) (extra (start 3)) (seed 3) := by decide +kernel
theorem start4 : start 4 % 26 = 4 ∧ 20 ≤ start 4 ∧ start 4 ≤ 4 + 52 ∧
    profile 7 (start 4) (base (start 4)) (extra (start 4)) (seed 4) := by decide +kernel
theorem start5 : start 5 % 26 = 5 ∧ 20 ≤ start 5 ∧ start 5 ≤ 5 + 52 ∧
    profile 7 (start 5) (base (start 5)) (extra (start 5)) (seed 5) := by decide +kernel
theorem start6 : start 6 % 26 = 6 ∧ 20 ≤ start 6 ∧ start 6 ≤ 6 + 52 ∧
    profile 7 (start 6) (base (start 6)) (extra (start 6)) (seed 6) := by decide +kernel
theorem start7 : start 7 % 26 = 7 ∧ 20 ≤ start 7 ∧ start 7 ≤ 7 + 52 ∧
    profile 7 (start 7) (base (start 7)) (extra (start 7)) (seed 7) := by decide +kernel
theorem start8 : start 8 % 26 = 8 ∧ 20 ≤ start 8 ∧ start 8 ≤ 8 + 52 ∧
    profile 7 (start 8) (base (start 8)) (extra (start 8)) (seed 8) := by decide +kernel
theorem start9 : start 9 % 26 = 9 ∧ 20 ≤ start 9 ∧ start 9 ≤ 9 + 52 ∧
    profile 7 (start 9) (base (start 9)) (extra (start 9)) (seed 9) := by decide +kernel
theorem start10 : start 10 % 26 = 10 ∧ 20 ≤ start 10 ∧ start 10 ≤ 10 + 52 ∧
    profile 7 (start 10) (base (start 10)) (extra (start 10)) (seed 10) := by decide +kernel
theorem start11 : start 11 % 26 = 11 ∧ 20 ≤ start 11 ∧ start 11 ≤ 11 + 52 ∧
    profile 7 (start 11) (base (start 11)) (extra (start 11)) (seed 11) := by decide +kernel
theorem start12 : start 12 % 26 = 12 ∧ 20 ≤ start 12 ∧ start 12 ≤ 12 + 52 ∧
    profile 7 (start 12) (base (start 12)) (extra (start 12)) (seed 12) := by decide +kernel
theorem start13 : start 13 % 26 = 13 ∧ 20 ≤ start 13 ∧ start 13 ≤ 13 + 52 ∧
    profile 7 (start 13) (base (start 13)) (extra (start 13)) (seed 13) := by decide +kernel
theorem start14 : start 14 % 26 = 14 ∧ 20 ≤ start 14 ∧ start 14 ≤ 14 + 52 ∧
    profile 7 (start 14) (base (start 14)) (extra (start 14)) (seed 14) := by decide +kernel
theorem start15 : start 15 % 26 = 15 ∧ 20 ≤ start 15 ∧ start 15 ≤ 15 + 52 ∧
    profile 7 (start 15) (base (start 15)) (extra (start 15)) (seed 15) := by decide +kernel
theorem start16 : start 16 % 26 = 16 ∧ 20 ≤ start 16 ∧ start 16 ≤ 16 + 52 ∧
    profile 7 (start 16) (base (start 16)) (extra (start 16)) (seed 16) := by decide +kernel
theorem start17 : start 17 % 26 = 17 ∧ 20 ≤ start 17 ∧ start 17 ≤ 17 + 52 ∧
    profile 7 (start 17) (base (start 17)) (extra (start 17)) (seed 17) := by decide +kernel
theorem start18 : start 18 % 26 = 18 ∧ 20 ≤ start 18 ∧ start 18 ≤ 18 + 52 ∧
    profile 7 (start 18) (base (start 18)) (extra (start 18)) (seed 18) := by decide +kernel
theorem start19 : start 19 % 26 = 19 ∧ 20 ≤ start 19 ∧ start 19 ≤ 19 + 52 ∧
    profile 7 (start 19) (base (start 19)) (extra (start 19)) (seed 19) := by decide +kernel
theorem start20 : start 20 % 26 = 20 ∧ 20 ≤ start 20 ∧ start 20 ≤ 20 + 52 ∧
    profile 7 (start 20) (base (start 20)) (extra (start 20)) (seed 20) := by decide +kernel
theorem start21 : start 21 % 26 = 21 ∧ 20 ≤ start 21 ∧ start 21 ≤ 21 + 52 ∧
    profile 7 (start 21) (base (start 21)) (extra (start 21)) (seed 21) := by decide +kernel
theorem start22 : start 22 % 26 = 22 ∧ 20 ≤ start 22 ∧ start 22 ≤ 22 + 52 ∧
    profile 7 (start 22) (base (start 22)) (extra (start 22)) (seed 22) := by decide +kernel
theorem start23 : start 23 % 26 = 23 ∧ 20 ≤ start 23 ∧ start 23 ≤ 23 + 52 ∧
    profile 7 (start 23) (base (start 23)) (extra (start 23)) (seed 23) := by decide +kernel
theorem start24 : start 24 % 26 = 24 ∧ 20 ≤ start 24 ∧ start 24 ≤ 24 + 52 ∧
    profile 7 (start 24) (base (start 24)) (extra (start 24)) (seed 24) := by decide +kernel
theorem start25 : start 25 % 26 = 25 ∧ 20 ≤ start 25 ∧ start 25 ≤ 25 + 52 ∧
    profile 7 (start 25) (base (start 25)) (extra (start 25)) (seed 25) := by decide +kernel

theorem starts (r : Nat) (h : r < 26) : start r % 26 = r ∧ 20 ≤ start r ∧ start r ≤ r + 52 ∧
    profile 7 (start r) (base (start r)) (extra (start r)) (seed r) :=
  match r, h with
  | 0, _ => start0
  | 1, _ => start1
  | 2, _ => start2
  | 3, _ => start3
  | 4, _ => start4
  | 5, _ => start5
  | 6, _ => start6
  | 7, _ => start7
  | 8, _ => start8
  | 9, _ => start9
  | 10, _ => start10
  | 11, _ => start11
  | 12, _ => start12
  | 13, _ => start13
  | 14, _ => start14
  | 15, _ => start15
  | 16, _ => start16
  | 17, _ => start17
  | 18, _ => start18
  | 19, _ => start19
  | 20, _ => start20
  | 21, _ => start21
  | 22, _ => start22
  | 23, _ => start23
  | 24, _ => start24
  | 25, _ => start25
  | _+26, h => absurd h (by omega)

theorem block : (seed 0).length = 26 ∧ (loads 7 (seed 0)).all (fun i => i == 6) := by
  decide +kernel

def build (n : Nat) : Grid :=
  if h : n < start (n%26) + 26 then seed (n%26) else seed 0 ++ build (n-26)
termination_by n
decreasing_by omega

theorem good (n : Nat) (h : start (n%26) ≤ n) : profile 7 n (base n) (extra n) (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · rename_i hl
      have z := starts (n%26) (Nat.mod_lt _ (by decide))
      have e : start (n%26) = n := by omega
      rw [← e]
      exact e ▸ z.2.2.2
    · rename_i hl
      have hm : (n-26)%26 = n%26 := by omega
      have z := extend (r := 26) (d := 6) (y := seed 0)
        (ih (n-26) (by omega) (by rw [hm]; omega)) block.1 block.2 (by decide)
      have a : base (26+(n-26)) = 6 + base (n-26) := by
        unfold base
        rw [Nat.add_mod_left]
        split <;> omega
      have b : extra (26+(n-26)) = extra (n-26) := by unfold extra; rw [Nat.add_mod_left]
      rwa [← a, ← b, Nat.add_sub_of_le (show 26 ≤ n by omega)] at z

/-- Exactness at fourteen rows for every width that is at least the first seed of its residue
    class; the very same colouring attains the minimum at every target size t+2. -/
theorem exactFourteen (n t : Nat) (h : start (n%26) ≤ n) :
    (build n).length = n ∧ copies 7 t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies 7 t x := by
  have p := good n h
  have l := p
  simp only [profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (law n t _ l.1.1.1).2 p, fun x hx => (law n t x hx).1⟩

theorem start_ok (n : Nat) (h : 54 ≤ n) : start (n%26) ≤ n := by
  have := (starts (n%26) (Nat.mod_lt _ (by decide))).2.2.1
  omega

/-- Fourteen rows, every width n ≥ 54 and every target size t+2. -/
theorem exactFourteenLarge (n t : Nat) (h : 54 ≤ n) :
    (build n).length = n ∧ copies 7 t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies 7 t x :=
  exactFourteen n t (start_ok n h)

/-- Every rectangle minimizer is simultaneously optimal for every target size. -/
theorem optimal_iff (n : Nat) (h : start (n%26) ≤ n) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies 7 0 x ≤ copies 7 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies 7 t x ≤ copies 7 t y) := by
  refine ⟨fun H => ?_, fun H => H 0⟩
  obtain ⟨l,e,_⟩ := exactFourteen n 0 h
  have p := H _ l
  rw [e] at p
  have r := Nat.le_antisymm p (law n 0 x hx).1
  have w : 20 ≤ start (n%26) := (starts (n%26) (Nat.mod_lt _ (by decide))).2.1
  have eq : profile 7 n (base n) (extra n) x := by
    refine (iffProfile _ _ _ _ ?_ ?_ ?_ x hx).1 r
    · unfold base
      split <;> omega
    · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      unfold base
      split <;> omega
    · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      unfold extra bump base
      repeat' first | omega | split
  intro t y hy
  rw [(law n t x hx).2 eq]
  exact (law n t y hy).1

end EvenRows.Fourteen
