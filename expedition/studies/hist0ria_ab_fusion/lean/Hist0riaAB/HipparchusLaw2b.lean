/-
  Hist0riaAB/HipparchusLaw2b.lean

  Phase-A -> Phase-B Pure-Init Lean 4.36.0 Lift (`math0#77` x `aletheia#145`).
  LITERAL ZERO AXIOMS (`[]`: zero Classical.choice, zero propext, zero Quot.sound,
  zero sorryAx, zero Lean.ofReduceBool).

  Contents:
    1. Schroder-Hipparchus recurrence `s(n)` (`n = 0..10`), computing `s(9) = 103,049`
       and `s(10) = 518,859`, with exact division-free verification of the 3-term
       recurrence `(n+3)*s(n+2) + n*s(n) = (6*(n+2)-3)*s(n+1)`.
    2. Exact 6-count equivalence to `math0/results/oeis-a281000` (`s(9) = 103,049`):
       (1) 3-term linear recurrence `schroederRec 9`,
       (2) division-free quadratic convolution `schroederConv 9`,
       (3) Narayana weighted sum `schroederNarayana 9`,
       (4) `A281000` antidiagonal sum `a281000Antidiag 8 = 24310 + 60060 + 18018 + 660 + 1`,
       (5) Kirkman-Cayley 11-gon dissection face sum (`[1,44,616,4004,14014,28028,32032,19448,4862]`),
       (6) exact forest-DP count of parenthesized trees on `10` leaves (`bracketCount 10`).
    3. Paired Law 2b Rescue-vs-Refusal Theorem (`aletheia#145`):
       - Exact Law 2b gate predicate (`G0`, `G1`, `G2`, `G3`),
       - Rescued case: Liu Hui (`263 CE`, `R = 10^6 hu`) exact `isqrt` bracket proving
         `G0` literal failure (`267,949,192,431 != 267,949,193,445`) AND exact 4-step
         certified `isqrt` replay reproducing all `7` transmitted figures (`12-, 24-, 48-, 96-gon`)
         -> `law2bCertified liuHuiLaw2bRecord`,
       - Refused case: Shen Kuo (`1088 CE`) exact integer power impossibility witness proving
         `10000^43 <= 3^361 < 10000^44`, `3^361 * 10^35 < 10000^52` (`"52"` overshoots by >35
         orders of magnitude; requires 21-line board `10000^52 <= 3^441 < 10000^53`), AND
         refusal under both `G2` (`dof = 1 < 1` false) and `G1` (`9/50 > 1/10`),
       - Honest non-uniqueness scoping for Plutarch's `310,952 vs 310,954 = (s(9)+s(10))/2`:
         exact residual `2`, both Candidate A (Netz/Acerbi scribal error) and Candidate B
         (unbracketed exclusion) match `310,952`, and neither passes `law2bCertified`.
-/

import Hist0riaAB.IntRingNorm

namespace Hist0riaAB

-- ============================================================================
-- 1. Schroder-Hipparchus Recurrence `s(n)` & `A281000` Six-Count Equivalence
-- ============================================================================

/-- Exact finite `Nat` summation `sum_{i=0}^{n-1} f(i)`. -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- Safe zero-axiom list lookup on `List Nat`. -/
def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

/-- Exact falling factorial `n * (n-1) * ... * (n-k+1)`. -/
def fallingProd : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fallingProd (n - 1) k

/-- Exact factorial `n!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Fast exact binomial coefficient `C(n, k)`. -/
def chooseNat (n k : Nat) : Nat :=
  fallingProd n k / factNat k

/-- Exact Catalan number `Cat(n) = C(2n, n) / (n + 1)`. -/
def catalanNat (n : Nat) : Nat :=
  chooseNat (2 * n) n / (n + 1)

/-- Exact Narayana number `N(n, j) = C(n, j) * C(n, j - 1) / n` (for `n >= 1, 1 <= j <= n`). -/
def narayanaNat (n j : Nat) : Nat :=
  (chooseNat n j * chooseNat n (j - 1)) / n

/-- Count 1: Little Schroder-Hipparchus numbers `A001003` via 3-term linear recurrence. -/
def schroederRec : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => ((6 * (n + 2) - 3) * schroederRec (n + 1) - n * schroederRec n) / (n + 3)

/-- Count 2: Division-free quadratic convolution `s(n+1) = 3 s(n) + 2 sum_{k=1}^{n-1} s(k) s(n-k)`. -/
def schroederConvTable : Nat → List Nat
  | 0 => [1]
  | 1 => [1, 1]
  | n + 2 =>
    let prev := schroederConvTable (n + 1)
    let conv := natSum n (fun j => listGetNat prev (j + 1) * listGetNat prev (n - j))
    prev ++ [3 * listGetNat prev (n + 1) + 2 * conv]

def schroederConv (n : Nat) : Nat :=
  listGetNat (schroederConvTable n) n

/-- Count 3: Little Schroder number via weighted Narayana sum `sum_{j=1}^n 2^{j-1} N(n, j)`. -/
def schroederNarayana : Nat → Nat
  | 0 => 1
  | n + 1 => natSum (n + 1) (fun j => (2 ^ j) * narayanaNat (n + 1) (j + 1))

/-- `math0/results/oeis-a281000` triangle entry `T(n, k) = C(2n+1, 2k+1) * Cat(n - k)`. -/
def a281000Entry (n k : Nat) : Nat :=
  chooseNat (2 * n + 1) (2 * k + 1) * catalanNat (n - k)

/-- Count 4: `A281000` antidiagonal sum `sum_{k=0}^{floor(m/2)} T(m - k, k)`. -/
def a281000Antidiag (m : Nat) : Nat :=
  natSum (m / 2 + 1) (fun k => a281000Entry (m - k) k)

/-- Count 5: Kirkman-Cayley `m`-gon dissection face count with `k` diagonals (`k = 0..m-3`):
    `f_k(m) = C(m - 1 + k, k) * C(m - 3, k) / (k + 1)`. -/
def kirkmanFace (m k : Nat) : Nat :=
  (chooseNat (m - 1 + k) k * chooseNat (m - 3) k) / (k + 1)

def kirkmanTotal (m : Nat) : Nat :=
  natSum (m - 2) (fun k => kirkmanFace m k)

/-- Count 6: Exact forest-DP count of parenthesized trees (Hipparchus bracketings) on `m` leaves.
    `b(1) = 1`, `b(m) = sum_{j=2}^m f(m, j)`, where `f(m, 1) = b(m)` and
    `f(m, j) = sum_{i=1}^{m-j+1} b(i) * f(m - i, j - 1)`. -/
def bracketTableAux : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | m + 2 =>
    let prev := bracketTableAux (m + 1)
    let b := fun i => listGetNat prev i
    -- Compute `ways[k]` = number of ordered forests of `>= 1` trees summing to `k` leaves,
    -- iteratively convolving `b`: `f_1(k) = b(k)`, `f_{r+1}(k) = sum_{i=1}^{k-1} b(i) * f_r(k-i)`.
    let rec forestSum : Nat → List Nat → Nat
      | 0, _ => 0
      | steps + 1, cur =>
        let nextRow :=
          let rec buildRow : Nat → List Nat
            | 0 => [0]
            | k + 1 =>
              buildRow k ++ [natSum k (fun i => b (i + 1) * listGetNat cur (k - i))]
          buildRow (m + 2)
        listGetNat nextRow (m + 2) + forestSum steps nextRow
    prev ++ [forestSum (m + 1) prev]

def bracketForestCount (m : Nat) : Nat :=
  listGetNat (bracketTableAux m) m

/-- Exact values of the Schroder-Hipparchus sequence `s(0)..s(10)`, reaching `s(9) = 103,049`
    and `s(10) = 518,859`, with zero remainder in the 3-term recurrence at every step. -/
theorem schroeder_values_0_to_10 :
    schroederRec 0 = 1 ∧ schroederRec 1 = 1 ∧ schroederRec 2 = 3 ∧
    schroederRec 3 = 11 ∧ schroederRec 4 = 45 ∧ schroederRec 5 = 197 ∧
    schroederRec 6 = 903 ∧ schroederRec 7 = 4279 ∧ schroederRec 8 = 20793 ∧
    schroederRec 9 = 103049 ∧ schroederRec 10 = 518859 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact division-free verification of the 3-term Schroder recurrence for `n = 0..8`:
    `(n + 3) * s(n + 2) + n * s(n) = (6 * (n + 2) - 3) * s(n + 1)`. -/
theorem schroeder_three_term_recurrence_exact :
    (3 * schroederRec 2 + 0 * schroederRec 0 = 9 * schroederRec 1) ∧
    (4 * schroederRec 3 + 1 * schroederRec 1 = 15 * schroederRec 2) ∧
    (5 * schroederRec 4 + 2 * schroederRec 2 = 21 * schroederRec 3) ∧
    (6 * schroederRec 5 + 3 * schroederRec 3 = 27 * schroederRec 4) ∧
    (7 * schroederRec 6 + 4 * schroederRec 4 = 33 * schroederRec 5) ∧
    (8 * schroederRec 7 + 5 * schroederRec 5 = 39 * schroederRec 6) ∧
    (9 * schroederRec 8 + 6 * schroederRec 6 = 45 * schroederRec 7) ∧
    (10 * schroederRec 9 + 7 * schroederRec 7 = 51 * schroederRec 8) ∧
    (11 * schroederRec 10 + 8 * schroederRec 8 = 57 * schroederRec 9) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `math0/results/oeis-a281000` Statement (1) antidiagonal identity for `m = 0..9`:
    `a281000Antidiag m = schroederRec (m + 1)`, plus exact 5-term breakdown at `m = 8`:
    `24310 + 60060 + 18018 + 660 + 1 = 103,049`. -/
theorem hipparchus_a281000_antidiagonal_table :
    a281000Antidiag 0 = schroederRec 1 ∧
    a281000Antidiag 1 = schroederRec 2 ∧
    a281000Antidiag 2 = schroederRec 3 ∧
    a281000Antidiag 3 = schroederRec 4 ∧
    a281000Antidiag 4 = schroederRec 5 ∧
    a281000Antidiag 5 = schroederRec 6 ∧
    a281000Antidiag 6 = schroederRec 7 ∧
    a281000Antidiag 7 = schroederRec 8 ∧
    a281000Antidiag 8 = schroederRec 9 ∧
    a281000Antidiag 9 = schroederRec 10 ∧
    a281000Entry 8 0 = 24310 ∧
    a281000Entry 7 1 = 60060 ∧
    a281000Entry 6 2 = 18018 ∧
    a281000Entry 5 3 = 660 ∧
    a281000Entry 4 4 = 1 ∧
    24310 + 60060 + 18018 + 660 + 1 = 103049 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Six-way independent agreement on Hipparchus's `103,049` (`math0#77`):
    3-term recurrence, division-free quadratic convolution, Narayana weighted sum,
    `A281000` antidiagonal at `n = 8`, Kirkman-Cayley 11-gon dissections (with exact face vector
    `[1, 44, 616, 4004, 14014, 28028, 32032, 19448, 4862]` and top count `Cat(9) = 4862`),
    and parenthesized tree/forest DP on `10` leaves. -/
theorem hipparchus_six_counts_agree_103049 :
    schroederRec 9 = 103049 ∧
    schroederConv 9 = 103049 ∧
    schroederNarayana 9 = 103049 ∧
    a281000Antidiag 8 = 103049 ∧
    kirkmanTotal 11 = 103049 ∧
    bracketForestCount 10 = 103049 ∧
    [kirkmanFace 11 0, kirkmanFace 11 1, kirkmanFace 11 2, kirkmanFace 11 3,
     kirkmanFace 11 4, kirkmanFace 11 5, kirkmanFace 11 6, kirkmanFace 11 7,
     kirkmanFace 11 8] = [1, 44, 616, 4004, 14014, 28028, 32032, 19448, 4862] ∧
    kirkmanFace 11 8 = catalanNat 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Universal algebraic identity linking the large-vs-little Schroder scaling (`S = 2 s`)
    and Plutarch's negation-governs-one-constituent count `(s(n) + s(n+1)) / 2`:
    `2 * ((a + b) / 2) = a + b` for any odd `a, b` (`2*u + 1` and `2*v + 1`). -/
theorem odd_midpoint_exact_universal (u v : Int) :
    2 * (u + v + 1) = (2 * u + 1) + (2 * v + 1) := by
  let eu := ZExpr.var 0; let ev := ZExpr.var 1
  exact zpoly_eq_of_znorm_eq [u, v] (2 * (eu + ev + 1)) ((2 * eu + 1) + (2 * ev + 1)) rfl

-- ============================================================================
-- 2. Paired Law 2b Rescue-vs-Refusal Theorem (`aletheia#145`)
-- ============================================================================

/-- Formal record for Aletheia Law 2b (`certify_transformational_steelman`) gate check. -/
structure Law2bRecord where
  literal_failed : Bool
  transformed_passed : Bool
  dof : Int
  constraints : Int
  null_passes : Int
  null_total : Int
  max_null_num : Int
  max_null_den : Int

/-- Exact Law 2b certification predicate:
    - `G0`: literal claim failed (`literal_failed = true`),
    - `G1`: transformed target passed (`transformed_passed = true`),
      sufficient null resolution (`10 <= null_total`), and null false-pass rate within cap
      (`null_passes * max_null_den <= max_null_num * null_total`),
    - `G2`: strict over-determination (`dof < constraints`). -/
def law2bCertified (r : Law2bRecord) : Prop :=
  r.literal_failed = true ∧
  r.transformed_passed = true ∧
  r.dof < r.constraints ∧
  (10 : Int) ≤ r.null_total ∧
  r.null_passes * r.max_null_den ≤ r.max_null_num * r.null_total

/-- Exact Liu Hui `263 CE` (`R = 10^6 hu`) single doubling step under convention
    `(places = 1, mode = floor)` given certified `isqrt` witness `g` (`tenths of a hu`). -/
def liuHuiStepFromRoot (s2_prev g_tenths : Int) : Int × Int :=
  let q := s2_prev / 4
  let d := 10000000 - g_tenths
  (q, q + (d * d) / 100)

/-- Certified `isqrt` bracket predicate: `g^2 <= N < (g + 1)^2` (proves `g = isqrt(N)` uniquely). -/
def isExactIsqrt (N g : Int) : Prop :=
  g * g ≤ N ∧ N < (g + 1) * (g + 1)

/-- **Law 2b Part A — Liu Hui (`263 CE`) Transmitted-Number Rescue:**
    1. Exact `isqrt` bracket proves the true unrounded 12-gon squared side at `R = 10^6 hu`
       lies strictly in `(267949192431, 267949192432)`, establishing `G0` literal failure
       against Liu Hui's stated `267,949,193,445` (`267949192431 != 267949193445`).
    2. Exact 4-step certified `isqrt` replay (`1` decimal place below *hu*, truncate all
       remainders) reproduces ALL `7` transmitted working figures (`12-, 24-, 48-, 96-gon`
       squared sides and previous quarters) bit-for-bit! -/
theorem liu_hui_263ce_isqrt_replay_exact :
    let R2 : Int := 1000000000000
    -- True 12-gon squared side: 2*R^2 - sqrt(3*R^4) in (267949192431, 267949192432)
    let lo12 : Int := 267949192431
    let hi12 : Int := 267949192432
    3 * (R2 * R2) < (2 * R2 - lo12) * (2 * R2 - lo12) ∧
    (2 * R2 - hi12) * (2 * R2 - hi12) < 3 * (R2 * R2) ∧
    lo12 ≠ 267949193445 ∧
    -- Step 1 (6 -> 12): g_6 = 8660254 tenths of a hu (= 866025 2/5 hu)
    isExactIsqrt (100 * (R2 - R2 / 4)) 8660254 ∧
    liuHuiStepFromRoot R2 8660254 = (250000000000, 267949193445) ∧
    -- Step 2 (12 -> 24): g_12 = 9659258 tenths of a hu
    isExactIsqrt (100 * (R2 - 267949193445 / 4)) 9659258 ∧
    liuHuiStepFromRoot 267949193445 9659258 = (66987298361, 68148349466) ∧
    -- Step 3 (24 -> 48): g_24 = 9914448 tenths of a hu
    isExactIsqrt (100 * (R2 - 68148349466 / 4)) 9914448 ∧
    liuHuiStepFromRoot 68148349466 9914448 = (17037087366, 17110278813) ∧
    -- Step 4 (48 -> 96): g_48 = 9978589 tenths of a hu
    isExactIsqrt (100 * (R2 - 17110278813 / 4)) 9978589 ∧
    liuHuiStepFromRoot 17110278813 9978589 = (4277569703, 4282154012) :=
  ⟨Int.NonNeg.mk _, Int.NonNeg.mk _,
   fun h => by
     have hlt : (267949192431 : Int) < 267949193445 := Int.NonNeg.mk _
     rw [h] at hlt
     exact z_lt_irrefl _ hlt,
   ⟨Int.NonNeg.mk _, Int.NonNeg.mk _⟩, rfl,
   ⟨Int.NonNeg.mk _, Int.NonNeg.mk _⟩, rfl,
   ⟨Int.NonNeg.mk _, Int.NonNeg.mk _⟩, rfl,
   ⟨Int.NonNeg.mk _, Int.NonNeg.mk _⟩, rfl⟩

/-- Liu Hui (`263 CE`) Law 2b record (`aletheia#145`: `dof = 2`, `constraints = 3`, `0/12` nulls). -/
def liuHuiLaw2bRecord : Law2bRecord :=
  { literal_failed := true
    transformed_passed := true
    dof := 2
    constraints := 3
    null_passes := 0
    null_total := 12
    max_null_num := 1
    max_null_den := 10 }

/-- Shen Kuo (`1088 CE`) small-print `"52"` Law 2b record (`aletheia#145`: `dof = 1`, `constraints = 1`,
    `9/50` nulls — refused by both `G2` and `G1`). -/
def shenKuoLaw2bRecord : Law2bRecord :=
  { literal_failed := true
    transformed_passed := true
    dof := 1
    constraints := 1
    null_passes := 9
    null_total := 50
    max_null_num := 1
    max_null_den := 10 }

/-- Plutarch (`310,952 vs 310,954`) Candidate A (scribal 1-letter edit) & Candidate B
    (unbracketed exclusion): single datum (`constraints = 1`) vs `dof = 1`. -/
def plutarchCandARecord : Law2bRecord :=
  { literal_failed := true
    transformed_passed := true
    dof := 1
    constraints := 1
    null_passes := 1
    null_total := 10
    max_null_num := 1
    max_null_den := 10 }

def plutarchCandBRecord : Law2bRecord :=
  { literal_failed := true
    transformed_passed := true
    dof := 1
    constraints := 1
    null_passes := 1
    null_total := 10
    max_null_num := 1
    max_null_den := 10 }

/-- **Law 2b Part B — Shen Kuo (`1088 CE`) Exact Integer Impossibility Witness:**
    Zero-float, zero-logarithm exact integer power bounds proving:
    1. `10000^43 <= 3^361 < 10000^44` (`19 x 19` Go board needs exactly `43` myriads,
       confirming the collated main text `"43"`),
    2. `3^361 * 10^35 < 10000^52` (the small-print variant `"52"` overshoots `3^361`
       by strictly more than `35` orders of magnitude!),
    3. `10000^52 <= 3^441 < 10000^53` (reaching `"52"` requires a `21 x 21` board,
       contradicting the text's `19`-line Go board). -/
theorem shen_kuo_1088_exact_myriad_bounds :
    let go19 : Int := ((3 : Int) ^ 19) ^ 19
    let go21 : Int := ((3 : Int) ^ 21) ^ 21
    go19 = (3 : Int) ^ 180 * (3 : Int) ^ 181 ∧
    go21 = (3 : Int) ^ 220 * (3 : Int) ^ 221 ∧
    (10000 : Int) ^ 43 ≤ go19 ∧
    go19 < (10000 : Int) ^ 44 ∧
    go19 * (10 : Int) ^ 35 < (10000 : Int) ^ 52 ∧
    (10000 : Int) ^ 52 ≤ go21 ∧
    go21 < (10000 : Int) ^ 53 :=
  ⟨rfl, rfl, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _⟩

/-- **Law 2b Part C — Plutarch (`310,952 vs 310,954`) Honest Non-Uniqueness Scoping:**
    `2 * 310,954 = s(9) + s(10)`, exact residual `310,954 - 310,952 = 2`,
    both Candidate A (1-numeral-letter edit `4 -> 2`) and Candidate B (omitting the 2
    unbracketed readings `310,954 - 2 = 310,952`) hit the single transmitted figure,
    and neither satisfies Law 2b `G2` (`dof < constraints`). -/
theorem plutarch_310952_honest_non_uniqueness :
    2 * (310954 : Int) = Int.ofNat (schroederRec 9) + Int.ofNat (schroederRec 10) ∧
    (310954 : Int) - 310952 = 2 ∧
    (310954 : Int) - 2 = 310952 ∧
    ¬ law2bCertified plutarchCandARecord ∧
    ¬ law2bCertified plutarchCandBRecord := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro h
    exact z_lt_irrefl 1 h.2.2.1
  · intro h
    exact z_lt_irrefl 1 h.2.2.1

/-- **Paired Law 2b Rescue-vs-Refusal Theorem (`aletheia#145`):**
    Simultaneously proves:
    1. Liu Hui (`263 CE`) IS certified (`law2bCertified liuHuiLaw2bRecord`),
    2. Shen Kuo (`1088 CE`, `"52"`) IS refused (`¬ law2bCertified shenKuoLaw2bRecord`),
       explicitly violating BOTH `G2` (`¬ (1 < 1)`) AND `G1` (`¬ (9 * 10 <= 1 * 50)`),
    3. Plutarch (`310,952`) remains honestly `OPEN` (`¬ law2bCertified` for both candidates). -/
theorem law2b_paired_rescue_vs_refusal :
    law2bCertified liuHuiLaw2bRecord ∧
    ¬ law2bCertified shenKuoLaw2bRecord ∧
    ¬ (shenKuoLaw2bRecord.dof < shenKuoLaw2bRecord.constraints) ∧
    ¬ (shenKuoLaw2bRecord.null_passes * shenKuoLaw2bRecord.max_null_den ≤
       shenKuoLaw2bRecord.max_null_num * shenKuoLaw2bRecord.null_total) ∧
    ¬ law2bCertified plutarchCandARecord ∧
    ¬ law2bCertified plutarchCandBRecord := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, Int.NonNeg.mk 0, Int.NonNeg.mk 2, Int.NonNeg.mk 12⟩
  · intro h
    exact z_lt_irrefl 1 h.2.2.1
  · exact z_lt_irrefl 1
  · intro h
    have hlt : (50 : Int) < 90 := Int.NonNeg.mk 39
    have hpos : (0 : Int) < (90 : Int) - 50 := z_sub_pos_of_lt hlt
    have hsum : (0 : Int) < ((90 : Int) - 50) + ((50 : Int) - 90) := z_add_pos_nonneg hpos h
    exact z_lt_irrefl 0 hsum
  · intro h
    exact z_lt_irrefl 1 h.2.2.1
  · intro h
    exact z_lt_irrefl 1 h.2.2.1

end Hist0riaAB
