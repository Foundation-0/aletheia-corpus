/-
  Clean-Room Pure-Init Lean 4.36.0 Verification Package (`Track S135` / `EXP-Q32c`).
  Zero Mathlib, zero external packages, zero `sorry`, zero custom axioms,
  zero `Classical.choice`, zero `bv_decide`, zero `native_decide`.
-/

namespace LeanFnsClean

-- ============================================================================
-- SECTION 1: Z/9Z (`Fin 9`) Resonant Sub-Ideal I_3 = {0, 3, 6} & 3+6 Partition
-- ============================================================================

/-- Resonant sub-ideal predicate I_3 = {0, 3, 6} in Fin 9. -/
def isResonant (x : Fin 9) : Bool :=
  x.val == 0 || x.val == 3 || x.val == 6

/-- Exact characterization: I_3 = 3Z / 9Z. -/
theorem zmod9_resonant_iff_mod3 :
    ∀ x : Fin 9, isResonant x = (x.val % 3 == 0) := by
  decide

/-- Additive closure of I_3 in Fin 9. -/
theorem zmod9_resonant_add_closed :
    ∀ a b : Fin 9, isResonant a = true → isResonant b = true → isResonant (a + b) = true := by
  decide

/-- Ideal absorption: r * a in I_3 for all r in Fin 9 and a in I_3. -/
theorem zmod9_resonant_ideal_absorb :
    ∀ r a : Fin 9, isResonant a = true → isResonant (r * a) = true := by
  decide

/-- Triadic projection: 3 * k always lands in I_3. -/
theorem zmod9_triadic_projection :
    ∀ k : Fin 9, isResonant (⟨3, by decide⟩ * k) = true := by
  decide

/-- Exact orthogonal 3 + 6 partition of Fin 9 into I_3 and K_error. -/
theorem zmod9_partition_3_6 :
    (List.finRange 9).countP isResonant = 3 ∧
    (List.finRange 9).countP (fun x => !isResonant x) = 6 := by
  constructor <;> rfl

-- ============================================================================
-- SECTION 2: Universal Q16.16 `int64` Non-Overflow & Fuel-Bounded Halting
-- ============================================================================

def FP_SHIFT : Nat := 16
def FP_ONE : Int := 65536
def Q16_TWO : Int := 131072
def ESCAPE_LIMIT : Int := 262144
def INT64_MAX : Int := 9223372036854775807

private theorem int_mul_self_le_of_bounds (z : Int) (B : Nat)
    (hlo : -(B : Int) ≤ z) (hhi : z ≤ (B : Int)) :
    z * z ≤ (B * B : Nat) := by
  have hnat : z.natAbs ≤ B := by omega
  have hsq : z.natAbs * z.natAbs ≤ B * B := Nat.mul_le_mul hnat hnat
  have hcast : ((z.natAbs * z.natAbs : Nat) : Int) ≤ ((B * B : Nat) : Int) :=
    Int.ofNat_le.mpr hsq
  have heq : z * z = ((z.natAbs * z.natAbs : Nat) : Int) := by
    cases z with
    | ofNat n => simp [Int.natAbs]
    | negSucc n =>
      have h1 : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
        simp [Int.negSucc_mul_negSucc]
      simpa [Int.natAbs] using h1
  rw [heq]
  exact hcast

/-- Universal Q16.16 `int64` non-overflow bound for any |z| <= 2.0 (|z| <= 131072). -/
theorem q16_16_square_no_int64_overflow (z : Int)
    (hlo : -131072 ≤ z) (hhi : z ≤ 131072) :
    z * z ≤ 17179869184 ∧ 17179869184 < INT64_MAX := by
  constructor
  · exact int_mul_self_le_of_bounds z 131072 hlo hhi
  · decide

/-- Universal Q16.16 squared-radius non-overflow bound (zx^2 + zy^2 <= 34,359,738,368 < INT64_MAX). -/
theorem q16_16_radius_sq_no_int64_overflow (zx zy : Int)
    (hx1 : -131072 ≤ zx) (hx2 : zx ≤ 131072)
    (hy1 : -131072 ≤ zy) (hy2 : zy ≤ 131072) :
    zx * zx + zy * zy ≤ 34359738368 ∧ 34359738368 < INT64_MAX := by
  have hx := int_mul_self_le_of_bounds zx 131072 hx1 hx2
  have hy := int_mul_self_le_of_bounds zy 131072 hy1 hy2
  constructor
  · omega
  · decide

/-- Universal Q16.16 cross-term non-overflow bound (|2 * zx * zy| <= 34,359,738,368 < INT64_MAX). -/
theorem q16_16_cross_term_no_int64_overflow (zx zy : Int)
    (hx1 : -131072 ≤ zx) (hx2 : zx ≤ 131072)
    (hy1 : -131072 ≤ zy) (hy2 : zy ≤ 131072) :
    -34359738368 ≤ 2 * (zx * zy) ∧ 2 * (zx * zy) ≤ 34359738368 := by
  have hsum : (zx + zy) * (zx + zy) ≥ 0 := by
    cases h : zx + zy with
    | ofNat n =>
      have : (Int.ofNat n) * (Int.ofNat n) = Int.ofNat (n * n) := rfl
      rw [this]; exact Int.natCast_nonneg _
    | negSucc n =>
      have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
        simp [Int.negSucc_mul_negSucc]
      rw [this]; exact Int.natCast_nonneg _
  have hdiff : (zx - zy) * (zx - zy) ≥ 0 := by
    cases h : zx - zy with
    | ofNat n =>
      have : (Int.ofNat n) * (Int.ofNat n) = Int.ofNat (n * n) := rfl
      rw [this]; exact Int.natCast_nonneg _
    | negSucc n =>
      have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
        simp [Int.negSucc_mul_negSucc]
      rw [this]; exact Int.natCast_nonneg _
  have h1 : (zx + zy) * (zx + zy) = zx * zx + 2 * (zx * zy) + zy * zy := by
    have hcomm : zy * zx = zx * zy := Int.mul_comm zy zx
    simp only [Int.add_mul, Int.mul_add, hcomm]
    omega
  have h2 : (zx - zy) * (zx - zy) = zx * zx - 2 * (zx * zy) + zy * zy := by
    have hcomm : zy * zx = zx * zy := Int.mul_comm zy zx
    simp only [Int.sub_mul, Int.mul_sub, hcomm]
    omega
  have hx := int_mul_self_le_of_bounds zx 131072 hx1 hx2
  have hy := int_mul_self_le_of_bounds zy 131072 hy1 hy2
  constructor <;> omega

/-- Pure-Init Q16.16 arithmetic right-shift matching signed floor-division by 2^s. -/
def ashr (x : Int) (s : Nat) : Int :=
  x.ediv (Int.ofNat (2 ^ s))

/-- Single Q16.16 quadratic recurrence step z_{n+1} = z_n^2 + c. -/
def stepRecurrence (zx zy ptCx ptCy : Int) : Int × Int :=
  let zx2 := ashr (zx * zx) FP_SHIFT
  let zy2 := ashr (zy * zy) FP_SHIFT
  (zx2 - zy2 + ptCx, ashr (zx * zy) (FP_SHIFT - 1) + ptCy)

/-- Fuel-bounded escape kernel matching WerracleProof.iterate_escape_fuel. -/
def iterateEscapeFuel (ptCx ptCy : Int) (maxIter : Nat) : Nat → Int × Int → Nat
  | 0, _ => maxIter
  | fuel + 1, (zx, zy) =>
    let zx2 := ashr (zx * zx) FP_SHIFT
    let zy2 := ashr (zy * zy) FP_SHIFT
    if zx2 + zy2 > ESCAPE_LIMIT then
      maxIter - (fuel + 1)
    else
      iterateEscapeFuel ptCx ptCy maxIter fuel (stepRecurrence zx zy ptCx ptCy)

def escapeZmod9 (ptCx ptCy : Int) : Nat :=
  iterateEscapeFuel ptCx ptCy 9 9 (0, 0)

def escapeWerracle (ptCx ptCy : Int) : Nat :=
  iterateEscapeFuel ptCx ptCy 12 12 (0, 0)

/-- Universal fuel-bounded halting lemma (structural induction over fuel). -/
theorem iterate_escape_fuel_le_max (ptCx ptCy : Int) (maxIter fuel : Nat) (z : Int × Int) :
    iterateEscapeFuel ptCx ptCy maxIter fuel z ≤ maxIter := by
  induction fuel generalizing z with
  | zero => exact Nat.le_refl maxIter
  | succ f ih =>
    rcases z with ⟨zx, zy⟩
    simp only [iterateEscapeFuel]
    split
    · exact Nat.sub_le maxIter (f + 1)
    · exact ih _

theorem escape_zmod9_le_9 (ptCx ptCy : Int) : escapeZmod9 ptCx ptCy ≤ 9 :=
  iterate_escape_fuel_le_max ptCx ptCy 9 9 (0, 0)

theorem escape_werracle_le_12 (ptCx ptCy : Int) : escapeWerracle ptCx ptCy ≤ 12 :=
  iterate_escape_fuel_le_max ptCx ptCy 12 12 (0, 0)

/-- Non-constant escape spectrum witness across [1, 9] in pure Init. -/
theorem escape_zmod9_non_constant_spectrum :
    escapeZmod9 140000 0 = 1 ∧
    escapeZmod9 65536 65536 = 2 ∧
    escapeZmod9 32768 40000 = 4 ∧
    escapeZmod9 24576 48192 = 5 ∧
    escapeZmod9 8192 48192 = 7 ∧
    escapeZmod9 24576 31808 = 8 ∧
    escapeZmod9 8192 31808 = 9 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 3: Exact A_8^3 Niemeier Glue Code (|G|=27, min norm 4) vs.
--            A_16 [16, 11, 4] Extended Hamming SECDED & W16-OBS-2 Counterexample
-- ============================================================================

/-- Numerator 9 * ||w_k||^2 = k * (9 - k) for fundamental weight w_k in A_8* / A_8. -/
def a8WeightNum (k : Nat) : Nat :=
  let m := k % 9
  m * (9 - m)

/-- Weyl symmetry of A_8 fundamental weights: ||w_k||^2 = ||w_{9-k}||^2. -/
theorem a8_weight_symmetry :
    ∀ k : Fin 9, a8WeightNum k.val = a8WeightNum (9 - k.val) := by
  decide

/-- Exact integer-cleared A_8^3 glue generator norm-4: 8/9 + 8/9 + 20/9 = 36/9 = 4. -/
theorem a8_cubed_glue_gen_norm4 :
    a8WeightNum 1 + a8WeightNum 1 + a8WeightNum 4 = 36 ∧ 36 = 4 * 9 := by
  constructor <;> rfl

/-- Parameterization of all 27 elements of the Niemeier A_8^3 glue group G = <(1,1,4), (0,3,6)>
    in (Z/9Z)^3, returning 9 * ||g||^2. -/
def a8GlueNorm9 (a : Fin 9) (b : Fin 3) : Nat :=
  let c0 := a.val % 9
  let c1 := (a.val + 3 * b.val) % 9
  let c2 := (4 * a.val + 6 * b.val) % 9
  a8WeightNum c0 + a8WeightNum c1 + a8WeightNum c2

/-- Universal Niemeier A_8^3 glue-code theorem:
    Every one of the 27 glue vectors has EVEN integer squared norm (9 * ||g||^2 = 0 mod 18),
    and every one of the 26 nonzero glue vectors has squared norm >= 4 (no extra norm-2 roots). -/
theorem a8_cubed_all_27_glue_even_and_min_norm4 :
    ∀ (a : Fin 9) (b : Fin 3),
      a8GlueNorm9 a b % 18 = 0 ∧
      ((a.val ≠ 0 ∨ b.val ≠ 0) → 36 ≤ a8GlueNorm9 a b) := by
  decide

/-- Exact [16, 11, 4] Extended Hamming A_16 5-bit syndrome for a single-bit flip at position i.
    Bits 0..3 carry the 4-bit Hamming position syndrome `i` (0..15); bit 4 carries overall parity (1). -/
def a16Syndrome1Bit (i : Fin 16) : Nat :=
  i.val ||| 16

/-- Exact [16, 11, 4] Extended Hamming A_16 5-bit syndrome for a 2-bit flip at positions (i, j):
    XOR of the two single-bit syndromes cancels bit 4 (overall parity = 0) while leaving bits 0..3 = i ^^^ j. -/
def a16Syndrome2Bit (i j : Fin 16) : Nat :=
  (a16Syndrome1Bit i) ^^^ (a16Syndrome1Bit j)

/-- Exact 100% 1-bit SEC: all 16 single-bit flips have distinct non-zero 5-bit syndromes. -/
theorem a16_hamming_sec_unique :
    ∀ i j : Fin 16, a16Syndrome1Bit i ≠ 0 ∧ (i ≠ j → a16Syndrome1Bit i ≠ a16Syndrome1Bit j) := by
  decide

/-- Exact 100% 2-bit DED (d_min = 4, matching A_8^3 minimum nonzero glue norm 4):
    all 120 distinct 2-bit flip pairs produce non-zero syndromes with overall parity = 0,
    strictly disjoint from all 16 single-bit syndromes (overall parity = 1). -/
theorem a16_hamming_ded_disjoint :
    ∀ i j : Fin 16, i ≠ j →
      a16Syndrome2Bit i j ≠ 0 ∧
      (a16Syndrome2Bit i j &&& 16) = 0 ∧
      (a16Syndrome1Bit i &&& 16) = 16 := by
  decide

/-- Structural W16-OBS-2 counterexample model matching local NiemeierA8UmbralMoonshine.lean:110-121:
    structure field defaults do NOT constrain universally quantified `(t : K3TopologySample)`. -/
structure K3TopologySample where
  b0 : Nat := 1
  b1 : Nat := 0
  b2 : Nat := 22
  b3 : Nat := 0
  b4 : Nat := 1

def k3Chi (t : K3TopologySample) : Int :=
  (t.b0 : Int) - (t.b1 : Int) + (t.b2 : Int) - (t.b3 : Int) + (t.b4 : Int)

theorem w16_obs2_k3_unconstrained_counterexample :
    k3Chi ⟨0, 0, 0, 0, 0⟩ = 0 ∧ k3Chi ⟨0, 0, 0, 0, 0⟩ ≠ 24 ∧ k3Chi {} = 24 := by
  refine ⟨rfl, ?_, rfl⟩
  decide

end LeanFnsClean
