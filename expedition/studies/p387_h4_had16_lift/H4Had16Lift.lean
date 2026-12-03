namespace H4Had16Lift

/-!
Pure-`Init` Lean 4.36.0 formalization for `EXP-P387-H4-HAD16-LIFT`:
Kronecker 64D lifting `H_4 ⊗ H_16` (= `H_64` = `FWHT64`) and `H_4 ⊗ Had.16.3`,
dyadic norm scaling, exact Cooley-Tukey factorization `FWHT64 = (H_4 ⊗ I_16)(I_4 ⊗ FWHT16)`,
exact `BW_16^int = 2 D_16 + RM(1,4)` blockwise invariance under `(1/4)(I_4 ⊗ H_16)`,
exact 3-tier algebraic obstruction of `(1/8)(H_4 ⊗ H_16)` on `(BW_16^int)^4`,
Walsh cross-coherence separation of `Had.16.3`, and R5 negative controls.
Zero Mathlib, zero external dependencies, zero `Classical.choice` / `sorryAx`.
-/

/-- Finite sum over `0 .. k-1` of an integer-valued function. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

private theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl
private theorem sumRange_succ (k : Nat) (f : Nat → Int) : sumRange (k + 1) f = sumRange k f + f k := rfl

/-- Finite sum over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumRange n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

/-- Dot product on `Fin n → Int`. -/
def dot {n : Nat} (x y : Fin n → Int) : Int :=
  sumFin (fun i => x i * y i)

/-- Squared Euclidean norm on `Fin n → Int`. -/
def sqNorm {n : Nat} (x : Fin n → Int) : Int :=
  dot x x

/-- Matrix-vector product `(M x) r = ∑_c M r c * x c`. -/
def matVec {m n : Nat} (M : Fin m → Fin n → Int) (x : Fin n → Int) (r : Fin m) : Int :=
  sumFin (fun c => M r c * x c)

/-- Matrix multiplication `(A B) r c = ∑_k A r k * B k c`. -/
def matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int)
    (r : Fin m) (c : Fin n) : Int :=
  sumFin (fun t => A r t * B t c)

/-- Matrix transpose. -/
def matTrans {m n : Nat} (M : Fin m → Fin n → Int) (r : Fin n) (c : Fin m) : Int :=
  M c r

/-- Identity matrix of dimension `n`. -/
def matId (n : Nat) (r c : Fin n) : Int :=
  if r.val = c.val then 1 else 0

/-- Scaled identity matrix `s * I_n`. -/
def scaleId (n : Nat) (s : Int) (r c : Fin n) : Int :=
  if r.val = c.val then s else 0

/-- Standard basis vector `e_k` in dimension `n`. -/
def basisVec {n : Nat} (k : Fin n) (j : Fin n) : Int :=
  if j.val = k.val then 1 else 0

/-- Bit popcount over the lowest 6 bits via direct bit-shifts (fast kernel reduction). -/
def popcount6 (v : Nat) : Nat :=
  (v &&& 1) + ((v >>> 1) &&& 1) + ((v >>> 2) &&& 1) +
  ((v >>> 3) &&& 1) + ((v >>> 4) &&& 1) + ((v >>> 5) &&& 1)

/-- Sylvester Walsh-Hadamard entry `(-1)^{popcount6(r & c)}`. -/
def hadWalsh (n : Nat) (r c : Fin n) : Int :=
  if popcount6 (r.val &&& c.val) % 2 = 0 then 1 else -1

/-- Unnormalized `4×4`, `16×16`, and `64×64` Sylvester Walsh-Hadamard matrices. -/
def H4 : Fin 4 → Fin 4 → Int := hadWalsh 4
def H16 : Fin 16 → Fin 16 → Int := hadWalsh 16
def H64 : Fin 64 → Fin 64 → Int := hadWalsh 64

/-- Identity matrices `I_4`, `I_16`, `I_64`. -/
def I4 : Fin 4 → Fin 4 → Int := matId 4
def I16 : Fin 16 → Fin 16 → Int := matId 16
def I64 : Fin 64 → Fin 64 → Int := matId 64

/-- Exact Sloane Class-III `Had.16.3` row negative-entry bitmasks (`bit c = 1` iff entry is `-1`). -/
def had163NegMask (r : Fin 16) : Nat :=
  match r.val with
  | 0 => 0x0000 | 1 => 0xAAAA | 2 => 0xCCCC | 3 => 0x6666
  | 4 => 0xF0F0 | 5 => 0x5A5A | 6 => 0x3C3C | 7 => 0x9696
  | 8 => 0xFF00 | 9 => 0x17E8 | 10 => 0x8B74 | 11 => 0x639C
  | 12 => 0x2DD2 | 13 => 0xC53A | 14 => 0x59A6 | _ => 0xB14E

/-- Unnormalized `16×16` Sloane Class-III `Had.16.3` matrix with entries in `{-1, +1}`. -/
def Had163 (r c : Fin 16) : Int :=
  if ((had163NegMask r >>> c.val) &&& 1) = 1 then -1 else 1

/-- Kronecker product `A ⊗ B` of a `4×4` matrix `A` and a `16×16` matrix `B`. -/
def kron4x16 (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int)
    (r c : Fin 64) : Int :=
  A ⟨r.val / 16, by omega⟩ ⟨c.val / 16, by omega⟩ *
  B ⟨r.val % 16, by omega⟩ ⟨c.val % 16, by omega⟩

/-- The 64D Kronecker operators studied in `EXP-P387-H4-HAD16-LIFT`. -/
def H4_kron_H16 : Fin 64 → Fin 64 → Int := kron4x16 H4 H16
def H4_kron_Had163 : Fin 64 → Fin 64 → Int := kron4x16 H4 Had163
def I4_kron_H16 : Fin 64 → Fin 64 → Int := kron4x16 I4 H16
def I4_kron_Had163 : Fin 64 → Fin 64 → Int := kron4x16 I4 Had163

/-- Extract 16D block `b ∈ Fin 4` from a 64D vector `x : Fin 64 → Int`. -/
def block16 (x : Fin 64 → Int) (b : Fin 4) (j : Fin 16) : Int :=
  x ⟨16 * b.val + j.val, by omega⟩

/-- Embed a 16D vector into block `0` of `Fin 64 → Int` (zeros in blocks `1..3`). -/
def block0Lift (v : Fin 16 → Int) (i : Fin 64) : Int :=
  if h : i.val < 16 then v ⟨i.val, h⟩ else 0

/-- One butterfly stage on dimension `n` along bit position `bit`. -/
def fwhtStageN (n : Nat) (bit : Nat) (x : Fin n → Int) (r : Fin n) : Int :=
  if h : (r.val ^^^ (1 <<< bit)) < n then
    if (r.val &&& (1 <<< bit)) = 0 then
      x r + x ⟨r.val ^^^ (1 <<< bit), h⟩
    else
      x ⟨r.val ^^^ (1 <<< bit), h⟩ - x r
  else 0

/-- Exact 2-stage `FWHT4`, 4-stage `FWHT16`, and 6-stage `FWHT64`. -/
def fwht4 (x : Fin 4 → Int) : Fin 4 → Int :=
  fwhtStageN 4 1 (fwhtStageN 4 0 x)

def fwht16 (x : Fin 16 → Int) : Fin 16 → Int :=
  fwhtStageN 16 3 (fwhtStageN 16 2 (fwhtStageN 16 1 (fwhtStageN 16 0 x)))

def fwht64 (x : Fin 64 → Int) : Fin 64 → Int :=
  fwhtStageN 64 5 (fwhtStageN 64 4 (fwhtStageN 64 3 (fwhtStageN 64 2 (fwhtStageN 64 1 (fwhtStageN 64 0 x)))))

/-! ### Private `ite`/`dite` and `Fin 64` Helpers (Zero Deprecation Warnings) -/

private theorem dite_pos {α : Sort u} {p : Prop} [Decidable p]
    {t : p → α} {e : ¬p → α} (h : p) : (if hp : p then t hp else e hp) = t h := by
  split
  · rfl
  · contradiction

private theorem dite_neg {α : Sort u} {p : Prop} [Decidable p]
    {t : p → α} {e : ¬p → α} (h : ¬p) : (if hp : p then t hp else e hp) = e h := by
  split
  · contradiction
  · rfl

private theorem ite_pos {α : Sort u} {p : Prop} [Decidable p]
    {t e : α} (h : p) : (if p then t else e) = t := by
  split
  · rfl
  · contradiction

private theorem ite_neg {α : Sort u} {p : Prop} [Decidable p]
    {t e : α} (h : ¬p) : (if p then t else e) = e := by
  split
  · contradiction
  · rfl

private theorem fin64_decomp (i : Fin 64) :
    i = ⟨16 * (i.val / 16) + i.val % 16, by omega⟩ :=
  Fin.ext (show i.val = 16 * (i.val / 16) + i.val % 16 by omega)

/-! ### Section 1: Universal `sumRange` and `sumFin` Algebra -/

theorem sumRange_congr {k : Nat} {f g : Nat → Int}
    (h : ∀ i, i < k → f i = g i) : sumRange k f = sumRange k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumRange_zero_fn (k : Nat) : sumRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, ih, Int.add_zero]

theorem sumRange_add (k : Nat) (f g : Nat → Int) :
    sumRange k (fun i => f i + g i) = sumRange k f + sumRange k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    have h : ∀ a b c d : Int, (a + b) + (c + d) = (a + c) + (b + d) := by intro a b c d; omega
    exact h _ _ _ _

theorem sumRange_neg (k : Nat) (f : Nat → Int) :
    sumRange k (fun i => -f i) = -sumRange k f := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih]
    have h : ∀ a b : Int, -a + -b = -(a + b) := by intro a b; omega
    exact h _ _

theorem sumRange_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumRange k (fun i => c * f i) = c * sumRange k f := by
  induction k with
  | zero => exact (Int.mul_zero c).symm
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    sumRange k (fun i => f i * c) = sumRange k f * c := by
  induction k with
  | zero => exact (Int.zero_mul c).symm
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    exact (sumRange_zero_fn n).symm
  | succ k ih =>
    rw [sumRange_succ, ih]
    have h : sumRange n (fun j => sumRange (k + 1) (fun i => f i j)) =
             sumRange n (fun j => sumRange k (fun i => f i j) + f k j) := rfl
    rw [h, sumRange_add]

theorem sumRange_add_len (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero =>
    rw [Nat.add_zero, sumRange_zero, Int.add_zero]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, sumRange_succ, ih, sumRange_succ, Int.add_assoc]

theorem sumRange_split (m n : Nat) (f : Nat → Int) :
    sumRange (m * n) f = sumRange m (fun b => sumRange n (fun j => f (b * n + j))) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ k ih =>
    rw [Nat.succ_mul, sumRange_add_len, ih, sumRange_succ]

theorem sumRange_single (k idx : Nat) (v : Int) (hidx : idx < k) :
    sumRange k (fun i => if i = idx then v else 0) = v := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [sumRange_succ]
    by_cases heq : m = idx
    · subst heq
      have hzero : sumRange m (fun i => if i = m then v else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => ite_neg (by omega))]
        exact sumRange_zero_fn m
      rw [hzero]
      change 0 + (if m = m then v else 0) = v
      rw [ite_pos rfl, Int.zero_add]
    · have hlt : idx < m := by omega
      rw [ih hlt]
      change v + (if m = idx then v else 0) = v
      rw [ite_neg heq, Int.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  rw [← sumRange_add]
  apply sumRange_congr
  intro i hi
  rw [dite_pos hi, dite_pos hi, dite_pos hi]

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun i => -f i) = -sumFin f := by
  unfold sumFin
  rw [← sumRange_neg]
  apply sumRange_congr
  intro i hi
  rw [dite_pos hi, dite_pos hi]

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro i hi
  rw [dite_pos hi, dite_pos hi]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  unfold sumFin
  rw [← sumRange_mul_right]
  apply sumRange_congr
  intro i hi
  rw [dite_pos hi, dite_pos hi]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  unfold sumFin
  apply sumRange_congr
  intro i hi
  rw [dite_pos hi, dite_pos hi, h ⟨i, hi⟩]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  unfold sumFin
  have h1 :
      sumRange m (fun i => if hi : i < m then sumRange n (fun j => if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0) =
      sumRange m (fun i => sumRange n (fun j => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0)) := by
    apply sumRange_congr
    intro i hi
    rw [dite_pos hi]
    apply sumRange_congr
    intro j hj
    rw [dite_pos hj, dite_pos hi, dite_pos hj]
  have h2 :
      sumRange n (fun j => sumRange m (fun i => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0)) =
      sumRange n (fun j => if hj : j < n then sumRange m (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0) := by
    apply sumRange_congr
    intro j hj
    rw [dite_pos hj]
    apply sumRange_congr
    intro i hi
    rw [dite_pos hi, dite_pos hi, dite_pos hj]
  exact Eq.trans h1 (Eq.trans (sumRange_swap m n _) h2)

theorem sumFin_single_mul {n : Nat} (k : Fin n) (g : Fin n → Int) :
    sumFin (fun i => (if i.val = k.val then (1 : Int) else 0) * g i) = g k := by
  unfold sumFin
  have h1 :
      sumRange n (fun i => if h : i < n then (if i = k.val then (1 : Int) else 0) * g ⟨i, h⟩ else 0) =
      sumRange n (fun i => if i = k.val then g k else 0) := by
    apply sumRange_congr
    intro i hi
    rw [dite_pos hi]
    by_cases heq : i = k.val
    · rw [ite_pos heq, ite_pos heq, Int.one_mul]
      exact congrArg g (Fin.ext heq)
    · rw [ite_neg heq, ite_neg heq, Int.zero_mul]
  exact Eq.trans h1 (sumRange_single n k.val (g k) k.isLt)

theorem sumFin_single_scale {n : Nat} (k : Fin n) (s : Int) (g : Fin n → Int) :
    sumFin (fun i => (if i.val = k.val then s else 0) * g i) = s * g k := by
  have h : (fun i : Fin n => (if i.val = k.val then s else 0) * g i) =
           (fun i : Fin n => s * ((if i.val = k.val then (1 : Int) else 0) * g i)) := by
    funext i
    by_cases heq : i.val = k.val
    · rw [ite_pos heq, ite_pos heq, Int.one_mul]
    · rw [ite_neg heq, ite_neg heq, Int.zero_mul, Int.mul_zero]
  rw [h, sumFin_mul_left, sumFin_single_mul]

/-! ### Section 2: Universal Matrix & Kronecker Orthogonality Theorems -/

theorem matVec_add {m n : Nat} (M : Fin m → Fin n → Int) (x y : Fin n → Int) (r : Fin m) :
    matVec M (fun i => x i + y i) r = matVec M x r + matVec M y r := by
  unfold matVec
  rw [← sumFin_add]
  apply sumFin_congr
  intro c
  exact Int.mul_add (M r c) (x c) (y c)

theorem matVec_smul {m n : Nat} (M : Fin m → Fin n → Int) (a : Int) (x : Fin n → Int) (r : Fin m) :
    matVec M (fun i => a * x i) r = a * matVec M x r := by
  unfold matVec
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro c
  rw [Int.mul_left_comm]

theorem matVec_matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int)
    (x : Fin n → Int) (r : Fin m) :
    matVec A (matVec B x) r = matVec (matMul A B) x r := by
  unfold matVec matMul
  have h1 :
      sumFin (fun t => A r t * sumFin (fun c => B t c * x c)) =
      sumFin (fun t => sumFin (fun c => A r t * (B t c * x c))) := by
    apply sumFin_congr
    intro t
    exact (sumFin_mul_left (A r t) (fun c => B t c * x c)).symm
  have h2 :
      sumFin (fun c => sumFin (fun t => A r t * (B t c * x c))) =
      sumFin (fun c => sumFin (fun t => A r t * B t c) * x c) := by
    apply sumFin_congr
    intro c
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro t
    exact (Int.mul_assoc (A r t) (B t c) (x c)).symm
  exact Eq.trans h1 (Eq.trans (sumFin_swap _) h2)

theorem dot_matVec_left {m n : Nat} (M : Fin m → Fin n → Int)
    (x : Fin n → Int) (y : Fin m → Int) :
    dot (matVec M x) y = dot x (matVec (matTrans M) y) := by
  unfold dot matVec matTrans
  have h1 :
      sumFin (fun r => sumFin (fun c => M r c * x c) * y r) =
      sumFin (fun r => sumFin (fun c => (M r c * x c) * y r)) := by
    apply sumFin_congr
    intro r
    exact (sumFin_mul_right (fun c => M r c * x c) (y r)).symm
  have h2 :
      sumFin (fun c => sumFin (fun r => (M r c * x c) * y r)) =
      sumFin (fun c => x c * sumFin (fun r => M r c * y r)) := by
    apply sumFin_congr
    intro c
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro r
    rw [Int.mul_assoc, Int.mul_left_comm (M r c) (x c) (y r)]
  exact Eq.trans h1 (Eq.trans (sumFin_swap _) h2)

theorem matVec_scaleId_roundtrip {n : Nat} (M : Fin n → Fin n → Int) (s : Int)
    (h : ∀ r c : Fin n, matMul (matTrans M) M r c = scaleId n s r c)
    (x : Fin n → Int) (r : Fin n) :
    matVec (matTrans M) (matVec M x) r = s * x r := by
  rw [matVec_matMul]
  unfold matVec
  have hc : sumFin (fun c => matMul (matTrans M) M r c * x c) =
            sumFin (fun c => (if c.val = r.val then s else 0) * x c) := by
    apply sumFin_congr
    intro c
    rw [h r c]
    unfold scaleId
    by_cases heq : r.val = c.val
    · rw [ite_pos heq, ite_pos heq.symm]
    · rw [ite_neg heq, ite_neg (fun h' => heq h'.symm)]
  rw [hc, sumFin_single_scale]

theorem matVec_scaleId_dot {n : Nat} (M : Fin n → Fin n → Int) (s : Int)
    (h : ∀ r c : Fin n, matMul (matTrans M) M r c = scaleId n s r c)
    (x y : Fin n → Int) :
    dot (matVec M x) (matVec M y) = s * dot x y := by
  rw [dot_matVec_left]
  unfold dot
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [matVec_scaleId_roundtrip M s h y i, Int.mul_left_comm]

theorem matVec_scaleId_sqNorm {n : Nat} (M : Fin n → Fin n → Int) (s : Int)
    (h : ∀ r c : Fin n, matMul (matTrans M) M r c = scaleId n s r c)
    (x : Fin n → Int) :
    sqNorm (matVec M x) = s * sqNorm x :=
  matVec_scaleId_dot M s h x x

theorem kron4x16_trans (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int)
    (r c : Fin 64) :
    matTrans (kron4x16 A B) r c = kron4x16 (matTrans A) (matTrans B) r c := rfl

theorem kron4x16_trans_eq (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int) :
    matTrans (kron4x16 A B) = kron4x16 (matTrans A) (matTrans B) := rfl

theorem kron4x16_mul (A1 A2 : Fin 4 → Fin 4 → Int) (B1 B2 : Fin 16 → Fin 16 → Int)
    (r c : Fin 64) :
    matMul (kron4x16 A1 B1) (kron4x16 A2 B2) r c =
    kron4x16 (matMul A1 A2) (matMul B1 B2) r c := by
  unfold matMul kron4x16 sumFin
  have hsplit := sumRange_split 4 16 (fun i =>
    if h : i < 64 then
      (A1 ⟨r.val / 16, by omega⟩ ⟨i / 16, by omega⟩ *
       B1 ⟨r.val % 16, by omega⟩ ⟨i % 16, by omega⟩) *
      (A2 ⟨i / 16, by omega⟩ ⟨c.val / 16, by omega⟩ *
       B2 ⟨i % 16, by omega⟩ ⟨c.val % 16, by omega⟩)
    else 0)
  have h1 :
      sumRange 64 (fun i =>
        if h : i < 64 then
          (A1 ⟨r.val / 16, by omega⟩ ⟨i / 16, by omega⟩ *
           B1 ⟨r.val % 16, by omega⟩ ⟨i % 16, by omega⟩) *
          (A2 ⟨i / 16, by omega⟩ ⟨c.val / 16, by omega⟩ *
           B2 ⟨i % 16, by omega⟩ ⟨c.val % 16, by omega⟩)
        else 0) =
      sumRange 4 (fun b =>
        (if hb : b < 4 then A1 ⟨r.val / 16, by omega⟩ ⟨b, hb⟩ * A2 ⟨b, hb⟩ ⟨c.val / 16, by omega⟩ else 0) *
        sumRange 16 (fun j =>
          if hj : j < 16 then B1 ⟨r.val % 16, by omega⟩ ⟨j, hj⟩ * B2 ⟨j, hj⟩ ⟨c.val % 16, by omega⟩ else 0)) := by
    refine Eq.trans hsplit ?_
    apply sumRange_congr
    intro b hb
    rw [dite_pos hb, ← sumRange_mul_left]
    apply sumRange_congr
    intro j hj
    have hlt : b * 16 + j < 64 := by omega
    rw [dite_pos hlt, dite_pos hj]
    have hdiv : (b * 16 + j) / 16 = b := by omega
    have hmod : (b * 16 + j) % 16 = j := by omega
    have hfb : (⟨(b * 16 + j) / 16, by omega⟩ : Fin 4) = ⟨b, hb⟩ := Fin.ext hdiv
    have hfj : (⟨(b * 16 + j) % 16, by omega⟩ : Fin 16) = ⟨j, hj⟩ := Fin.ext hmod
    rw [hfb, hfj]
    have hrearr : ∀ (p q u v : Int), (p * q) * (u * v) = (p * u) * (q * v) := by
      intro p q u v
      rw [Int.mul_assoc, ← Int.mul_assoc q u v, Int.mul_comm q u, Int.mul_assoc u q v, ← Int.mul_assoc]
    exact hrearr _ _ _ _
  exact Eq.trans h1 (sumRange_mul_right 4 _ _)

theorem kron4x16_scaleId (a b : Int) (r c : Fin 64) :
    kron4x16 (scaleId 4 a) (scaleId 16 b) r c = scaleId 64 (a * b) r c := by
  unfold kron4x16 scaleId
  by_cases h1 : r.val / 16 = c.val / 16
  · by_cases h2 : r.val % 16 = c.val % 16
    · have hrc : r.val = c.val := by omega
      rw [ite_pos h1, ite_pos h2, ite_pos hrc]
    · have hrc : r.val ≠ c.val := by omega
      rw [ite_pos h1, ite_neg h2, ite_neg hrc, Int.mul_zero]
  · have hrc : r.val ≠ c.val := by omega
    rw [ite_neg h1, ite_neg hrc, Int.zero_mul]

theorem kron4x16_orthog_right (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int)
    (a b : Int)
    (hA : ∀ r c : Fin 4, matMul A (matTrans A) r c = scaleId 4 a r c)
    (hB : ∀ r c : Fin 16, matMul B (matTrans B) r c = scaleId 16 b r c)
    (r c : Fin 64) :
    matMul (kron4x16 A B) (matTrans (kron4x16 A B)) r c = scaleId 64 (a * b) r c := by
  rw [kron4x16_trans_eq, kron4x16_mul]
  unfold kron4x16
  rw [hA ⟨r.val / 16, by omega⟩ ⟨c.val / 16, by omega⟩,
      hB ⟨r.val % 16, by omega⟩ ⟨c.val % 16, by omega⟩]
  exact kron4x16_scaleId a b r c

theorem kron4x16_orthog_left (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int)
    (a b : Int)
    (hA : ∀ r c : Fin 4, matMul (matTrans A) A r c = scaleId 4 a r c)
    (hB : ∀ r c : Fin 16, matMul (matTrans B) B r c = scaleId 16 b r c)
    (r c : Fin 64) :
    matMul (matTrans (kron4x16 A B)) (kron4x16 A B) r c = scaleId 64 (a * b) r c := by
  rw [kron4x16_trans_eq, kron4x16_mul]
  unfold kron4x16
  rw [hA ⟨r.val / 16, by omega⟩ ⟨c.val / 16, by omega⟩,
      hB ⟨r.val % 16, by omega⟩ ⟨c.val % 16, by omega⟩]
  exact kron4x16_scaleId a b r c

theorem kron4x16_matVec_block (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int)
    (x : Fin 64 → Int) (b : Fin 4) (j : Fin 16) :
    block16 (matVec (kron4x16 A B) x) b j =
    sumFin (fun k : Fin 4 => A b k * matVec B (block16 x k) j) := by
  unfold block16 matVec kron4x16 sumFin
  have hsplit := sumRange_split 4 16 (fun i =>
    if h : i < 64 then
      (A ⟨(16 * b.val + j.val) / 16, by omega⟩ ⟨i / 16, by omega⟩ *
       B ⟨(16 * b.val + j.val) % 16, by omega⟩ ⟨i % 16, by omega⟩) *
      x ⟨i, h⟩
    else 0)
  refine Eq.trans hsplit ?_
  apply sumRange_congr
  intro k hk
  rw [dite_pos hk]
  change (sumRange 16 fun t =>
      if h : k * 16 + t < 64 then
        A ⟨(16 * b.val + j.val) / 16, by omega⟩ ⟨(k * 16 + t) / 16, by omega⟩ *
        B ⟨(16 * b.val + j.val) % 16, by omega⟩ ⟨(k * 16 + t) % 16, by omega⟩ *
        x ⟨k * 16 + t, h⟩
      else 0) =
    A b ⟨k, hk⟩ *
      sumRange 16 (fun t => if ht : t < 16 then B j ⟨t, ht⟩ * x ⟨16 * k + t, by omega⟩ else 0)
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro t ht
  have hlt : k * 16 + t < 64 := by omega
  rw [dite_pos hlt, dite_pos ht]
  have hr1 : (16 * b.val + j.val) / 16 = b.val := by omega
  have hr2 : (16 * b.val + j.val) % 16 = j.val := by omega
  have hc1 : (k * 16 + t) / 16 = k := by omega
  have hc2 : (k * 16 + t) % 16 = t := by omega
  have hfb : (⟨(16 * b.val + j.val) / 16, by omega⟩ : Fin 4) = b := Fin.ext hr1
  have hfj : (⟨(16 * b.val + j.val) % 16, by omega⟩ : Fin 16) = j := Fin.ext hr2
  have hfk : (⟨(k * 16 + t) / 16, by omega⟩ : Fin 4) = ⟨k, hk⟩ := Fin.ext hc1
  have hft : (⟨(k * 16 + t) % 16, by omega⟩ : Fin 16) = ⟨t, ht⟩ := Fin.ext hc2
  have hfx : (⟨k * 16 + t, hlt⟩ : Fin 64) = ⟨16 * k + t, by omega⟩ :=
    Fin.ext (show k * 16 + t = 16 * k + t by omega)
  rw [hfb, hfj, hfk, hft, hfx, Int.mul_assoc]

/-! ### Section 3: Base 4×4 and 16×16 Matrix Theorems (Decidable, `0` Axioms) -/

theorem H4_symm : ∀ r c : Fin 4, matTrans H4 r c = H4 r c := by decide
theorem H4_orthog_right : ∀ r c : Fin 4, matMul H4 (matTrans H4) r c = scaleId 4 4 r c := by decide
theorem H4_orthog_left : ∀ r c : Fin 4, matMul (matTrans H4) H4 r c = scaleId 4 4 r c := by decide

theorem I4_orthog_right : ∀ r c : Fin 4, matMul I4 (matTrans I4) r c = scaleId 4 1 r c := by decide
theorem I4_orthog_left : ∀ r c : Fin 4, matMul (matTrans I4) I4 r c = scaleId 4 1 r c := by decide

theorem H16_symm : ∀ r c : Fin 16, matTrans H16 r c = H16 r c := by decide
theorem H16_orthog_right : ∀ r c : Fin 16, matMul H16 (matTrans H16) r c = scaleId 16 16 r c := by decide
theorem H16_orthog_left : ∀ r c : Fin 16, matMul (matTrans H16) H16 r c = scaleId 16 16 r c := by decide

theorem Had163_orthog_right : ∀ r c : Fin 16, matMul Had163 (matTrans Had163) r c = scaleId 16 16 r c := by decide
theorem Had163_orthog_left : ∀ r c : Fin 16, matMul (matTrans Had163) Had163 r c = scaleId 16 16 r c := by decide

/-- Critical engineering theorem: Sloane Class-III `Had.16.3` is NOT symmetric and NOT involutive. -/
theorem Had163_not_symm : ∃ r c : Fin 16, Had163 r c ≠ Had163 c r := by
  refine ⟨⟨1, by omega⟩, ⟨9, by omega⟩, ?_⟩
  decide

theorem Had163_not_involutive : ∃ r c : Fin 16, matMul Had163 Had163 r c ≠ scaleId 16 16 r c := by
  refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
  decide

/-! ### Section 4: Exact 64D Kronecker Theorems (`H_4 ⊗ H_16 = H_64` & `H_4 ⊗ Had.16.3`) -/

private theorem popcount6_split (r c : Fin 64) :
    popcount6 (r.val &&& c.val) % 2 =
    (popcount6 ((r.val / 16) &&& (c.val / 16)) + popcount6 ((r.val % 16) &&& (c.val % 16))) % 2 := by
  revert r c
  decide

/-- Exact entrywise equivalence `H_4 ⊗ H_16 = H_64`. -/
theorem H4_kron_H16_eq_H64 (r c : Fin 64) : H4_kron_H16 r c = H64 r c := by
  unfold H4_kron_H16 kron4x16 H4 H16 H64 hadWalsh
  have hp := popcount6_split r c
  have ha : popcount6 ((r.val / 16) &&& (c.val / 16)) % 2 = 0 ∨
            popcount6 ((r.val / 16) &&& (c.val / 16)) % 2 = 1 := by omega
  have hb : popcount6 ((r.val % 16) &&& (c.val % 16)) % 2 = 0 ∨
            popcount6 ((r.val % 16) &&& (c.val % 16)) % 2 = 1 := by omega
  rcases ha with ha0 | ha1
  · rcases hb with hb0 | hb1
    · have hs : popcount6 (r.val &&& c.val) % 2 = 0 := by omega
      rw [ite_pos ha0, ite_pos hb0, ite_pos hs]; rfl
    · have hs : popcount6 (r.val &&& c.val) % 2 ≠ 0 := by omega
      have hbne : popcount6 ((r.val % 16) &&& (c.val % 16)) % 2 ≠ 0 := by omega
      rw [ite_pos ha0, ite_neg hbne, ite_neg hs]; rfl
  · rcases hb with hb0 | hb1
    · have hs : popcount6 (r.val &&& c.val) % 2 ≠ 0 := by omega
      have hane : popcount6 ((r.val / 16) &&& (c.val / 16)) % 2 ≠ 0 := by omega
      rw [ite_neg hane, ite_pos hb0, ite_neg hs]; rfl
    · have hs : popcount6 (r.val &&& c.val) % 2 = 0 := by omega
      have hane : popcount6 ((r.val / 16) &&& (c.val / 16)) % 2 ≠ 0 := by omega
      have hbne : popcount6 ((r.val % 16) &&& (c.val % 16)) % 2 ≠ 0 := by omega
      rw [ite_neg hane, ite_neg hbne, ite_pos hs]; rfl

theorem H4_kron_H16_symm (r c : Fin 64) : matTrans H4_kron_H16 r c = H4_kron_H16 r c := by
  unfold matTrans H4_kron_H16 kron4x16
  rw [← H4_symm ⟨r.val / 16, by omega⟩ ⟨c.val / 16, by omega⟩,
      ← H16_symm ⟨r.val % 16, by omega⟩ ⟨c.val % 16, by omega⟩]
  rfl

theorem H4_kron_H16_orthog_right (r c : Fin 64) :
    matMul H4_kron_H16 (matTrans H4_kron_H16) r c = scaleId 64 64 r c :=
  kron4x16_orthog_right H4 H16 4 16 H4_orthog_right H16_orthog_right r c

theorem H4_kron_H16_orthog_left (r c : Fin 64) :
    matMul (matTrans H4_kron_H16) H4_kron_H16 r c = scaleId 64 64 r c :=
  kron4x16_orthog_left H4 H16 4 16 H4_orthog_left H16_orthog_left r c

theorem H64_orthog_right (r c : Fin 64) :
    matMul H64 (matTrans H64) r c = scaleId 64 64 r c := by
  have heq : H64 = H4_kron_H16 := by funext i j; exact (H4_kron_H16_eq_H64 i j).symm
  rw [heq]
  exact H4_kron_H16_orthog_right r c

theorem H4_kron_H16_involutive (x : Fin 64 → Int) (r : Fin 64) :
    matVec H4_kron_H16 (matVec H4_kron_H16 x) r = 64 * x r := by
  have ht : matTrans H4_kron_H16 = H4_kron_H16 := by funext i j; exact H4_kron_H16_symm i j
  have h1 := matVec_scaleId_roundtrip H4_kron_H16 64 H4_kron_H16_orthog_left x r
  rw [ht] at h1
  exact h1

theorem H4_kron_H16_dot_scale (x y : Fin 64 → Int) :
    dot (matVec H4_kron_H16 x) (matVec H4_kron_H16 y) = 64 * dot x y :=
  matVec_scaleId_dot H4_kron_H16 64 H4_kron_H16_orthog_left x y

theorem H4_kron_H16_sqNorm_scale (x : Fin 64 → Int) :
    sqNorm (matVec H4_kron_H16 x) = 64 * sqNorm x :=
  matVec_scaleId_sqNorm H4_kron_H16 64 H4_kron_H16_orthog_left x

/-- Kronecker orthogonality and exact dyadic norm scaling of `H_4 ⊗ Had.16.3`. -/
theorem H4_kron_Had163_orthog_right (r c : Fin 64) :
    matMul H4_kron_Had163 (matTrans H4_kron_Had163) r c = scaleId 64 64 r c :=
  kron4x16_orthog_right H4 Had163 4 16 H4_orthog_right Had163_orthog_right r c

theorem H4_kron_Had163_orthog_left (r c : Fin 64) :
    matMul (matTrans H4_kron_Had163) H4_kron_Had163 r c = scaleId 64 64 r c :=
  kron4x16_orthog_left H4 Had163 4 16 H4_orthog_left Had163_orthog_left r c

theorem H4_kron_Had163_roundtrip_left (x : Fin 64 → Int) (r : Fin 64) :
    matVec (matTrans H4_kron_Had163) (matVec H4_kron_Had163 x) r = 64 * x r :=
  matVec_scaleId_roundtrip H4_kron_Had163 64 H4_kron_Had163_orthog_left x r

theorem H4_kron_Had163_roundtrip_right (x : Fin 64 → Int) (r : Fin 64) :
    matVec H4_kron_Had163 (matVec (matTrans H4_kron_Had163) x) r = 64 * x r :=
  matVec_scaleId_roundtrip (matTrans H4_kron_Had163) 64 H4_kron_Had163_orthog_right x r

theorem H4_kron_Had163_dot_scale (x y : Fin 64 → Int) :
    dot (matVec H4_kron_Had163 x) (matVec H4_kron_Had163 y) = 64 * dot x y :=
  matVec_scaleId_dot H4_kron_Had163 64 H4_kron_Had163_orthog_left x y

theorem H4_kron_Had163_sqNorm_scale (x : Fin 64 → Int) :
    sqNorm (matVec H4_kron_Had163 x) = 64 * sqNorm x :=
  matVec_scaleId_sqNorm H4_kron_Had163 64 H4_kron_Had163_orthog_left x

theorem H4_kron_Had163_trans_sqNorm_scale (x : Fin 64 → Int) :
    sqNorm (matVec (matTrans H4_kron_Had163) x) = 64 * sqNorm x :=
  matVec_scaleId_sqNorm (matTrans H4_kron_Had163) 64 H4_kron_Had163_orthog_right x

/-- `H_4 ⊗ Had.16.3` is strictly distinct from `H_64`, non-symmetric, and NOT involutive (`U^2 ≠ I`). -/
theorem H4_kron_Had163_ne_H64 : ∃ r c : Fin 64, H4_kron_Had163 r c ≠ H64 r c := by
  refine ⟨⟨9, by omega⟩, ⟨1, by omega⟩, ?_⟩
  decide

theorem H4_kron_Had163_not_symm : ∃ r c : Fin 64, H4_kron_Had163 r c ≠ H4_kron_Had163 c r := by
  refine ⟨⟨1, by omega⟩, ⟨9, by omega⟩, ?_⟩
  decide

theorem H4_kron_Had163_not_involutive :
    ∃ r c : Fin 64, matMul H4_kron_Had163 H4_kron_Had163 r c ≠ scaleId 64 64 r c := by
  refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
  rw [H4_kron_Had163, kron4x16_mul]
  decide

/-- Blockwise 16D operators `I_4 ⊗ H_16` and `I_4 ⊗ Had.16.3` scale squared norm by `16`. -/
theorem I4_kron_H16_orthog_left (r c : Fin 64) :
    matMul (matTrans I4_kron_H16) I4_kron_H16 r c = scaleId 64 16 r c :=
  kron4x16_orthog_left I4 H16 1 16 I4_orthog_left H16_orthog_left r c

theorem I4_kron_H16_sqNorm_scale (x : Fin 64 → Int) :
    sqNorm (matVec I4_kron_H16 x) = 16 * sqNorm x :=
  matVec_scaleId_sqNorm I4_kron_H16 16 I4_kron_H16_orthog_left x

theorem I4_kron_Had163_orthog_left (r c : Fin 64) :
    matMul (matTrans I4_kron_Had163) I4_kron_Had163 r c = scaleId 64 16 r c :=
  kron4x16_orthog_left I4 Had163 1 16 I4_orthog_left Had163_orthog_left r c

theorem I4_kron_Had163_sqNorm_scale (x : Fin 64 → Int) :
    sqNorm (matVec I4_kron_Had163 x) = 16 * sqNorm x :=
  matVec_scaleId_sqNorm I4_kron_Had163 16 I4_kron_Had163_orthog_left x

/-- Every entry of `H_4 ⊗ H_16` and `H_4 ⊗ Had.16.3` is `±1` (so `(1/8)·` has exact dyadic `±2^{-3}` entries, `0` BF16 cast error). -/
theorem H4_kron_H16_entry_pm1 (r c : Fin 64) :
    H4_kron_H16 r c = 1 ∨ H4_kron_H16 r c = -1 := by
  rw [H4_kron_H16_eq_H64]
  unfold H64 hadWalsh
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem H4_kron_Had163_entry_pm1 (r c : Fin 64) :
    H4_kron_Had163 r c = 1 ∨ H4_kron_Had163 r c = -1 := by
  unfold H4_kron_Had163 kron4x16 H4 hadWalsh Had163
  split <;> split
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Section 5: Universal Cooley-Tukey / Kronecker Proof `fwht64 x = (H_4 ⊗ H_16) x = H_64 x` -/

private theorem fwhtStageN_add (n b : Nat) (x y : Fin n → Int) (r : Fin n) :
    fwhtStageN n b (fun i => x i + y i) r = fwhtStageN n b x r + fwhtStageN n b y r := by
  unfold fwhtStageN
  by_cases hlt : (r.val ^^^ (1 <<< b)) < n
  · rw [dite_pos hlt, dite_pos hlt, dite_pos hlt]
    by_cases hbit : (r.val &&& (1 <<< b)) = 0
    · rw [ite_pos hbit, ite_pos hbit, ite_pos hbit]
      have h : ∀ p q u v : Int, (p + q) + (u + v) = (p + u) + (q + v) := by intro p q u v; omega
      exact h _ _ _ _
    · rw [ite_neg hbit, ite_neg hbit, ite_neg hbit]
      have h : ∀ p q u v : Int, (p + q) - (u + v) = (p - u) + (q - v) := by intro p q u v; omega
      exact h _ _ _ _
  · rw [dite_neg hlt, dite_neg hlt, dite_neg hlt]
    rfl

private theorem fwhtStageN_smul (n b : Nat) (a : Int) (x : Fin n → Int) (r : Fin n) :
    fwhtStageN n b (fun i => a * x i) r = a * fwhtStageN n b x r := by
  unfold fwhtStageN
  by_cases hlt : (r.val ^^^ (1 <<< b)) < n
  · rw [dite_pos hlt, dite_pos hlt]
    by_cases hbit : (r.val &&& (1 <<< b)) = 0
    · rw [ite_pos hbit, ite_pos hbit]
      exact (Int.mul_add a _ _).symm
    · rw [ite_neg hbit, ite_neg hbit]
      exact (Int.mul_sub a _ _).symm
  · rw [dite_neg hlt, dite_neg hlt]
    exact (Int.mul_zero a).symm

private theorem fwhtStageN_zero (n b : Nat) (r : Fin n) :
    fwhtStageN n b (fun _ => 0) r = 0 := by
  unfold fwhtStageN
  by_cases hlt : (r.val ^^^ (1 <<< b)) < n
  · rw [dite_pos hlt]
    by_cases hbit : (r.val &&& (1 <<< b)) = 0
    · rw [ite_pos hbit]; rfl
    · rw [ite_neg hbit]; rfl
  · rw [dite_neg hlt]

private theorem vecN_basis_expand {n : Nat} (x : Fin n → Int) (i : Fin n) :
    x i = sumRange n (fun t => if h : t < n then x ⟨t, h⟩ * basisVec ⟨t, h⟩ i else 0) := by
  have h1 : sumRange n (fun t => if h : t < n then x ⟨t, h⟩ * basisVec ⟨t, h⟩ i else 0) =
            sumRange n (fun t => if t = i.val then x i else 0) := by
    apply sumRange_congr
    intro t ht
    rw [dite_pos ht]
    unfold basisVec
    by_cases heq : t = i.val
    · rw [ite_pos heq.symm, ite_pos heq, Int.mul_one]
      exact congrArg x (Fin.ext heq)
    · rw [ite_neg (fun h => heq h.symm), ite_neg heq, Int.mul_zero]
  exact Eq.trans (sumRange_single n i.val (x i) i.isLt).symm h1.symm

private theorem fwht16_add (x y : Fin 16 → Int) (r : Fin 16) :
    fwht16 (fun i => x i + y i) r = fwht16 x r + fwht16 y r := by
  unfold fwht16
  rw [show fwhtStageN 16 0 (fun i => x i + y i) = fun i => fwhtStageN 16 0 x i + fwhtStageN 16 0 y i from
        funext (fwhtStageN_add 16 0 x y)]
  rw [show fwhtStageN 16 1 (fun i => fwhtStageN 16 0 x i + fwhtStageN 16 0 y i) =
        fun i => fwhtStageN 16 1 (fwhtStageN 16 0 x) i + fwhtStageN 16 1 (fwhtStageN 16 0 y) i from
        funext (fwhtStageN_add 16 1 _ _)]
  rw [show fwhtStageN 16 2 (fun i => fwhtStageN 16 1 (fwhtStageN 16 0 x) i + fwhtStageN 16 1 (fwhtStageN 16 0 y) i) =
        fun i => fwhtStageN 16 2 (fwhtStageN 16 1 (fwhtStageN 16 0 x)) i + fwhtStageN 16 2 (fwhtStageN 16 1 (fwhtStageN 16 0 y)) i from
        funext (fwhtStageN_add 16 2 _ _)]
  exact fwhtStageN_add 16 3 _ _ r

private theorem fwht16_smul (a : Int) (x : Fin 16 → Int) (r : Fin 16) :
    fwht16 (fun i => a * x i) r = a * fwht16 x r := by
  unfold fwht16
  rw [show fwhtStageN 16 0 (fun i => a * x i) = fun i => a * fwhtStageN 16 0 x i from
        funext (fwhtStageN_smul 16 0 a x)]
  rw [show fwhtStageN 16 1 (fun i => a * fwhtStageN 16 0 x i) = fun i => a * fwhtStageN 16 1 (fwhtStageN 16 0 x) i from
        funext (fwhtStageN_smul 16 1 a _)]
  rw [show fwhtStageN 16 2 (fun i => a * fwhtStageN 16 1 (fwhtStageN 16 0 x) i) =
        fun i => a * fwhtStageN 16 2 (fwhtStageN 16 1 (fwhtStageN 16 0 x)) i from
        funext (fwhtStageN_smul 16 2 a _)]
  exact fwhtStageN_smul 16 3 a _ r

private theorem fwht16_zero (r : Fin 16) : fwht16 (fun _ => 0) r = 0 := by
  unfold fwht16
  rw [show fwhtStageN 16 0 (fun _ => 0) = fun _ => 0 from funext (fwhtStageN_zero 16 0)]
  rw [show fwhtStageN 16 1 (fun _ => 0) = fun _ => 0 from funext (fwhtStageN_zero 16 1)]
  rw [show fwhtStageN 16 2 (fun _ => 0) = fun _ => 0 from funext (fwhtStageN_zero 16 2)]
  exact fwhtStageN_zero 16 3 r

private theorem fwht16_sumRange (k : Nat) (F : Nat → Fin 16 → Int) (r : Fin 16) :
    fwht16 (fun i => sumRange k (fun t => F t i)) r = sumRange k (fun t => fwht16 (F t) r) := by
  induction k with
  | zero => exact fwht16_zero r
  | succ m ih =>
    have hstep : (fun i => sumRange (m + 1) (fun t => F t i)) =
                 (fun i => sumRange m (fun t => F t i) + F m i) := rfl
    rw [hstep, fwht16_add, ih, sumRange_succ]

private theorem fwht16_basis : ∀ c r : Fin 16, fwht16 (basisVec c) r = H16 r c := by decide

theorem fwht16_eq_H16_matVec (x : Fin 16 → Int) (r : Fin 16) :
    fwht16 x r = matVec H16 x r := by
  have hx : x = fun i => sumRange 16 (fun t => if h : t < 16 then x ⟨t, h⟩ * basisVec ⟨t, h⟩ i else 0) :=
    funext (vecN_basis_expand x)
  conv => lhs; rw [hx]
  rw [fwht16_sumRange]
  unfold matVec sumFin
  apply sumRange_congr
  intro t ht
  rw [dite_pos ht]
  have hfn : (fun i : Fin 16 => if h : t < 16 then x ⟨t, h⟩ * basisVec ⟨t, h⟩ i else 0) =
             (fun i : Fin 16 => x ⟨t, ht⟩ * basisVec ⟨t, ht⟩ i) := by
    funext i; rw [dite_pos ht]
  rw [hfn, fwht16_smul, fwht16_basis, Int.mul_comm]

private theorem fwht4_add (x y : Fin 4 → Int) (r : Fin 4) :
    fwht4 (fun i => x i + y i) r = fwht4 x r + fwht4 y r := by
  unfold fwht4
  rw [show fwhtStageN 4 0 (fun i => x i + y i) = fun i => fwhtStageN 4 0 x i + fwhtStageN 4 0 y i from
        funext (fwhtStageN_add 4 0 x y)]
  exact fwhtStageN_add 4 1 _ _ r

private theorem fwht4_smul (a : Int) (x : Fin 4 → Int) (r : Fin 4) :
    fwht4 (fun i => a * x i) r = a * fwht4 x r := by
  unfold fwht4
  rw [show fwhtStageN 4 0 (fun i => a * x i) = fun i => a * fwhtStageN 4 0 x i from
        funext (fwhtStageN_smul 4 0 a x)]
  exact fwhtStageN_smul 4 1 a _ r

private theorem fwht4_zero (r : Fin 4) : fwht4 (fun _ => 0) r = 0 := by
  unfold fwht4
  rw [show fwhtStageN 4 0 (fun _ => 0) = fun _ => 0 from funext (fwhtStageN_zero 4 0)]
  exact fwhtStageN_zero 4 1 r

private theorem fwht4_sumRange (k : Nat) (F : Nat → Fin 4 → Int) (r : Fin 4) :
    fwht4 (fun i => sumRange k (fun t => F t i)) r = sumRange k (fun t => fwht4 (F t) r) := by
  induction k with
  | zero => exact fwht4_zero r
  | succ m ih =>
    have hstep : (fun i => sumRange (m + 1) (fun t => F t i)) =
                 (fun i => sumRange m (fun t => F t i) + F m i) := rfl
    rw [hstep, fwht4_add, ih, sumRange_succ]

private theorem fwht4_basis : ∀ c r : Fin 4, fwht4 (basisVec c) r = H4 r c := by decide

theorem fwht4_eq_H4_matVec (x : Fin 4 → Int) (r : Fin 4) :
    fwht4 x r = matVec H4 x r := by
  have hx : x = fun i => sumRange 4 (fun t => if h : t < 4 then x ⟨t, h⟩ * basisVec ⟨t, h⟩ i else 0) :=
    funext (vecN_basis_expand x)
  conv => lhs; rw [hx]
  rw [fwht4_sumRange]
  unfold matVec sumFin
  apply sumRange_congr
  intro t ht
  rw [dite_pos ht]
  have hfn : (fun i : Fin 4 => if h : t < 4 then x ⟨t, h⟩ * basisVec ⟨t, h⟩ i else 0) =
             (fun i : Fin 4 => x ⟨t, ht⟩ * basisVec ⟨t, ht⟩ i) := by
    funext i; rw [dite_pos ht]
  rw [hfn, fwht4_smul, fwht4_basis, Int.mul_comm]

private theorem lowBit_xor_block (bit : Fin 4) (b : Fin 4) (j : Fin 16) :
    (16 * b.val + j.val) ^^^ (1 <<< bit.val) = 16 * b.val + (j.val ^^^ (1 <<< bit.val)) ∧
    ((16 * b.val + j.val) &&& (1 <<< bit.val)) = (j.val &&& (1 <<< bit.val)) ∧
    j.val ^^^ (1 <<< bit.val) < 16 := by
  revert bit b j
  decide

private theorem highBit_xor_block (bit : Fin 2) (b : Fin 4) (j : Fin 16) :
    (16 * b.val + j.val) ^^^ (1 <<< (bit.val + 4)) = 16 * (b.val ^^^ (1 <<< bit.val)) + j.val ∧
    (((16 * b.val + j.val) &&& (1 <<< (bit.val + 4)) = 0) ↔ ((b.val &&& (1 <<< bit.val)) = 0)) ∧
    b.val ^^^ (1 <<< bit.val) < 4 := by
  revert bit b j
  decide

private theorem fwhtStage64_low_block (bit : Fin 4) (x : Fin 64 → Int) (b : Fin 4) (j : Fin 16) :
    block16 (fwhtStageN 64 bit.val x) b j = fwhtStageN 16 bit.val (block16 x b) j := by
  unfold block16 fwhtStageN
  have hb := lowBit_xor_block bit b j
  have hlt64 : (16 * b.val + j.val) ^^^ (1 <<< bit.val) < 64 := by omega
  have hlt16 : j.val ^^^ (1 <<< bit.val) < 16 := hb.2.2
  rw [dite_pos hlt64, dite_pos hlt16, hb.2.1]
  have hfin : (⟨(16 * b.val + j.val) ^^^ (1 <<< bit.val), hlt64⟩ : Fin 64) =
              ⟨16 * b.val + (j.val ^^^ (1 <<< bit.val)), by omega⟩ := Fin.ext hb.1
  rw [hfin]

private theorem fwhtStage64_high_block (bit : Fin 2) (x : Fin 64 → Int) (b : Fin 4) (j : Fin 16) :
    block16 (fwhtStageN 64 (bit.val + 4) x) b j =
    fwhtStageN 4 bit.val (fun k => block16 x k j) b := by
  unfold block16 fwhtStageN
  have hb := highBit_xor_block bit b j
  have hlt64 : (16 * b.val + j.val) ^^^ (1 <<< (bit.val + 4)) < 64 := by omega
  have hlt4 : b.val ^^^ (1 <<< bit.val) < 4 := hb.2.2
  rw [dite_pos hlt64, dite_pos hlt4]
  have hfin : (⟨(16 * b.val + j.val) ^^^ (1 <<< (bit.val + 4)), hlt64⟩ : Fin 64) =
              ⟨16 * (b.val ^^^ (1 <<< bit.val)) + j.val, by omega⟩ := Fin.ext hb.1
  rw [hfin]
  by_cases hz : (b.val &&& (1 <<< bit.val)) = 0
  · have hz64 : ((16 * b.val + j.val) &&& (1 <<< (bit.val + 4))) = 0 := hb.2.1.mpr hz
    rw [ite_pos hz64, ite_pos hz]
  · have hz64 : ((16 * b.val + j.val) &&& (1 <<< (bit.val + 4))) ≠ 0 := fun h => hz (hb.2.1.mp h)
    rw [ite_neg hz64, ite_neg hz]

/-- Universal Cooley-Tukey / Kronecker theorem: 6-stage `fwht64 x = (H_4 ⊗ H_16) x` for all `x : Fin 64 → Int`. -/
theorem fwht64_eq_H4_kron_H16_matVec (x : Fin 64 → Int) (r : Fin 64) :
    fwht64 x r = matVec H4_kron_H16 x r := by
  rw [fin64_decomp r]
  change block16 (fwht64 x) ⟨r.val / 16, by omega⟩ ⟨r.val % 16, by omega⟩ =
         block16 (matVec H4_kron_H16 x) ⟨r.val / 16, by omega⟩ ⟨r.val % 16, by omega⟩
  generalize (⟨r.val / 16, by omega⟩ : Fin 4) = b
  generalize (⟨r.val % 16, by omega⟩ : Fin 16) = j
  unfold fwht64
  rw [fwhtStage64_high_block ⟨1, by omega⟩,
      show (fun k : Fin 4 => block16 (fwhtStageN 64 4 (fwhtStageN 64 3 (fwhtStageN 64 2 (fwhtStageN 64 1 (fwhtStageN 64 0 x))))) k j) =
           fwhtStageN 4 0 (fun k : Fin 4 => block16 (fwhtStageN 64 3 (fwhtStageN 64 2 (fwhtStageN 64 1 (fwhtStageN 64 0 x)))) k j) from
        funext (fun k => fwhtStage64_high_block ⟨0, by omega⟩ _ k j)]
  change fwht4 (fun k : Fin 4 => block16 (fwhtStageN 64 3 (fwhtStageN 64 2 (fwhtStageN 64 1 (fwhtStageN 64 0 x)))) k j) b = _
  rw [fwht4_eq_H4_matVec]
  unfold H4_kron_H16
  rw [kron4x16_matVec_block]
  unfold matVec
  apply sumFin_congr
  intro k
  congr 1
  change block16 (fwhtStageN 64 3 (fwhtStageN 64 2 (fwhtStageN 64 1 (fwhtStageN 64 0 x)))) k j =
         matVec H16 (block16 x k) j
  rw [fwhtStage64_low_block ⟨3, by omega⟩,
      show block16 (fwhtStageN 64 2 (fwhtStageN 64 1 (fwhtStageN 64 0 x))) k =
           fwhtStageN 16 2 (block16 (fwhtStageN 64 1 (fwhtStageN 64 0 x)) k) from
        funext (fwhtStage64_low_block ⟨2, by omega⟩ _ k),
      show block16 (fwhtStageN 64 1 (fwhtStageN 64 0 x)) k =
           fwhtStageN 16 1 (block16 (fwhtStageN 64 0 x) k) from
        funext (fwhtStage64_low_block ⟨1, by omega⟩ _ k),
      show block16 (fwhtStageN 64 0 x) k =
           fwhtStageN 16 0 (block16 x k) from
        funext (fwhtStage64_low_block ⟨0, by omega⟩ _ k)]
  exact fwht16_eq_H16_matVec (block16 x k) j

theorem fwht64_eq_H64_matVec (x : Fin 64 → Int) (r : Fin 64) :
    fwht64 x r = matVec H64 x r := by
  rw [fwht64_eq_H4_kron_H16_matVec]
  unfold matVec
  apply sumFin_congr
  intro c
  rw [H4_kron_H16_eq_H64]

theorem fwht64_involutive (x : Fin 64 → Int) (r : Fin 64) :
    fwht64 (fwht64 x) r = 64 * x r := by
  have h1 : fwht64 x = matVec H4_kron_H16 x := funext (fwht64_eq_H4_kron_H16_matVec x)
  rw [fwht64_eq_H4_kron_H16_matVec, h1]
  exact H4_kron_H16_involutive x r

theorem fwht64_sqNorm_scale (x : Fin 64 → Int) :
    sqNorm (fwht64 x) = 64 * sqNorm x := by
  have h1 : fwht64 x = matVec H4_kron_H16 x := funext (fwht64_eq_H4_kron_H16_matVec x)
  rw [h1]
  exact H4_kron_H16_sqNorm_scale x

/-! ### Section 6: Walsh Cross-Coherence Separation of `Had.16.3` vs `H_16` -/

/-- For all non-RM(1,4) rows `r ≥ 9` of `Had.16.3`, every entry of `Had.16.3 · H_16^T` has `|·| ≤ 8` (half the peak `16` of `H_16 · H_16^T`). -/
theorem Had163_walsh_cross_coherence_half :
    ∀ r c : Fin 16, 9 ≤ r.val →
      -8 ≤ matMul Had163 (matTrans H16) r c ∧ matMul Had163 (matTrans H16) r c ≤ 8 := by
  decide

/-- Concrete 64D Walsh-mode vector `v_9 = (H_16[9], 0, 0, 0)`. -/
def walshMode9Block0 : Fin 64 → Int :=
  block0Lift (H16 ⟨9, by omega⟩)

private theorem block0_only_kron_eval (A : Fin 4 → Fin 4 → Int) (B : Fin 16 → Fin 16 → Int)
    (v : Fin 16 → Int) (b : Fin 4) (j : Fin 16) :
    block16 (matVec (kron4x16 A B) (block0Lift v)) b j =
    A b ⟨0, by omega⟩ * matVec B v j := by
  rw [kron4x16_matVec_block]
  have hblk0 : block16 (block0Lift v) ⟨0, by omega⟩ = v := by
    funext t
    unfold block16 block0Lift
    change (if h : 16 * 0 + t.val < 16 then v ⟨16 * 0 + t.val, h⟩ else 0) = v t
    rw [dite_pos (by omega : 16 * 0 + t.val < 16)]
    exact congrArg v (Fin.ext (show 16 * 0 + t.val = t.val by omega))
  have hblk_nz : ∀ k : Fin 4, k.val ≠ 0 →
      matVec B (block16 (block0Lift v) k) j = 0 := by
    intro k hk
    unfold matVec block16 block0Lift sumFin
    rw [sumRange_congr (g := fun _ => 0) (fun t ht => by
      rw [dite_pos ht]
      change B j ⟨t, ht⟩ * (if h : 16 * k.val + t < 16 then v ⟨16 * k.val + t, h⟩ else 0) = 0
      rw [dite_neg (by omega : ¬(16 * k.val + t < 16)), Int.mul_zero])]
    exact sumRange_zero_fn 16
  have hsum :
      sumFin (fun k : Fin 4 => A b k * matVec B (block16 (block0Lift v) k) j) =
      sumFin (fun k : Fin 4 => (if k.val = 0 then (1 : Int) else 0) * (A b k * matVec B v j)) := by
    apply sumFin_congr
    intro k
    by_cases hk0 : k.val = 0
    · have hfk : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [ite_pos hk0, Int.one_mul, hfk, hblk0]
    · rw [ite_neg hk0, Int.zero_mul, hblk_nz k hk0, Int.mul_zero]
  rw [hsum, sumFin_single_mul ⟨0, by omega⟩]

/-- Under `H_4 ⊗ H_16`, `walshMode9Block0` hits peak amplitude `16`, whereas `H_4 ⊗ Had.16.3` caps every entry at `|·| ≤ 8` (`2x` lower peak = `+6.02 dB` crest margin). -/
theorem H4_kron_H16_walshMode9_peak :
    matVec H4_kron_H16 walshMode9Block0 ⟨9, by omega⟩ = 16 := by
  change block16 (matVec (kron4x16 H4 H16) (block0Lift (H16 ⟨9, by omega⟩))) ⟨0, by omega⟩ ⟨9, by omega⟩ = 16
  rw [block0_only_kron_eval]
  decide

private theorem Had163_walshMode9_16_capped :
    ∀ (b : Fin 4) (j : Fin 16),
      -8 ≤ H4 b ⟨0, by omega⟩ * matVec Had163 (H16 ⟨9, by omega⟩) j ∧
      H4 b ⟨0, by omega⟩ * matVec Had163 (H16 ⟨9, by omega⟩) j ≤ 8 := by
  decide

theorem H4_kron_Had163_walshMode9_capped :
    ∀ r : Fin 64,
      -8 ≤ matVec H4_kron_Had163 walshMode9Block0 r ∧
      matVec H4_kron_Had163 walshMode9Block0 r ≤ 8 := by
  intro r
  rw [fin64_decomp r]
  change -8 ≤ block16 (matVec (kron4x16 H4 Had163) (block0Lift (H16 ⟨9, by omega⟩)))
      ⟨r.val / 16, by omega⟩ ⟨r.val % 16, by omega⟩ ∧
    block16 (matVec (kron4x16 H4 Had163) (block0Lift (H16 ⟨9, by omega⟩)))
      ⟨r.val / 16, by omega⟩ ⟨r.val % 16, by omega⟩ ≤ 8
  rw [block0_only_kron_eval]
  exact Had163_walshMode9_16_capped ⟨r.val / 16, by omega⟩ ⟨r.val % 16, by omega⟩

/-! ### Section 7: `BW_16^int = 2 D_16 + RM(1,4)` Blockwise Invariance & Exact 3-Tier Obstruction -/

/-- Exact 32 codewords of `RM(1,4)` indexed by `idx : Fin 32` (`0..15` positive, `16..31` complemented). -/
def rm14Codeword (idx : Fin 32) (j : Fin 16) : Int :=
  if ((if H16 ⟨idx.val % 16, Nat.mod_lt idx.val (by decide)⟩ j = -1 then true else false) !=
      (if idx.val < 16 then false else true)) then 1 else 0

/-- Membership in `RM(1,4)` as `{0,1}^16` vectors. -/
def inRM14 (c : Fin 16 → Int) : Prop :=
  ∃ idx : Fin 32, ∀ j : Fin 16, c j = rm14Codeword idx j

/-- Membership in Construction A `Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4)`. -/
def inLambdaA_RM14 (v : Fin 16 → Int) : Prop :=
  ∃ idx : Fin 32, ∃ z : Fin 16 → Int, ∀ j : Fin 16, v j = rm14Codeword idx j + 2 * z j

/-- Membership in true integer Barnes-Wall `BW_16^int = 2 D_16 + RM(1,4)`. -/
def inBW16 (v : Fin 16 → Int) : Prop :=
  ∃ idx : Fin 32, ∃ z : Fin 16 → Int,
    sumFin z % 2 = 0 ∧ ∀ j : Fin 16, v j = rm14Codeword idx j + 2 * z j

/-- Membership in the 64D block-product lattice `(BW_16^int)^4`. -/
def inBW16_4 (x : Fin 64 → Int) : Prop :=
  ∀ b : Fin 4, inBW16 (block16 x b)

/-- Membership in `Lambda_A(RM(1,4))^4`. -/
def inLambdaA_RM14_4 (x : Fin 64 → Int) : Prop :=
  ∀ b : Fin 4, inLambdaA_RM14 (block16 x b)

private theorem xor16_lt (x y : Fin 16) : x.val ^^^ y.val < 16 := by
  revert x y; decide

private def rm14XorIdx (a b : Fin 32) : Fin 32 :=
  ⟨((a.val % 16) ^^^ (b.val % 16)) +
    (if ((if a.val < 16 then false else true) != (if b.val < 16 then false else true)) then 16 else 0), by
    have hr : (a.val % 16) ^^^ (b.val % 16) < 16 :=
      xor16_lt ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩
    have hfl : (if ((if a.val < 16 then false else true) != (if b.val < 16 then false else true)) then 16 else 0) ≤ 16 := by
      cases ((if a.val < 16 then false else true) != (if b.val < 16 then false else true)) <;> decide
    omega⟩

private theorem H16_row_mul (r1 r2 j : Fin 16) :
    H16 r1 j * H16 r2 j = H16 ⟨r1.val ^^^ r2.val, xor16_lt r1 r2⟩ j := by
  revert r1 r2 j; decide

private theorem rm14XorIdx_props (a b : Fin 32) :
    (rm14XorIdx a b).val % 16 = (a.val % 16) ^^^ (b.val % 16) ∧
    (if (rm14XorIdx a b).val < 16 then false else true) =
      ((if a.val < 16 then false else true) != (if b.val < 16 then false else true)) := by
  revert a b; decide

private theorem rm14_xor_pointwise (a b : Fin 32) (j : Fin 16) :
    rm14Codeword a j + rm14Codeword b j =
    rm14Codeword (rm14XorIdx a b) j + 2 * (rm14Codeword a j * rm14Codeword b j) := by
  have hmul := H16_row_mul ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩ j
  have hp := rm14XorIdx_props a b
  unfold rm14Codeword
  have hfin : (⟨(rm14XorIdx a b).val % 16, Nat.mod_lt (rm14XorIdx a b).val (by decide)⟩ : Fin 16) =
              ⟨(a.val % 16) ^^^ (b.val % 16), xor16_lt ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩⟩ :=
    Fin.ext hp.1
  rw [hfin, hp.2]
  have hmul' : H16 ⟨(a.val % 16) ^^^ (b.val % 16), xor16_lt ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩⟩ j =
               H16 ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ j * H16 ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩ j := hmul.symm
  rw [hmul']
  have ha_pm : H16 ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ j = 1 ∨ H16 ⟨a.val % 16, Nat.mod_lt a.val (by decide)⟩ j = -1 := by
    unfold H16 hadWalsh; split; exact Or.inl rfl; exact Or.inr rfl
  have hb_pm : H16 ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩ j = 1 ∨ H16 ⟨b.val % 16, Nat.mod_lt b.val (by decide)⟩ j = -1 := by
    unfold H16 hadWalsh; split; exact Or.inl rfl; exact Or.inr rfl
  rcases ha_pm with ha | ha <;> rcases hb_pm with hb | hb <;>
    rw [ha, hb] <;> by_cases h1 : a.val < 16 <;> by_cases h2 : b.val < 16
  all_goals first | (rw [ite_pos h1, ite_pos h2]; rfl) | (rw [ite_pos h1, ite_neg h2]; rfl) | (rw [ite_neg h1, ite_pos h2]; rfl) | (rw [ite_neg h1, ite_neg h2]; rfl)

/-- `RM(1,4)` is doubly even: every codeword has Hamming weight `∈ {0, 8, 16} ≡ 0 (mod 4)`. -/
theorem rm14_weight_mod4 : ∀ a : Fin 32, sumFin (rm14Codeword a) % 4 = 0 := by decide

private theorem rm14_zero_codeword : ∀ j : Fin 16, rm14Codeword ⟨0, by omega⟩ j = 0 := by decide

private theorem rm14_carry_even (a b : Fin 32) :
    sumFin (fun j => rm14Codeword a j * rm14Codeword b j) % 2 = 0 := by
  have hsum :
      sumFin (rm14Codeword a) + sumFin (rm14Codeword b) =
      sumFin (rm14Codeword (rm14XorIdx a b)) + 2 * sumFin (fun j => rm14Codeword a j * rm14Codeword b j) := by
    rw [← sumFin_add, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr
    intro j
    exact rm14_xor_pointwise a b j
  have ha := rm14_weight_mod4 a
  have hb := rm14_weight_mod4 b
  have hc := rm14_weight_mod4 (rm14XorIdx a b)
  omega

theorem BW16_zero : inBW16 (fun _ => 0) := by
  refine ⟨⟨0, by omega⟩, (fun _ => 0), ?_, ?_⟩
  · decide
  · intro j
    change (0 : Int) = rm14Codeword ⟨0, by omega⟩ j + 2 * 0
    rw [rm14_zero_codeword j]
    rfl

theorem BW16_of_rm14 (idx : Fin 32) : inBW16 (rm14Codeword idx) := by
  refine ⟨idx, (fun _ => 0), ?_, ?_⟩
  · decide
  · intro j
    change rm14Codeword idx j = rm14Codeword idx j + 2 * 0
    omega

theorem BW16_of_2D16 (z : Fin 16 → Int) (hz : sumFin z % 2 = 0) :
    inBW16 (fun j => 2 * z j) := by
  refine ⟨⟨0, by omega⟩, z, hz, ?_⟩
  intro j
  change 2 * z j = rm14Codeword ⟨0, by omega⟩ j + 2 * z j
  rw [rm14_zero_codeword j, Int.zero_add]

theorem BW16_add {u v : Fin 16 → Int} (hu : inBW16 u) (hv : inBW16 v) :
    inBW16 (fun j => u j + v j) := by
  rcases hu with ⟨a, za, hza, hua⟩
  rcases hv with ⟨b, zb, hzb, hvb⟩
  have hcarry := rm14_carry_even a b
  refine ⟨rm14XorIdx a b, (fun j => za j + zb j + rm14Codeword a j * rm14Codeword b j), ?_, ?_⟩
  · rw [sumFin_add, sumFin_add]
    omega
  · intro j
    change u j + v j = rm14Codeword (rm14XorIdx a b) j + 2 * (za j + zb j + rm14Codeword a j * rm14Codeword b j)
    rw [hua j, hvb j]
    have hj := rm14_xor_pointwise a b j
    omega

theorem BW16_neg {u : Fin 16 → Int} (hu : inBW16 u) :
    inBW16 (fun j => -u j) := by
  rcases hu with ⟨a, za, hza, hua⟩
  refine ⟨a, (fun j => -za j - rm14Codeword a j), ?_, ?_⟩
  · have hsub : (fun j : Fin 16 => -za j - rm14Codeword a j) =
                (fun j : Fin 16 => (-za j) + (-rm14Codeword a j)) := by
      funext j; omega
    rw [hsub, sumFin_add, sumFin_neg, sumFin_neg]
    have hw := rm14_weight_mod4 a
    omega
  · intro j
    change -u j = rm14Codeword a j + 2 * (-za j - rm14Codeword a j)
    rw [hua j]
    omega

theorem BW16_nat_smul (k : Nat) {u : Fin 16 → Int} (hu : inBW16 u) :
    inBW16 (fun j => (k : Int) * u j) := by
  induction k with
  | zero =>
    have h0 : (fun j : Fin 16 => ((0 : Nat) : Int) * u j) = (fun _ => 0) := by
      funext j; exact Int.zero_mul (u j)
    rw [h0]
    exact BW16_zero
  | succ m ih =>
    have hstep : (fun j : Fin 16 => ((m + 1 : Nat) : Int) * u j) =
                 (fun j : Fin 16 => (m : Int) * u j + u j) := by
      funext j
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    rw [hstep]
    exact BW16_add ih hu

theorem BW16_int_smul (c : Int) {u : Fin 16 → Int} (hu : inBW16 u) :
    inBW16 (fun j => c * u j) := by
  cases c with
  | ofNat k => exact BW16_nat_smul k hu
  | negSucc k =>
    have hneg : (fun j : Fin 16 => Int.negSucc k * u j) =
                (fun j : Fin 16 => -(((k + 1 : Nat) : Int) * u j)) := by
      funext j
      have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
      rw [h1, Int.neg_mul]
    rw [hneg]
    exact BW16_neg (BW16_nat_smul (k + 1) hu)

private theorem BW16_sumRange (k : Nat) (F : Nat → Fin 16 → Int)
    (hF : ∀ t, t < k → inBW16 (F t)) :
    inBW16 (fun j => sumRange k (fun t => F t j)) := by
  induction k with
  | zero => exact BW16_zero
  | succ m ih =>
    have hstep : (fun j : Fin 16 => sumRange (m + 1) (fun t => F t j)) =
                 (fun j : Fin 16 => sumRange m (fun t => F t j) + F m j) := rfl
    rw [hstep]
    exact BW16_add (ih (fun t ht => hF t (by omega))) (hF m (by omega))

private theorem H16_rm14_div8_in_2D16 :
    ∀ idx : Fin 32,
      (∀ r : Fin 16, matVec H16 (rm14Codeword idx) r % 8 = 0) ∧
      (sumFin (fun r => matVec H16 (rm14Codeword idx) r / 8)) % 2 = 0 := by
  decide

private theorem H16_rm14_div4_BW16 (idx : Fin 32) :
    (∀ r : Fin 16, matVec H16 (rm14Codeword idx) r % 4 = 0) ∧
    inBW16 (fun r => matVec H16 (rm14Codeword idx) r / 4) := by
  have h := H16_rm14_div8_in_2D16 idx
  refine ⟨fun r => by have hr := h.1 r; omega, ?_⟩
  have h2 : (fun r : Fin 16 => matVec H16 (rm14Codeword idx) r / 4) =
            (fun r : Fin 16 => 2 * (matVec H16 (rm14Codeword idx) r / 8)) := by
    funext r
    have hr := h.1 r
    omega
  rw [h2]
  exact BW16_of_2D16 (fun r => matVec H16 (rm14Codeword idx) r / 8) h.2

private def d16Gen (k : Fin 16) (j : Fin 16) : Int :=
  if k.val = 0 then
    if j.val = 0 then 2 else 0
  else
    (if j.val = k.val then 1 else 0) - (if j.val = 0 then 1 else 0)

private theorem d16_expand (z : Fin 16 → Int) (hz : sumFin z % 2 = 0) (j : Fin 16) :
    z j = (sumFin z / 2) * d16Gen ⟨0, by omega⟩ j +
          sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * d16Gen ⟨t + 1, h⟩ j else 0) := by
  have hsum : sumFin z = z ⟨0, by omega⟩ +
      sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ else 0) := by
    unfold sumFin
    have hsplit := sumRange_add_len 1 15 (fun i => if h : i < 16 then z ⟨i, h⟩ else 0)
    refine Eq.trans hsplit ?_
    rw [sumRange_succ, sumRange_zero, Int.zero_add]
    change (if h : 0 < 16 then z ⟨0, h⟩ else 0) +
           sumRange 15 (fun t => if h : 1 + t < 16 then z ⟨1 + t, h⟩ else 0) = _
    rw [dite_pos (by omega : 0 < 16)]
    apply congrArg (fun s => z ⟨0, by omega⟩ + s)
    apply sumRange_congr
    intro t ht
    have hlt : 1 + t < 16 := by omega
    have hlt' : t + 1 < 16 := by omega
    rw [dite_pos hlt, dite_pos hlt']
    exact congrArg z (Fin.ext (show 1 + t = t + 1 by omega))
  by_cases hj0 : j.val = 0
  · have hfj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hfj]
    have hd0 : d16Gen ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := rfl
    rw [hd0]
    have htail :
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * d16Gen ⟨t + 1, h⟩ ⟨0, by omega⟩ else 0) =
        -sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ else 0) := by
      rw [← sumRange_neg]
      apply sumRange_congr
      intro t ht
      have hlt : t + 1 < 16 := by omega
      rw [dite_pos hlt, dite_pos hlt]
      unfold d16Gen
      rw [ite_neg (by omega : t + 1 ≠ 0), ite_neg (by omega : 0 ≠ t + 1), ite_pos rfl]
      have hmul : ∀ a : Int, a * (0 - 1) = -a := by intro a; omega
      exact hmul _
    rw [htail]
    omega
  · have hd0 : d16Gen ⟨0, by omega⟩ j = 0 := by
      unfold d16Gen
      rw [ite_pos rfl, ite_neg hj0]
    rw [hd0, Int.mul_zero, Int.zero_add]
    have hsingle :
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * d16Gen ⟨t + 1, h⟩ j else 0) =
        sumRange 15 (fun t => if t = j.val - 1 then z j else 0) := by
      apply sumRange_congr
      intro t ht
      have hlt : t + 1 < 16 := by omega
      rw [dite_pos hlt]
      unfold d16Gen
      rw [ite_neg (by omega : t + 1 ≠ 0), ite_neg hj0]
      by_cases heq : t = j.val - 1
      · have hjeq : j.val = t + 1 := by omega
        rw [ite_pos heq, ite_pos hjeq, Int.sub_zero, Int.mul_one]
        exact congrArg z (Fin.ext hjeq.symm)
      · have hjne : j.val ≠ t + 1 := by omega
        rw [ite_neg heq, ite_neg hjne, Int.sub_zero, Int.mul_zero]
    rw [hsingle, sumRange_single 15 (j.val - 1) (z j) (by omega)]

private theorem H16_d16Gen_div2 :
    ∀ k : Fin 16,
      (∀ r : Fin 16, matVec H16 (d16Gen k) r % 2 = 0) ∧
      ((k.val = 0 ∧ ∀ r : Fin 16, matVec H16 (d16Gen k) r / 2 = rm14Codeword ⟨16, by omega⟩ r) ∨
       (k.val ≠ 0 ∧ ∀ r : Fin 16, matVec H16 (d16Gen k) r / 2 = -rm14Codeword ⟨k.val, by omega⟩ r)) := by
  decide

private theorem H16_d16Gen_div2_BW16 (k : Fin 16) :
    (∀ r : Fin 16, matVec H16 (d16Gen k) r % 2 = 0) ∧
    inBW16 (fun r => matVec H16 (d16Gen k) r / 2) := by
  have h := H16_d16Gen_div2 k
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨_, h0⟩ | ⟨_, hk⟩
  · have hf : (fun r => matVec H16 (d16Gen k) r / 2) = rm14Codeword ⟨16, by omega⟩ := funext h0
    rw [hf]
    exact BW16_of_rm14 ⟨16, by omega⟩
  · have hf : (fun r => matVec H16 (d16Gen k) r / 2) = fun r => -rm14Codeword ⟨k.val, by omega⟩ r := funext hk
    rw [hf]
    exact BW16_neg (BW16_of_rm14 ⟨k.val, by omega⟩)

private theorem matVec_H16_sumRange (m : Nat) (F : Nat → Fin 16 → Int) (r : Fin 16) :
    matVec H16 (fun j => sumRange m (fun t => F t j)) r =
    sumRange m (fun t => matVec H16 (F t) r) := by
  induction m with
  | zero =>
    unfold matVec sumFin
    rw [sumRange_zero]
    rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
      rw [dite_pos hi]
      change H16 r ⟨i, hi⟩ * 0 = 0
      exact Int.mul_zero _)]
    exact sumRange_zero_fn 16
  | succ k ih =>
    have hstep : (fun j => sumRange (k + 1) (fun t => F t j)) =
                 (fun j => sumRange k (fun t => F t j) + F k j) := rfl
    rw [hstep, matVec_add, ih, sumRange_succ]

private theorem H16_2D16_div4_BW16 (z : Fin 16 → Int) (hz : sumFin z % 2 = 0) :
    (∀ r : Fin 16, matVec H16 (fun j => 2 * z j) r % 4 = 0) ∧
    inBW16 (fun r => matVec H16 (fun j => 2 * z j) r / 4) := by
  have hdiv2 : ∀ r : Fin 16, matVec H16 z r % 2 = 0 ∧
      matVec H16 z r / 2 =
        (sumFin z / 2) * (matVec H16 (d16Gen ⟨0, by omega⟩) r / 2) +
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * (matVec H16 (d16Gen ⟨t + 1, h⟩) r / 2) else 0) := by
    intro r
    have hzeq : z = fun j => (sumFin z / 2) * d16Gen ⟨0, by omega⟩ j +
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * d16Gen ⟨t + 1, h⟩ j else 0) :=
      funext (d16_expand z hz)
    have hmv : matVec H16 z r =
        (sumFin z / 2) * matVec H16 (d16Gen ⟨0, by omega⟩) r +
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * matVec H16 (d16Gen ⟨t + 1, h⟩) r else 0) := by
      conv => lhs; rw [hzeq]
      rw [matVec_add, matVec_smul, matVec_H16_sumRange]
      congr 1
      apply sumRange_congr
      intro t ht
      have hlt : t + 1 < 16 := by omega
      rw [dite_pos hlt]
      have hfn : (fun j : Fin 16 => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * d16Gen ⟨t + 1, h⟩ j else 0) =
                 (fun j : Fin 16 => z ⟨t + 1, hlt⟩ * d16Gen ⟨t + 1, hlt⟩ j) := by
        funext j; rw [dite_pos hlt]
      rw [hfn, matVec_smul]
    have htail2 :
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * matVec H16 (d16Gen ⟨t + 1, h⟩) r else 0) =
        2 * sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * (matVec H16 (d16Gen ⟨t + 1, h⟩) r / 2) else 0) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro t ht
      have hlt : t + 1 < 16 := by omega
      rw [dite_pos hlt, dite_pos hlt]
      have hev := (H16_d16Gen_div2 ⟨t + 1, hlt⟩).1 r
      have h2m : matVec H16 (d16Gen ⟨t + 1, hlt⟩) r = 2 * (matVec H16 (d16Gen ⟨t + 1, hlt⟩) r / 2) := by omega
      conv => lhs; rw [h2m]
      exact Int.mul_left_comm _ _ _
    have hev0 := (H16_d16Gen_div2 ⟨0, by omega⟩).1 r
    have h2m0 : matVec H16 (d16Gen ⟨0, by omega⟩) r = 2 * (matVec H16 (d16Gen ⟨0, by omega⟩) r / 2) := by omega
    have hfact : matVec H16 z r =
        2 * ((sumFin z / 2) * (matVec H16 (d16Gen ⟨0, by omega⟩) r / 2) +
        sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * (matVec H16 (d16Gen ⟨t + 1, h⟩) r / 2) else 0)) := by
      rw [hmv, htail2]
      conv => lhs; rw [h2m0]
      rw [Int.mul_left_comm (sumFin z / 2) 2, ← Int.mul_add]
    rw [hfact]
    exact ⟨Int.mul_emod_right 2 _, Int.mul_ediv_cancel_left _ (by decide)⟩
  refine ⟨?_, ?_⟩
  · intro r
    rw [matVec_smul]
    have hr := (hdiv2 r).1
    omega
  · have hfn : (fun r => matVec H16 (fun j => 2 * z j) r / 4) =
               (fun r => (sumFin z / 2) * (matVec H16 (d16Gen ⟨0, by omega⟩) r / 2) +
                 sumRange 15 (fun t => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * (matVec H16 (d16Gen ⟨t + 1, h⟩) r / 2) else 0)) := by
      funext r
      rw [matVec_smul]
      have h1 := (hdiv2 r).1
      have h2 := (hdiv2 r).2
      omega
    rw [hfn]
    apply BW16_add
    · exact BW16_int_smul (sumFin z / 2) (H16_d16Gen_div2_BW16 ⟨0, by omega⟩).2
    · apply BW16_sumRange 15
      intro t ht
      have hlt : t + 1 < 16 := by omega
      have hterm : (fun r : Fin 16 => if h : t + 1 < 16 then z ⟨t + 1, h⟩ * (matVec H16 (d16Gen ⟨t + 1, h⟩) r / 2) else 0) =
                   (fun r : Fin 16 => z ⟨t + 1, hlt⟩ * (matVec H16 (d16Gen ⟨t + 1, hlt⟩) r / 2)) := by
        funext r; rw [dite_pos hlt]
      rw [hterm]
      exact BW16_int_smul (z ⟨t + 1, hlt⟩) (H16_d16Gen_div2_BW16 ⟨t + 1, hlt⟩).2

/-- Universal 16D theorem: `(1/4) H_16` is an exact automorphism of `BW_16^int = 2 D_16 + RM(1,4)`. -/
theorem H16_automorphism_BW16 (v : Fin 16 → Int) (hv : inBW16 v) :
    (∀ r : Fin 16, matVec H16 v r % 4 = 0) ∧
    inBW16 (fun r => matVec H16 v r / 4) := by
  rcases hv with ⟨idx, z, hz, hveq⟩
  have hveqf : v = fun j => rm14Codeword idx j + 2 * z j := funext hveq
  have h1 := H16_rm14_div4_BW16 idx
  have h2 := H16_2D16_div4_BW16 z hz
  refine ⟨?_, ?_⟩
  · intro r
    rw [hveqf, matVec_add]
    have ha := h1.1 r
    have hb := h2.1 r
    omega
  · have hsplit : (fun r => matVec H16 v r / 4) =
                  (fun r => matVec H16 (rm14Codeword idx) r / 4 + matVec H16 (fun j => 2 * z j) r / 4) := by
      funext r
      rw [hveqf, matVec_add]
      have ha := h1.1 r
      have hb := h2.1 r
      omega
    rw [hsplit]
    exact BW16_add h1.2 h2.2

theorem I4_kron_H16_block (x : Fin 64 → Int) (b : Fin 4) (j : Fin 16) :
    block16 (matVec I4_kron_H16 x) b j = matVec H16 (block16 x b) j := by
  unfold I4_kron_H16
  rw [kron4x16_matVec_block]
  unfold I4 matId
  have h1 : sumFin (fun k : Fin 4 => (if b.val = k.val then (1 : Int) else 0) * matVec H16 (block16 x k) j) =
            sumFin (fun k : Fin 4 => (if k.val = b.val then (1 : Int) else 0) * matVec H16 (block16 x k) j) := by
    apply sumFin_congr
    intro k
    by_cases heq : b.val = k.val
    · rw [ite_pos heq, ite_pos heq.symm]
    · rw [ite_neg heq, ite_neg (fun h => heq h.symm)]
  rw [h1, sumFin_single_mul]

/-- Universal 64D blockwise automorphism theorem: `(1/4)(I_4 ⊗ H_16)` preserves `(BW_16^int)^4`. -/
theorem I4_kron_H16_automorphism_BW16_4 (x : Fin 64 → Int) (hx : inBW16_4 x) :
    (∀ i : Fin 64, matVec I4_kron_H16 x i % 4 = 0) ∧
    inBW16_4 (fun i => matVec I4_kron_H16 x i / 4) := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [fin64_decomp i]
    change block16 (matVec I4_kron_H16 x) ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩ % 4 = 0
    rw [I4_kron_H16_block]
    exact (H16_automorphism_BW16 (block16 x ⟨i.val / 16, by omega⟩) (hx ⟨i.val / 16, by omega⟩)).1 ⟨i.val % 16, by omega⟩
  · intro b
    have hblk : block16 (fun i => matVec I4_kron_H16 x i / 4) b =
                fun j => matVec H16 (block16 x b) j / 4 := by
      funext j
      change block16 (matVec I4_kron_H16 x) b j / 4 = _
      rw [I4_kron_H16_block]
    rw [hblk]
    exact (H16_automorphism_BW16 (block16 x b) (hx b)).2

/-- Applying `(1/4)(I_4 ⊗ H_16)` twice on `(BW_16^int)^4` is the exact identity (involutive automorphism). -/
theorem I4_kron_H16_automorphism_BW16_4_involutive (x : Fin 64 → Int) (hx : inBW16_4 x) (i : Fin 64) :
    matVec I4_kron_H16 (fun t => matVec I4_kron_H16 x t / 4) i / 4 = x i := by
  have hdiv := (I4_kron_H16_automorphism_BW16_4 x hx).1
  have h4 : (fun t => 4 * (matVec I4_kron_H16 x t / 4)) = matVec I4_kron_H16 x := by
    funext t
    have ht := hdiv t
    omega
  have hsymm : matTrans I4_kron_H16 = I4_kron_H16 := by
    funext r c
    unfold matTrans I4_kron_H16 kron4x16 I4 matId
    rw [← H16_symm ⟨r.val % 16, by omega⟩ ⟨c.val % 16, by omega⟩]
    by_cases heq : c.val / 16 = r.val / 16
    · rw [ite_pos heq, ite_pos heq.symm]; rfl
    · rw [ite_neg heq, ite_neg (fun h => heq h.symm)]; rfl
  have hrt : matVec I4_kron_H16 (matVec I4_kron_H16 x) i = 16 * x i := by
    have h1 := matVec_scaleId_roundtrip I4_kron_H16 16 I4_kron_H16_orthog_left x i
    rw [hsymm] at h1
    exact h1
  have hscaled : 4 * matVec I4_kron_H16 (fun t => matVec I4_kron_H16 x t / 4) i = 16 * x i := by
    rw [← matVec_smul, h4, hrt]
  omega

/-- Positive 64D preservation at scale `1/4`: `(1/4)(H_4 ⊗ H_16)` maps `(BW_16^int)^4 → (BW_16^int)^4` (equivalently `(1/8)(H_4 ⊗ H_16)` maps `2 (BW_16^int)^4 → (BW_16^int)^4`). -/
theorem H4_kron_H16_div4_preserves_BW16_4 (x : Fin 64 → Int) (hx : inBW16_4 x) :
    (∀ i : Fin 64, matVec H4_kron_H16 x i % 4 = 0) ∧
    inBW16_4 (fun i => matVec H4_kron_H16 x i / 4) := by
  have hblk_expr : ∀ (b : Fin 4) (j : Fin 16),
      block16 (matVec H4_kron_H16 x) b j =
      4 * sumFin (fun k : Fin 4 => H4 b k * (matVec H16 (block16 x k) j / 4)) := by
    intro b j
    unfold H4_kron_H16
    rw [kron4x16_matVec_block, ← sumFin_mul_left]
    apply sumFin_congr
    intro k
    have hk := (H16_automorphism_BW16 (block16 x k) (hx k)).1 j
    have h4m : matVec H16 (block16 x k) j = 4 * (matVec H16 (block16 x k) j / 4) := by omega
    conv => lhs; rw [h4m]
    exact Int.mul_left_comm _ _ _
  refine ⟨?_, ?_⟩
  · intro i
    rw [fin64_decomp i]
    change block16 (matVec H4_kron_H16 x) ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩ % 4 = 0
    rw [hblk_expr ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩]
    omega
  · intro b
    have hfun : block16 (fun i => matVec H4_kron_H16 x i / 4) b =
                fun j => sumFin (fun k : Fin 4 => H4 b k * (matVec H16 (block16 x k) j / 4)) := by
      funext j
      change block16 (matVec H4_kron_H16 x) b j / 4 = _
      rw [hblk_expr b j]
      omega
    rw [hfun]
    unfold sumFin
    apply BW16_sumRange 4
    intro k hk
    have hterm : (fun j : Fin 16 => if h : k < 4 then H4 b ⟨k, h⟩ * (matVec H16 (block16 x ⟨k, h⟩) j / 4) else 0) =
                 (fun j : Fin 16 => H4 b ⟨k, hk⟩ * (matVec H16 (block16 x ⟨k, hk⟩) j / 4)) := by
      funext j; rw [dite_pos hk]
    rw [hterm]
    exact BW16_int_smul (H4 b ⟨k, hk⟩) (H16_automorphism_BW16 (block16 x ⟨k, hk⟩) (hx ⟨k, hk⟩)).2

/-- Exact block-congruent 64D sublattice preserved by `(1/8)(H_4 ⊗ H_16)`: `(v0, v0 + 2u1, v0 + 2u2, v0 + 2u3)`. -/
def blockCongruent64 (v0 u1 u2 u3 : Fin 16 → Int) (i : Fin 64) : Int :=
  if i.val / 16 = 0 then v0 ⟨i.val % 16, by omega⟩
  else if i.val / 16 = 1 then v0 ⟨i.val % 16, by omega⟩ + 2 * u1 ⟨i.val % 16, by omega⟩
  else if i.val / 16 = 2 then v0 ⟨i.val % 16, by omega⟩ + 2 * u2 ⟨i.val % 16, by omega⟩
  else v0 ⟨i.val % 16, by omega⟩ + 2 * u3 ⟨i.val % 16, by omega⟩

private theorem sumFin4_expand (f : Fin 4 → Int) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  unfold sumFin
  rw [sumRange_succ, sumRange_succ, sumRange_succ, sumRange_succ, sumRange_zero, Int.zero_add]
  change (if h : 0 < 4 then f ⟨0, h⟩ else 0) + (if h : 1 < 4 then f ⟨1, h⟩ else 0) +
         (if h : 2 < 4 then f ⟨2, h⟩ else 0) + (if h : 3 < 4 then f ⟨3, h⟩ else 0) = _
  rw [dite_pos (by omega : 0 < 4), dite_pos (by omega : 1 < 4),
      dite_pos (by omega : 2 < 4), dite_pos (by omega : 3 < 4)]

theorem H4_kron_H16_div8_preserves_congruent_sublattice
    (v0 u1 u2 u3 : Fin 16 → Int)
    (hv0 : inBW16 v0) (hu1 : inBW16 u1) (hu2 : inBW16 u2) (hu3 : inBW16 u3) :
    let x := blockCongruent64 v0 u1 u2 u3
    inBW16_4 x ∧
    (∀ i : Fin 64, matVec H4_kron_H16 x i % 8 = 0) ∧
    inBW16_4 (fun i => matVec H4_kron_H16 x i / 8) := by
  intro x
  have hq0 := H16_automorphism_BW16 v0 hv0
  have hq1 := H16_automorphism_BW16 u1 hu1
  have hq2 := H16_automorphism_BW16 u2 hu2
  have hq3 := H16_automorphism_BW16 u3 hu3
  let y0 : Fin 16 → Int := fun j => matVec H16 v0 j / 4
  let w1 : Fin 16 → Int := fun j => matVec H16 u1 j / 4
  let w2 : Fin 16 → Int := fun j => matVec H16 u2 j / 4
  let w3 : Fin 16 → Int := fun j => matVec H16 u3 j / 4
  have hxb0 : block16 x ⟨0, by omega⟩ = v0 := by
    funext j; unfold block16 x blockCongruent64
    change (if (16 * 0 + j.val) / 16 = 0 then v0 ⟨(16 * 0 + j.val) % 16, by omega⟩ else _) = v0 j
    rw [ite_pos (by omega : (16 * 0 + j.val) / 16 = 0)]
    exact congrArg v0 (Fin.ext (show (16 * 0 + j.val) % 16 = j.val by omega))
  have hxb1 : block16 x ⟨1, by omega⟩ = fun j => v0 j + 2 * u1 j := by
    funext j; unfold block16 x blockCongruent64
    change (if (16 * 1 + j.val) / 16 = 0 then _
            else if (16 * 1 + j.val) / 16 = 1 then v0 ⟨(16 * 1 + j.val) % 16, by omega⟩ + 2 * u1 ⟨(16 * 1 + j.val) % 16, by omega⟩
            else _) = v0 j + 2 * u1 j
    rw [ite_neg (by omega : (16 * 1 + j.val) / 16 ≠ 0),
        ite_pos (by omega : (16 * 1 + j.val) / 16 = 1)]
    have hj : (⟨(16 * 1 + j.val) % 16, by omega⟩ : Fin 16) = j := Fin.ext (show (16 * 1 + j.val) % 16 = j.val by omega)
    rw [hj]
  have hxb2 : block16 x ⟨2, by omega⟩ = fun j => v0 j + 2 * u2 j := by
    funext j; unfold block16 x blockCongruent64
    change (if (16 * 2 + j.val) / 16 = 0 then _
            else if (16 * 2 + j.val) / 16 = 1 then _
            else if (16 * 2 + j.val) / 16 = 2 then v0 ⟨(16 * 2 + j.val) % 16, by omega⟩ + 2 * u2 ⟨(16 * 2 + j.val) % 16, by omega⟩
            else _) = v0 j + 2 * u2 j
    rw [ite_neg (by omega : (16 * 2 + j.val) / 16 ≠ 0),
        ite_neg (by omega : (16 * 2 + j.val) / 16 ≠ 1),
        ite_pos (by omega : (16 * 2 + j.val) / 16 = 2)]
    have hj : (⟨(16 * 2 + j.val) % 16, by omega⟩ : Fin 16) = j := Fin.ext (show (16 * 2 + j.val) % 16 = j.val by omega)
    rw [hj]
  have hxb3 : block16 x ⟨3, by omega⟩ = fun j => v0 j + 2 * u3 j := by
    funext j; unfold block16 x blockCongruent64
    change (if (16 * 3 + j.val) / 16 = 0 then _
            else if (16 * 3 + j.val) / 16 = 1 then _
            else if (16 * 3 + j.val) / 16 = 2 then _
            else v0 ⟨(16 * 3 + j.val) % 16, by omega⟩ + 2 * u3 ⟨(16 * 3 + j.val) % 16, by omega⟩) = v0 j + 2 * u3 j
    rw [ite_neg (by omega : (16 * 3 + j.val) / 16 ≠ 0),
        ite_neg (by omega : (16 * 3 + j.val) / 16 ≠ 1),
        ite_neg (by omega : (16 * 3 + j.val) / 16 ≠ 2)]
    have hj : (⟨(16 * 3 + j.val) % 16, by omega⟩ : Fin 16) = j := Fin.ext (show (16 * 3 + j.val) % 16 = j.val by omega)
    rw [hj]
  have hxin : inBW16_4 x := by
    intro b
    rcases b with ⟨bv, hbv⟩
    match bv, hbv with
    | 0, _ => rw [hxb0]; exact hv0
    | 1, _ => rw [hxb1]; exact BW16_add hv0 (BW16_int_smul 2 hu1)
    | 2, _ => rw [hxb2]; exact BW16_add hv0 (BW16_int_smul 2 hu2)
    | 3, _ => rw [hxb3]; exact BW16_add hv0 (BW16_int_smul 2 hu3)
    | _ + 4, h => exact absurd h (by omega)
  have hblk_gen : ∀ (b : Fin 4) (j : Fin 16),
      block16 (matVec H4_kron_H16 x) b j =
      H4 b ⟨0, by omega⟩ * (4 * y0 j) +
      H4 b ⟨1, by omega⟩ * (4 * y0 j + 2 * (4 * w1 j)) +
      H4 b ⟨2, by omega⟩ * (4 * y0 j + 2 * (4 * w2 j)) +
      H4 b ⟨3, by omega⟩ * (4 * y0 j + 2 * (4 * w3 j)) := by
    intro b j
    unfold H4_kron_H16
    rw [kron4x16_matVec_block, sumFin4_expand]
    change H4 b ⟨0, by omega⟩ * matVec H16 (block16 x ⟨0, by omega⟩) j +
           H4 b ⟨1, by omega⟩ * matVec H16 (block16 x ⟨1, by omega⟩) j +
           H4 b ⟨2, by omega⟩ * matVec H16 (block16 x ⟨2, by omega⟩) j +
           H4 b ⟨3, by omega⟩ * matVec H16 (block16 x ⟨3, by omega⟩) j = _
    rw [hxb0, hxb1, hxb2, hxb3,
        matVec_add, matVec_smul, matVec_add, matVec_smul, matVec_add, matVec_smul]
    have e0 : matVec H16 v0 j = 4 * y0 j := by change matVec H16 v0 j = 4 * (matVec H16 v0 j / 4); have h := hq0.1 j; omega
    have e1 : matVec H16 u1 j = 4 * w1 j := by change matVec H16 u1 j = 4 * (matVec H16 u1 j / 4); have h := hq1.1 j; omega
    have e2 : matVec H16 u2 j = 4 * w2 j := by change matVec H16 u2 j = 4 * (matVec H16 u2 j / 4); have h := hq2.1 j; omega
    have e3 : matVec H16 u3 j = 4 * w3 j := by change matVec H16 u3 j = 4 * (matVec H16 u3 j / 4); have h := hq3.1 j; omega
    rw [e0, e1, e2, e3]
  have hblk8_0 : ∀ j : Fin 16,
      block16 (matVec H4_kron_H16 x) ⟨0, by omega⟩ j = 8 * (((2 * y0 j + w1 j) + w2 j) + w3 j) := by
    intro j; rw [hblk_gen ⟨0, by omega⟩ j]
    have c0 : H4 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by decide
    have c1 : H4 ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by decide
    have c2 : H4 ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 := by decide
    have c3 : H4 ⟨0, by omega⟩ ⟨3, by omega⟩ = 1 := by decide
    rw [c0, c1, c2, c3]; omega
  have hblk8_1 : ∀ j : Fin 16,
      block16 (matVec H4_kron_H16 x) ⟨1, by omega⟩ j = 8 * ((-w1 j + w2 j) - w3 j) := by
    intro j; rw [hblk_gen ⟨1, by omega⟩ j]
    have c0 : H4 ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by decide
    have c1 : H4 ⟨1, by omega⟩ ⟨1, by omega⟩ = -1 := by decide
    have c2 : H4 ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 := by decide
    have c3 : H4 ⟨1, by omega⟩ ⟨3, by omega⟩ = -1 := by decide
    rw [c0, c1, c2, c3]; omega
  have hblk8_2 : ∀ j : Fin 16,
      block16 (matVec H4_kron_H16 x) ⟨2, by omega⟩ j = 8 * ((w1 j - w2 j) - w3 j) := by
    intro j; rw [hblk_gen ⟨2, by omega⟩ j]
    have c0 : H4 ⟨2, by omega⟩ ⟨0, by omega⟩ = 1 := by decide
    have c1 : H4 ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := by decide
    have c2 : H4 ⟨2, by omega⟩ ⟨2, by omega⟩ = -1 := by decide
    have c3 : H4 ⟨2, by omega⟩ ⟨3, by omega⟩ = -1 := by decide
    rw [c0, c1, c2, c3]; omega
  have hblk8_3 : ∀ j : Fin 16,
      block16 (matVec H4_kron_H16 x) ⟨3, by omega⟩ j = 8 * ((-w1 j - w2 j) + w3 j) := by
    intro j; rw [hblk_gen ⟨3, by omega⟩ j]
    have c0 : H4 ⟨3, by omega⟩ ⟨0, by omega⟩ = 1 := by decide
    have c1 : H4 ⟨3, by omega⟩ ⟨1, by omega⟩ = -1 := by decide
    have c2 : H4 ⟨3, by omega⟩ ⟨2, by omega⟩ = -1 := by decide
    have c3 : H4 ⟨3, by omega⟩ ⟨3, by omega⟩ = 1 := by decide
    rw [c0, c1, c2, c3]; omega
  refine ⟨hxin, ?_, ?_⟩
  · intro i
    rw [fin64_decomp i]
    change block16 (matVec H4_kron_H16 x) ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩ % 8 = 0
    generalize (⟨i.val / 16, by omega⟩ : Fin 4) = b
    rcases b with ⟨bv, hbv⟩
    match bv, hbv with
    | 0, _ => rw [hblk8_0]; omega
    | 1, _ => rw [hblk8_1]; omega
    | 2, _ => rw [hblk8_2]; omega
    | 3, _ => rw [hblk8_3]; omega
    | _ + 4, h => exact absurd h (by omega)
  · intro b
    have hsub : ∀ f g : Fin 16 → Int, inBW16 f → inBW16 g → inBW16 (fun j => f j - g j) := by
      intro f g hf hg
      have h' : (fun j => f j - g j) = (fun j => f j + (-g j)) := by funext j; omega
      rw [h']; exact BW16_add hf (BW16_neg hg)
    rcases b with ⟨bv, hbv⟩
    match bv, hbv with
    | 0, _ =>
      have hfn : block16 (fun i => matVec H4_kron_H16 x i / 8) ⟨0, by omega⟩ =
                 fun j => ((2 * y0 j + w1 j) + w2 j) + w3 j := by
        funext j; change block16 (matVec H4_kron_H16 x) ⟨0, by omega⟩ j / 8 = _
        rw [hblk8_0 j]; omega
      rw [hfn]
      exact BW16_add (BW16_add (BW16_add (BW16_int_smul 2 hq0.2) hq1.2) hq2.2) hq3.2
    | 1, _ =>
      have hfn : block16 (fun i => matVec H4_kron_H16 x i / 8) ⟨1, by omega⟩ =
                 fun j => (-w1 j + w2 j) - w3 j := by
        funext j; change block16 (matVec H4_kron_H16 x) ⟨1, by omega⟩ j / 8 = _
        rw [hblk8_1 j]; omega
      rw [hfn]
      exact hsub _ _ (BW16_add (BW16_neg hq1.2) hq2.2) hq3.2
    | 2, _ =>
      have hfn : block16 (fun i => matVec H4_kron_H16 x i / 8) ⟨2, by omega⟩ =
                 fun j => (w1 j - w2 j) - w3 j := by
        funext j; change block16 (matVec H4_kron_H16 x) ⟨2, by omega⟩ j / 8 = _
        rw [hblk8_2 j]; omega
      rw [hfn]
      exact hsub _ _ (hsub _ _ hq1.2 hq2.2) hq3.2
    | 3, _ =>
      have hfn : block16 (fun i => matVec H4_kron_H16 x i / 8) ⟨3, by omega⟩ =
                 fun j => (-w1 j - w2 j) + w3 j := by
        funext j; change block16 (matVec H4_kron_H16 x) ⟨3, by omega⟩ j / 8 = _
        rw [hblk8_3 j]; omega
      rw [hfn]
      exact BW16_add (hsub _ _ (BW16_neg hq1.2) hq2.2) hq3.2
    | _ + 4, h => exact absurd h (by omega)

/-! ### Section 8: Honest Exact 3-Tier Algebraic Obstruction of `(1/8)(H_4 ⊗ H_16)` on `(BW_16^int)^4` -/

/-- 16D block-0 seeds for the 3-tier obstruction witnesses. -/
def w1Block0 (j : Fin 16) : Int := if j.val = 0 ∨ j.val = 1 then 2 else 0
def w2Block0 (j : Fin 16) : Int := rm14Codeword ⟨1, by omega⟩ j
def w3Block0 (_ : Fin 16) : Int := 1

/-- Tier-1 witness: `(2 e_0 + 2 e_1, 0, 0, 0) ∈ (BW_16^int)^4`. -/
def witnessTier1 : Fin 64 → Int := block0Lift w1Block0

/-- Tier-2 witness: `(rm14(1), 0, 0, 0) ∈ (BW_16^int)^4` (`0xAAAA` in block 0). -/
def witnessTier2 : Fin 64 → Int := block0Lift w2Block0

/-- Tier-3 witness: `(1^16, 0, 0, 0) ∈ (BW_16^int)^4` (all-ones codeword `0xFFFF` in block 0). -/
def witnessTier3 : Fin 64 → Int := block0Lift w3Block0

private theorem block0_lift_in_BW16_4 (v : Fin 16 → Int) (hv : inBW16 v) :
    inBW16_4 (block0Lift v) := by
  intro b
  by_cases hb : b.val = 0
  · have hblk : block16 (block0Lift v) b = v := by
      funext j
      unfold block16 block0Lift
      change (if h : 16 * b.val + j.val < 16 then v ⟨16 * b.val + j.val, h⟩ else 0) = v j
      rw [dite_pos (by omega : 16 * b.val + j.val < 16)]
      exact congrArg v (Fin.ext (show 16 * b.val + j.val = j.val by omega))
    rw [hblk]
    exact hv
  · have hzero : block16 (block0Lift v) b = fun _ => 0 := by
      funext j
      unfold block16 block0Lift
      change (if h : 16 * b.val + j.val < 16 then v ⟨16 * b.val + j.val, h⟩ else 0) = 0
      rw [dite_neg (by omega : ¬(16 * b.val + j.val < 16))]
    rw [hzero]
    exact BW16_zero

theorem witnessTier1_in_BW16_4 : inBW16_4 witnessTier1 := by
  apply block0_lift_in_BW16_4 w1Block0
  refine ⟨⟨0, by omega⟩, (fun j => if j.val = 0 ∨ j.val = 1 then 1 else 0), ?_, ?_⟩
  · decide
  · have h : ∀ j : Fin 16, w1Block0 j = rm14Codeword ⟨0, by omega⟩ j + 2 * (if j.val = 0 ∨ j.val = 1 then 1 else 0) := by
      decide
    exact h

/-- Tier-1 Obstruction (Integrality Failure): `(H_4 ⊗ H_16)(witnessTier1)_0 = 4 ≢ 0 (mod 8)` — half-integer entries! -/
theorem H4_kron_H16_div8_breaks_integrality :
    inBW16_4 witnessTier1 ∧ matVec H4_kron_H16 witnessTier1 ⟨0, by omega⟩ % 8 ≠ 0 := by
  refine ⟨witnessTier1_in_BW16_4, ?_⟩
  change block16 (matVec (kron4x16 H4 H16) (block0Lift w1Block0)) ⟨0, by omega⟩ ⟨0, by omega⟩ % 8 ≠ 0
  rw [block0_only_kron_eval]
  decide

theorem witnessTier2_in_BW16_4 : inBW16_4 witnessTier2 :=
  block0_lift_in_BW16_4 w2Block0 (BW16_of_rm14 ⟨1, by omega⟩)

private theorem H16_w2Block0_eval :
    (∀ (b : Fin 4) (j : Fin 16), (H4 b ⟨0, by omega⟩ * matVec H16 w2Block0 j) % 8 = 0) ∧
    (H4 ⟨0, by omega⟩ ⟨0, by omega⟩ * matVec H16 w2Block0 ⟨0, by omega⟩) / 8 = 1 ∧
    (H4 ⟨0, by omega⟩ ⟨0, by omega⟩ * matVec H16 w2Block0 ⟨1, by omega⟩) / 8 = -1 ∧
    (∀ j : Fin 16, 2 ≤ j.val → (H4 ⟨0, by omega⟩ ⟨0, by omega⟩ * matVec H16 w2Block0 j) / 8 = 0) := by
  decide

private theorem rm14_not_weight2 :
    ∀ idx : Fin 32,
      ¬(rm14Codeword idx ⟨0, by omega⟩ % 2 = 1 ∧
        rm14Codeword idx ⟨1, by omega⟩ % 2 = 1 ∧
        ∀ j : Fin 16, 2 ≤ j.val → rm14Codeword idx j % 2 = 0) := by
  decide

/-- Tier-2 Obstruction (Integral, yet leaves `RM(1,4)` and `Lambda_A(RM(1,4))`):
`(H_4 ⊗ H_16)(witnessTier2)` is divisible by `8` everywhere, yet block 0 of `/8` is `(1, -1, 0, ..., 0)` (mod-2 weight `2 ∉ {0, 8, 16}`). -/
theorem H4_kron_H16_div8_breaks_RM14 :
    inBW16_4 witnessTier2 ∧
    (∀ i : Fin 64, matVec H4_kron_H16 witnessTier2 i % 8 = 0) ∧
    ¬inLambdaA_RM14_4 (fun i => matVec H4_kron_H16 witnessTier2 i / 8) ∧
    ¬inBW16_4 (fun i => matVec H4_kron_H16 witnessTier2 i / 8) := by
  have hev := H16_w2Block0_eval
  have hdiv : ∀ i : Fin 64, matVec H4_kron_H16 witnessTier2 i % 8 = 0 := by
    intro i
    rw [fin64_decomp i]
    change block16 (matVec (kron4x16 H4 H16) (block0Lift w2Block0)) ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩ % 8 = 0
    rw [block0_only_kron_eval]
    exact hev.1 ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩
  have hnotLA : ¬inLambdaA_RM14_4 (fun i => matVec H4_kron_H16 witnessTier2 i / 8) := by
    intro h
    rcases h ⟨0, by omega⟩ with ⟨idx, z, hz⟩
    apply rm14_not_weight2 idx
    have hb0 : ∀ j : Fin 16,
        block16 (fun i => matVec H4_kron_H16 witnessTier2 i / 8) ⟨0, by omega⟩ j =
        (H4 ⟨0, by omega⟩ ⟨0, by omega⟩ * matVec H16 w2Block0 j) / 8 := by
      intro j
      change block16 (matVec (kron4x16 H4 H16) (block0Lift w2Block0)) ⟨0, by omega⟩ j / 8 = _
      rw [block0_only_kron_eval]
    refine ⟨?_, ?_, ?_⟩
    · have e0 := hz ⟨0, by omega⟩
      rw [hb0 ⟨0, by omega⟩, hev.2.1] at e0
      omega
    · have e1 := hz ⟨1, by omega⟩
      rw [hb0 ⟨1, by omega⟩, hev.2.2.1] at e1
      omega
    · intro j hj
      have ej := hz j
      rw [hb0 j, hev.2.2.2 j hj] at ej
      omega
  have hnotBW : ¬inBW16_4 (fun i => matVec H4_kron_H16 witnessTier2 i / 8) := by
    intro h
    apply hnotLA
    intro b
    rcases h b with ⟨idx, z, _, hz⟩
    exact ⟨idx, z, hz⟩
  exact ⟨witnessTier2_in_BW16_4, hdiv, hnotLA, hnotBW⟩

theorem witnessTier3_in_BW16_4 : inBW16_4 witnessTier3 := by
  apply block0_lift_in_BW16_4 w3Block0
  have heq : w3Block0 = rm14Codeword ⟨16, by omega⟩ := by
    funext j
    have h : ∀ t : Fin 16, w3Block0 t = rm14Codeword ⟨16, by omega⟩ t := by decide
    exact h j
  rw [heq]
  exact BW16_of_rm14 ⟨16, by omega⟩

private theorem H16_w3Block0_eval :
    (∀ (b : Fin 4) (j : Fin 16), (H4 b ⟨0, by omega⟩ * matVec H16 w3Block0 j) % 8 = 0) ∧
    (∀ (b : Fin 4) (j : Fin 16),
      (H4 b ⟨0, by omega⟩ * matVec H16 w3Block0 j) / 8 = if j.val = 0 then 2 else 0) := by
  decide

private theorem rm14_all_even_is_zero :
    ∀ idx : Fin 32, (∀ j : Fin 16, rm14Codeword idx j % 2 = 0) →
      ∀ j : Fin 16, rm14Codeword idx j = 0 := by
  decide

/-- Tier-3 Obstruction (Pure `D_16` Parity-Mixing Failure):
`(H_4 ⊗ H_16)(witnessTier3)` is divisible by `8` everywhere AND lands inside `Lambda_A(RM(1,4))^4` (every block is `2 e_0`),
YET violates `BW_16^int` in EVERY block because `D_16` parity becomes odd (`sum(z) = 1 ≢ 0 mod 2`). -/
theorem H4_kron_H16_div8_breaks_D16_parity :
    inBW16_4 witnessTier3 ∧
    (∀ i : Fin 64, matVec H4_kron_H16 witnessTier3 i % 8 = 0) ∧
    inLambdaA_RM14_4 (fun i => matVec H4_kron_H16 witnessTier3 i / 8) ∧
    ¬inBW16_4 (fun i => matVec H4_kron_H16 witnessTier3 i / 8) := by
  have hev := H16_w3Block0_eval
  have hdiv : ∀ i : Fin 64, matVec H4_kron_H16 witnessTier3 i % 8 = 0 := by
    intro i
    rw [fin64_decomp i]
    change block16 (matVec (kron4x16 H4 H16) (block0Lift w3Block0)) ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩ % 8 = 0
    rw [block0_only_kron_eval]
    exact hev.1 ⟨i.val / 16, by omega⟩ ⟨i.val % 16, by omega⟩
  have hval : ∀ (b : Fin 4) (j : Fin 16),
      block16 (fun i => matVec H4_kron_H16 witnessTier3 i / 8) b j =
      if j.val = 0 then 2 else 0 := by
    intro b j
    change block16 (matVec (kron4x16 H4 H16) (block0Lift w3Block0)) b j / 8 = _
    rw [block0_only_kron_eval]
    exact hev.2 b j
  have hinLA : inLambdaA_RM14_4 (fun i => matVec H4_kron_H16 witnessTier3 i / 8) := by
    intro b
    refine ⟨⟨0, by omega⟩, (fun j => if j.val = 0 then 1 else 0), ?_⟩
    intro j
    rw [hval b j, rm14_zero_codeword j, Int.zero_add]
    change (if j.val = 0 then 2 else 0) = 2 * (if j.val = 0 then 1 else 0)
    by_cases hj : j.val = 0
    · rw [ite_pos hj, ite_pos hj]; rfl
    · rw [ite_neg hj, ite_neg hj]; rfl
  have hnotBW : ¬inBW16_4 (fun i => matVec H4_kron_H16 witnessTier3 i / 8) := by
    intro h
    rcases h ⟨0, by omega⟩ with ⟨idx, z, hzpar, hzeq⟩
    have heven : ∀ j : Fin 16, rm14Codeword idx j % 2 = 0 := by
      intro j
      have ej := hzeq j
      rw [hval ⟨0, by omega⟩ j] at ej
      by_cases hj : j.val = 0
      · rw [ite_pos hj] at ej; omega
      · rw [ite_neg hj] at ej; omega
    have hc0 := rm14_all_even_is_zero idx heven
    have hzf : z = fun j => if j.val = 0 then 1 else 0 := by
      funext j
      have ej := hzeq j
      rw [hval ⟨0, by omega⟩ j, hc0 j, Int.zero_add] at ej
      by_cases hj : j.val = 0
      · rw [ite_pos hj] at ej
        rw [ite_pos hj]
        omega
      · rw [ite_neg hj] at ej
        rw [ite_neg hj]
        omega
    rw [hzf] at hzpar
    have hsum1 : sumFin (fun j : Fin 16 => if j.val = 0 then (1 : Int) else 0) % 2 = 1 := by decide
    omega
  exact ⟨witnessTier3_in_BW16_4, hdiv, hinLA, hnotBW⟩

/-! ### Section 9: Exact Obstruction of `Had.16.3` & `H_4 ⊗ Had.16.3` on `BW_16^int` + R5 Negative Controls -/

/-- Witness `2 e_0 - 2 e_1 ∈ BW_16^int`: `(1/4) Had.16.3` maps it to an integral vector outside `RM(1,4)` and `BW_16^int`. -/
def witnessHad163 (j : Fin 16) : Int :=
  if j.val = 0 then 2 else if j.val = 1 then -2 else 0

theorem witnessHad163_in_BW16 : inBW16 witnessHad163 := by
  refine ⟨⟨0, by omega⟩, (fun j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0), ?_, ?_⟩
  · decide
  · have h : ∀ j : Fin 16, witnessHad163 j =
        rm14Codeword ⟨0, by omega⟩ j + 2 * (if j.val = 0 then 1 else if j.val = 1 then -1 else 0) := by
      decide
    exact h

private theorem had163_col1_not_rm14 :
    ∀ idx : Fin 32,
      ∃ j : Fin 16, (matVec Had163 witnessHad163 j / 4) % 2 ≠ rm14Codeword idx j % 2 := by
  decide

theorem Had163_div4_breaks_BW16 :
    inBW16 witnessHad163 ∧
    (∀ j : Fin 16, matVec Had163 witnessHad163 j % 4 = 0) ∧
    ¬inBW16 (fun j => matVec Had163 witnessHad163 j / 4) := by
  refine ⟨witnessHad163_in_BW16, by decide, ?_⟩
  intro h
  rcases h with ⟨idx, z, _, hz⟩
  rcases had163_col1_not_rm14 idx with ⟨j, hne⟩
  have ej : matVec Had163 witnessHad163 j / 4 = rm14Codeword idx j + 2 * z j := hz j
  rw [ej] at hne
  apply hne
  omega

/-- Lifting `witnessTier1` under `(1/8)(H_4 ⊗ Had.16.3)` also breaks integrality (`mod 8 ≠ 0`). -/
theorem H4_kron_Had163_div8_breaks_integrality :
    inBW16_4 witnessTier1 ∧ matVec H4_kron_Had163 witnessTier1 ⟨0, by omega⟩ % 8 ≠ 0 := by
  refine ⟨witnessTier1_in_BW16_4, ?_⟩
  change block16 (matVec (kron4x16 H4 Had163) (block0Lift w1Block0)) ⟨0, by omega⟩ ⟨0, by omega⟩ % 8 ≠ 0
  rw [block0_only_kron_eval]
  decide

/-- R5 Negative Control: flipping entry `(0,0)` of `H_4` destroys orthogonality of `H_4` and `H_4 ⊗ H_16`. -/
def H4_perturbed (r c : Fin 4) : Int :=
  if r.val = 0 ∧ c.val = 0 then -1 else H4 r c

theorem perturbed_H4_not_orthog :
    ∃ r c : Fin 4, matMul H4_perturbed (matTrans H4_perturbed) r c ≠ scaleId 4 4 r c := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  decide

theorem perturbed_H4_kron_H16_not_orthog :
    ∃ r c : Fin 64,
      matMul (kron4x16 H4_perturbed H16) (matTrans (kron4x16 H4_perturbed H16)) r c ≠ scaleId 64 64 r c := by
  refine ⟨⟨0, by omega⟩, ⟨16, by omega⟩, ?_⟩
  rw [kron4x16_trans_eq, kron4x16_mul]
  decide

end H4Had16Lift
