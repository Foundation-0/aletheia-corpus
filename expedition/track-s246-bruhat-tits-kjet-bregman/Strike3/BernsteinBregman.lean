-- SPDX-License-Identifier: MIT
/-
Part C: Exact rational Bernstein positivity certificates (univariate, bivariate and
m-variate tensor product) and curved Bregman divergence certificates on the Pythagorean
cone E_cone = {q3^2 = q1^2 + q2^2}. Mathematical background: Bernstein (1912) for the
basis, Amari-Nagaoka (2000) for Bregman / dually flat geometry, Nesterov-Nemirovski (1994)
for Dikin-ball Hessian ratio bounds. All proofs are self-contained pure-Init Lean 4.36.0,
axioms strictly within [propext, Quot.sound].
-/

import Strike3.RatQ

namespace Strike3.BernsteinBregman

open Strike3.RatQ

/-! ### Exact Binomial Coefficients & Univariate Bernstein Basis -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (Nat.lt_succ_self m)]

/-- Univariate Bernstein basis polynomial B_{n, i}(t) = C(n, i) * t^i * (1 - t)^{n - i}. -/
def bernBasis (n i : Nat) (t : RatQ) : RatQ :=
  RatQ.ofNat (binom n i) * (t ^ i) * ((1 - t) ^ (n - i))

/-- Univariate Bernstein polynomial evaluation of degree n with coefficients c : Nat -> RatQ. -/
def bernEval1 (n : Nat) (c : Nat → RatQ) (t : RatQ) : RatQ :=
  RatQ.sumNat (n + 1) (fun i => c i * bernBasis n i t)

theorem bernBasis_nonneg (n i : Nat) (t : RatQ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernBasis n i t := by
  unfold bernBasis
  have hc : (0 : RatQ) ≤ RatQ.ofNat (binom n i) := RatQ.ofNat_le_ofNat (Nat.zero_le _)
  have h1 : 0 ≤ t ^ i := RatQ.pow_nonneg ht0 i
  have h2 : 0 ≤ (1 - t) ^ (n - i) := RatQ.pow_nonneg (RatQ.sub_nonneg_iff.mpr ht1) (n - i)
  exact RatQ.mul_nonneg (RatQ.mul_nonneg hc h1) h2

private theorem sumNat_succ_shift (n : Nat) (f : Nat → RatQ) :
    RatQ.sumNat (n + 1) f = f 0 + RatQ.sumNat n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
    rw [RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.sumNat_zero, RatQ.zero_add, RatQ.add_zero]
  | succ m ih =>
    rw [RatQ.sumNat_succ, ih, RatQ.sumNat_succ, RatQ.add_assoc]

/-- Exact Bernstein Partition of Unity: sum_{i=0}^n B_{n, i}(t) = 1 for ALL n and ALL t in Q. -/
theorem bern_partition_of_unity (n : Nat) (t : RatQ) :
    RatQ.sumNat (n + 1) (fun i => bernBasis n i t) = 1 := by
  induction n with
  | zero =>
    rw [RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add]
    unfold bernBasis binom
    rw [RatQ.ofNat_one, RatQ.pow_zero, RatQ.pow_zero, RatQ.mul_one, RatQ.mul_one]
  | succ m ih =>
    have h1 : (t + (1 - t)) * RatQ.sumNat (m + 1) (fun i => bernBasis m i t) = 1 := by
      have hsum1 : t + (1 - t) = 1 := by
        rw [RatQ.sub_eq_add_neg, RatQ.add_comm 1 (-t), ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
      rw [hsum1, ih, RatQ.one_mul]
    rw [← h1, RatQ.add_mul, ← RatQ.sumNat_mul_left, ← RatQ.sumNat_mul_left]
    rw [sumNat_succ_shift (m + 1), RatQ.sumNat_succ m]
    have hmid : RatQ.sumNat m (fun k => bernBasis (m + 1) (k + 1) t) =
        RatQ.sumNat m (fun k => t * bernBasis m k t) +
        RatQ.sumNat m (fun k => (1 - t) * bernBasis m (k + 1) t) := by
      rw [← RatQ.sumNat_add]
      apply RatQ.sumNat_congr
      intro k hk
      unfold bernBasis
      rw [binom_succ_succ, RatQ.ofNat_add, RatQ.add_mul, RatQ.add_mul]
      have hsub1 : m + 1 - (k + 1) = m - k := by omega
      have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
      rw [hsub1]
      congr 1
      · rw [RatQ.pow_succ t k]; ac_rfl
      · rw [hsub2, RatQ.pow_succ (1 - t) (m - (k + 1))]; ac_rfl
    have hfirst : bernBasis (m + 1) 0 t = (1 - t) * bernBasis m 0 t := by
      unfold bernBasis
      rw [binom_zero_right, binom_zero_right, RatQ.pow_zero, Nat.sub_zero, Nat.sub_zero,
          RatQ.pow_succ (1 - t) m]
      ac_rfl
    have hlast : bernBasis (m + 1) (m + 1) t = t * bernBasis m m t := by
      unfold bernBasis
      rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self, RatQ.pow_zero, RatQ.pow_succ t m]
      ac_rfl
    rw [hfirst, hmid, hlast]
    rw [RatQ.sumNat_succ m (fun i => t * bernBasis m i t),
        sumNat_succ_shift m (fun i => (1 - t) * bernBasis m i t)]
    ac_rfl

/-- Univariate Bernstein nonnegativity:
    Any univariate polynomial with nonnegative Bernstein coefficients on [0, 1]
    is nonnegative at every rational point t in [0, 1]. -/
theorem bernEval1_nonneg (n : Nat) (c : Nat → RatQ)
    (hc : ∀ i, i ≤ n → 0 ≤ c i) (t : RatQ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernEval1 n c t := by
  unfold bernEval1
  apply RatQ.sumNat_nonneg
  intro i hi
  exact RatQ.mul_nonneg (hc i (by omega)) (bernBasis_nonneg n i t ht0 ht1)

/-- Univariate Bernstein uniform lower bound:
    If every Bernstein coefficient c_i >= m, then bernEval1 n c t >= m for ALL t in [0, 1]. -/
theorem bernEval1_lower_bound (n : Nat) (c : Nat → RatQ) (m : RatQ)
    (hc : ∀ i, i ≤ n → m ≤ c i) (t : RatQ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    m ≤ bernEval1 n c t := by
  have h1 : m = RatQ.sumNat (n + 1) (fun i => m * bernBasis n i t) := by
    rw [RatQ.sumNat_mul_left, bern_partition_of_unity n t, RatQ.mul_one]
  rw [h1]
  unfold bernEval1
  apply RatQ.sumNat_le_sumNat
  intro i hi
  exact RatQ.mul_le_mul_of_nonneg_right (hc i (by omega)) (bernBasis_nonneg n i t ht0 ht1)

/-- Univariate Bernstein uniform upper bound:
    if every Bernstein coefficient c_i <= M, then bernEval1 n c t <= M for all t in [0, 1]. -/
theorem bernEval1_upper_bound (n : Nat) (c : Nat → RatQ) (M : RatQ)
    (hc : ∀ i, i ≤ n → c i ≤ M) (t : RatQ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bernEval1 n c t ≤ M := by
  have h1 : M = RatQ.sumNat (n + 1) (fun i => M * bernBasis n i t) := by
    rw [RatQ.sumNat_mul_left, bern_partition_of_unity n t, RatQ.mul_one]
  rw [h1]
  unfold bernEval1
  apply RatQ.sumNat_le_sumNat
  intro i hi
  exact RatQ.mul_le_mul_of_nonneg_right (hc i (by omega)) (bernBasis_nonneg n i t ht0 ht1)

/-- Constructive minimum of a nonempty finite sequence of rationals (zero Classical.choice!). -/
def minRat (a b : RatQ) : RatQ := if a ≤ b then a else b

theorem minRat_le_left (a b : RatQ) : minRat a b ≤ a := by
  unfold minRat
  split
  · exact RatQ.le_refl a
  · rename_i h
    rcases RatQ.le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem minRat_le_right (a b : RatQ) : minRat a b ≤ b := by
  unfold minRat
  split
  · rename_i h; exact h
  · exact RatQ.le_refl b

theorem lt_minRat {x a b : RatQ} (ha : x < a) (hb : x < b) : x < minRat a b := by
  unfold minRat
  split
  · exact ha
  · exact hb

def minNatSeq (f : Nat → RatQ) : Nat → RatQ
  | 0 => f 0
  | n + 1 => minRat (minNatSeq f n) (f (n + 1))

theorem minNatSeq_le (f : Nat → RatQ) (n : Nat) : ∀ i, i ≤ n → minNatSeq f n ≤ f i := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    rw [this]; exact RatQ.le_refl _
  | succ k ih =>
    intro i hi
    unfold minNatSeq
    cases Nat.eq_or_lt_of_le hi with
    | inl heq =>
      rw [heq]; exact minRat_le_right _ _
    | inr hlt =>
      exact RatQ.le_trans (minRat_le_left _ _) (ih i (by omega))

theorem minNatSeq_pos (f : Nat → RatQ) (n : Nat) (hf : ∀ i, i ≤ n → 0 < f i) :
    0 < minNatSeq f n := by
  induction n with
  | zero => exact hf 0 (Nat.le_refl 0)
  | succ k ih =>
    unfold minNatSeq
    exact lt_minRat (ih (fun i hi => hf i (by omega))) (hf (k + 1) (Nat.le_refl _))

/-- Univariate Bernstein strict positivity:
    If EVERY Bernstein coefficient c_i > 0 (i <= n), then bernEval1 n c t > 0 for ALL t in [0, 1]. -/
theorem bernEval1_pos (n : Nat) (c : Nat → RatQ)
    (hc : ∀ i, i ≤ n → 0 < c i) (t : RatQ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < bernEval1 n c t :=
  RatQ.lt_of_lt_of_le (minNatSeq_pos c n hc)
    (bernEval1_lower_bound n c (minNatSeq c n) (minNatSeq_le c n) t ht0 ht1)

/-! ### Bivariate & Arbitrary-m-variate Kronecker-Bernstein Tensor-Product Positivity -/

/-- Bivariate tensor-product Bernstein polynomial evaluation of degree (nx, ny) on [0, 1]^2. -/
def bernEval2 (nx ny : Nat) (c : Nat → Nat → RatQ) (tx ty : RatQ) : RatQ :=
  RatQ.sumNat (nx + 1) (fun i =>
    RatQ.sumNat (ny + 1) (fun j => c i j * bernBasis nx i tx * bernBasis ny j ty))

/-- Rank-one tensor factorization: a bivariate Bernstein polynomial with product
    coefficients a_i * b_j is the product of the two univariate Bernstein polynomials. -/
theorem bernEval2_product_factor (nx ny : Nat) (a b : Nat → RatQ) (tx ty : RatQ) :
    bernEval2 nx ny (fun i j => a i * b j) tx ty = bernEval1 nx a tx * bernEval1 ny b ty := by
  unfold bernEval2 bernEval1
  rw [← RatQ.sumNat_mul_right]
  apply RatQ.sumNat_congr
  intro i _
  rw [← RatQ.sumNat_mul_left]
  apply RatQ.sumNat_congr
  intro j _
  show a i * b j * bernBasis nx i tx * bernBasis ny j ty =
    a i * bernBasis nx i tx * (b j * bernBasis ny j ty)
  ac_rfl

theorem bernEval2_nonneg (nx ny : Nat) (c : Nat → Nat → RatQ)
    (hc : ∀ i j, i ≤ nx → j ≤ ny → 0 ≤ c i j)
    (tx ty : RatQ) (hx0 : 0 ≤ tx) (hx1 : tx ≤ 1) (hy0 : 0 ≤ ty) (hy1 : ty ≤ 1) :
    0 ≤ bernEval2 nx ny c tx ty := by
  unfold bernEval2
  apply RatQ.sumNat_nonneg
  intro i hi
  apply RatQ.sumNat_nonneg
  intro j hj
  exact RatQ.mul_nonneg
    (RatQ.mul_nonneg (hc i j (by omega) (by omega)) (bernBasis_nonneg nx i tx hx0 hx1))
    (bernBasis_nonneg ny j ty hy0 hy1)

theorem bernEval2_lower_bound (nx ny : Nat) (c : Nat → Nat → RatQ) (m : RatQ)
    (hc : ∀ i j, i ≤ nx → j ≤ ny → m ≤ c i j)
    (tx ty : RatQ) (hx0 : 0 ≤ tx) (hx1 : tx ≤ 1) (hy0 : 0 ≤ ty) (hy1 : ty ≤ 1) :
    m ≤ bernEval2 nx ny c tx ty := by
  have hpart : m = RatQ.sumNat (nx + 1) (fun i =>
      RatQ.sumNat (ny + 1) (fun j => m * bernBasis nx i tx * bernBasis ny j ty)) := by
    have hinner : ∀ i, RatQ.sumNat (ny + 1) (fun j => m * bernBasis nx i tx * bernBasis ny j ty) =
        m * bernBasis nx i tx := by
      intro i
      rw [RatQ.sumNat_mul_left, bern_partition_of_unity ny ty, RatQ.mul_one]
    rw [RatQ.sumNat_congr (fun i _ => hinner i), RatQ.sumNat_mul_left,
        bern_partition_of_unity nx tx, RatQ.mul_one]
  rw [hpart]
  unfold bernEval2
  apply RatQ.sumNat_le_sumNat
  intro i hi
  apply RatQ.sumNat_le_sumNat
  intro j hj
  exact RatQ.mul_le_mul_of_nonneg_right
    (RatQ.mul_le_mul_of_nonneg_right (hc i j (by omega) (by omega))
      (bernBasis_nonneg nx i tx hx0 hx1))
    (bernBasis_nonneg ny j ty hy0 hy1)

theorem bernEval2_pos (nx ny : Nat) (c : Nat → Nat → RatQ)
    (hc : ∀ i j, i ≤ nx → j ≤ ny → 0 < c i j)
    (tx ty : RatQ) (hx0 : 0 ≤ tx) (hx1 : tx ≤ 1) (hy0 : 0 ≤ ty) (hy1 : ty ≤ 1) :
    0 < bernEval2 nx ny c tx ty := by
  let rowMin : Nat → RatQ := fun i => minNatSeq (fun j => c i j) ny
  let globalMin : RatQ := minNatSeq rowMin nx
  have hpos : 0 < globalMin :=
    minNatSeq_pos rowMin nx (fun i hi => minNatSeq_pos (fun j => c i j) ny (fun j hj => hc i j hi hj))
  have hge : ∀ i j, i ≤ nx → j ≤ ny → globalMin ≤ c i j := fun i j hi hj =>
    RatQ.le_trans (minNatSeq_le rowMin nx i hi) (minNatSeq_le (fun j => c i j) ny j hj)
  exact RatQ.lt_of_lt_of_le hpos (bernEval2_lower_bound nx ny c globalMin hge tx ty hx0 hx1 hy0 hy1)

/-- Arbitrary-m-variate Kronecker-Bernstein tensor indexed by a degree list ds : List Nat. -/
inductive BernTensor : List Nat → Type where
  | scalar (val : RatQ) : BernTensor []
  | layer (d : Nat) (ds : List Nat) (sub : Nat → BernTensor ds) : BernTensor (d :: ds)

/-- Evaluation of a Kronecker-Bernstein tensor at a rational point.
    LENGTH-MISMATCH CONVENTION (total function, made explicit here): if the point list is
    SHORTER than the degree list, every missing coordinate is evaluated at t = 0; if it is
    LONGER, the extra points are ignored. This fallback is a convenience of totality only:
    `InUnitCube ds xs` is False for every length mismatch, so all positivity theorems below
    (`kronecker_bernstein_lower_bound`, `kronecker_bernstein_nonneg`, `kronecker_bernstein_pos`)
    apply only to aligned point lists and no stated result depends on the fallback value.
    Downstream users must check `InUnitCube ds xs` (or length equality) before interpreting
    `eval xs` as the polynomial value at xs. -/
def BernTensor.eval : {ds : List Nat} → BernTensor ds → List RatQ → RatQ
  | [], .scalar v, _ => v
  | d :: _, .layer _ _ sub, [] => RatQ.sumNat (d + 1) (fun i => (sub i).eval [] * bernBasis d i 0)
  | d :: _, .layer _ _ sub, x :: xs =>
      RatQ.sumNat (d + 1) (fun i => (sub i).eval xs * bernBasis d i x)

def BernTensor.allGe (m : RatQ) : {ds : List Nat} → BernTensor ds → Prop
  | [], .scalar v => m ≤ v
  | d :: _, .layer _ _ sub => ∀ i, i ≤ d → (sub i).allGe m

def BernTensor.allPos : {ds : List Nat} → BernTensor ds → Prop
  | [], .scalar v => 0 < v
  | d :: _, .layer _ _ sub => ∀ i, i ≤ d → (sub i).allPos

def BernTensor.minCoeff : {ds : List Nat} → BernTensor ds → RatQ
  | [], .scalar v => v
  | d :: _, .layer _ _ sub => minNatSeq (fun i => (sub i).minCoeff) d

def InUnitCube : List Nat → List RatQ → Prop
  | [], [] => True
  | _ :: ds, x :: xs => (0 ≤ x ∧ x ≤ 1) ∧ InUnitCube ds xs
  | _, _ => False

theorem BernTensor.allGe_mono {m1 m2 : RatQ} (hm : m1 ≤ m2) :
    {ds : List Nat} → (T : BernTensor ds) → T.allGe m2 → T.allGe m1
  | [], .scalar _, h => RatQ.le_trans hm h
  | _ :: _, .layer _ _ sub, h => fun i hi => BernTensor.allGe_mono hm (sub i) (h i hi)

theorem BernTensor.allGe_minCoeff : {ds : List Nat} → (T : BernTensor ds) → T.allGe T.minCoeff
  | [], .scalar v => RatQ.le_refl v
  | d :: _, .layer _ _ sub => fun i hi =>
      BernTensor.allGe_mono (minNatSeq_le (fun j => (sub j).minCoeff) d i hi) (sub i)
        (BernTensor.allGe_minCoeff (sub i))

theorem BernTensor.minCoeff_pos : {ds : List Nat} → (T : BernTensor ds) → T.allPos → 0 < T.minCoeff
  | [], .scalar _, h => h
  | d :: _, .layer _ _ sub, h =>
      minNatSeq_pos (fun i => (sub i).minCoeff) d (fun i hi => BernTensor.minCoeff_pos (sub i) (h i hi))

/-- Arbitrary-m-variate Kronecker-Bernstein lower bound:
    For ANY dimension m (degree list ds) and ANY tensor T with all coefficients >= m0,
    T.eval xs >= m0 at EVERY rational point xs in ([0, 1] cap Q)^m. -/
theorem kronecker_bernstein_lower_bound :
    ∀ {ds : List Nat} (T : BernTensor ds) (m0 : RatQ) (xs : List RatQ),
      T.allGe m0 → InUnitCube ds xs → m0 ≤ T.eval xs
  | [], .scalar _, _, [], hge, _ => hge
  | [], .scalar _, _, _ :: _, _, hcube => False.elim hcube
  | _ :: _, .layer _ _ _, _, [], _, hcube => False.elim hcube
  | d :: ds, .layer _ _ sub, m0, x :: xs, hge, hcube => by
      have hx0 : 0 ≤ x := hcube.1.1
      have hx1 : x ≤ 1 := hcube.1.2
      have hxs : InUnitCube ds xs := hcube.2
      have hpart : m0 = RatQ.sumNat (d + 1) (fun i => m0 * bernBasis d i x) := by
        rw [RatQ.sumNat_mul_left, bern_partition_of_unity d x, RatQ.mul_one]
      rw [hpart]
      unfold BernTensor.eval
      apply RatQ.sumNat_le_sumNat
      intro i hi
      have hsub := kronecker_bernstein_lower_bound (sub i) m0 xs (hge i (by omega)) hxs
      exact RatQ.mul_le_mul_of_nonneg_right hsub (bernBasis_nonneg d i x hx0 hx1)

/-- Arbitrary-m-variate Kronecker-Bernstein nonnegativity and strict positivity:
    Nonnegative tensor Bernstein coefficients certify >= 0 on ([0,1] cap Q)^m;
    strictly positive tensor Bernstein coefficients certify > 0 on ([0,1] cap Q)^m! -/
theorem kronecker_bernstein_nonneg {ds : List Nat} (T : BernTensor ds) (xs : List RatQ)
    (hnn : T.allGe 0) (hcube : InUnitCube ds xs) :
    0 ≤ T.eval xs :=
  kronecker_bernstein_lower_bound T 0 xs hnn hcube

theorem kronecker_bernstein_pos {ds : List Nat} (T : BernTensor ds) (xs : List RatQ)
    (hpos : T.allPos) (hcube : InUnitCube ds xs) :
    0 < T.eval xs :=
  RatQ.lt_of_lt_of_le (BernTensor.minCoeff_pos T hpos)
    (kronecker_bernstein_lower_bound T T.minCoeff xs (BernTensor.allGe_minCoeff T) hcube)

/-! ### Constructive Polynomial Reflection Kernel over RatQ (for exact Bernstein-to-monomial identities) -/

def evalP : List RatQ → RatQ → RatQ
  | [], _ => 0
  | c :: cs, t => c + t * evalP cs t

def pAdd : List RatQ → List RatQ → List RatQ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: pAdd as bs

def pScale (c : RatQ) : List RatQ → List RatQ
  | [] => []
  | a :: as => (c * a) :: pScale c as

def pSub (p q : List RatQ) : List RatQ := pAdd p (pScale (-1) q)

def pMul : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | a :: as, q => pAdd (pScale a q) (0 :: pMul as q)

def pPow (p : List RatQ) : Nat → List RatQ
  | 0 => [1]
  | n + 1 => pMul (pPow p n) p

def pNorm : List RatQ → List RatQ
  | [] => []
  | c :: cs =>
    match pNorm cs with
    | [] => if c = 0 then [] else [c]
    | r => c :: r

private theorem evalP_add (p q : List RatQ) (t : RatQ) :
    evalP (pAdd p q) t = evalP p t + evalP q t := by
  induction p generalizing q with
  | nil =>
    unfold pAdd evalP; rw [RatQ.zero_add]
  | cons a as ih =>
    cases q with
    | nil => unfold pAdd evalP; rw [RatQ.add_zero]
    | cons b bs =>
      unfold pAdd evalP
      rw [ih bs, RatQ.mul_add]; ac_rfl

private theorem evalP_scale (c : RatQ) (p : List RatQ) (t : RatQ) :
    evalP (pScale c p) t = c * evalP p t := by
  induction p with
  | nil => unfold pScale evalP; rw [RatQ.mul_zero]
  | cons a as ih =>
    unfold pScale evalP
    rw [ih, RatQ.mul_add]; congr 1; ac_rfl

private theorem evalP_sub (p q : List RatQ) (t : RatQ) :
    evalP (pSub p q) t = evalP p t - evalP q t := by
  unfold pSub
  rw [evalP_add, evalP_scale, RatQ.neg_mul, RatQ.one_mul, ← RatQ.sub_eq_add_neg]

private theorem evalP_mul (p q : List RatQ) (t : RatQ) :
    evalP (pMul p q) t = evalP p t * evalP q t := by
  induction p with
  | nil => simp only [pMul, evalP, RatQ.zero_mul]
  | cons a as ih =>
    unfold pMul
    rw [evalP_add, evalP_scale]
    change a * evalP q t + (0 + t * evalP (pMul as q) t) = (a + t * evalP as t) * evalP q t
    rw [RatQ.zero_add, ih, RatQ.add_mul]
    congr 1; ac_rfl

private theorem evalP_pow (p : List RatQ) (n : Nat) (t : RatQ) :
    evalP (pPow p n) t = (evalP p t) ^ n := by
  induction n with
  | zero =>
    simp only [pPow, evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.pow_zero]
  | succ k ih =>
    unfold pPow
    rw [evalP_mul, ih, RatQ.pow_succ]

private theorem evalP_norm (p : List RatQ) (t : RatQ) :
    evalP (pNorm p) t = evalP p t := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold pNorm
    cases h : pNorm cs with
    | nil =>
      rw [h] at ih
      change 0 = evalP cs t at ih
      dsimp only
      split
      · rename_i hc0
        simp only [evalP, hc0, ← ih, RatQ.mul_zero, RatQ.add_zero]
      · simp only [evalP, ← ih, RatQ.mul_zero]
    | cons r rs =>
      rw [h] at ih
      change c + t * evalP (r :: rs) t = c + t * evalP cs t
      rw [ih]

private theorem evalP_eq_of_norm_eq {p q : List RatQ} (h : pNorm p = pNorm q) (t : RatQ) :
    evalP p t = evalP q t := by
  rw [← evalP_norm p t, h, evalP_norm q t]

/-- Polynomial representation of bernBasis n i (as a List RatQ). -/
def bernBasisP (n i : Nat) : List RatQ :=
  pScale (RatQ.ofNat (binom n i)) (pMul (pPow [0, 1] i) (pPow [1, -1] (n - i)))

private theorem evalP_bernBasisP (n i : Nat) (t : RatQ) :
    evalP (bernBasisP n i) t = bernBasis n i t := by
  unfold bernBasisP bernBasis
  rw [evalP_scale, evalP_mul, evalP_pow, evalP_pow]
  have ht : evalP [0, 1] t = t := by simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_one, RatQ.zero_add]
  have h1mt : evalP [1, -1] t = 1 - t := by
    simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_neg, RatQ.mul_one, RatQ.sub_eq_add_neg]
  rw [ht, h1mt, RatQ.mul_assoc]

def bernEval1P (n : Nat) (c : Nat → RatQ) : List RatQ :=
  let rec go : Nat → List RatQ
    | 0 => []
    | k + 1 => pAdd (go k) (pScale (c k) (bernBasisP n k))
  go (n + 1)

private theorem evalP_bernEval1P_go (n : Nat) (c : Nat → RatQ) (k : Nat) (t : RatQ) :
    evalP (bernEval1P.go n c k) t = RatQ.sumNat k (fun i => c i * bernBasis n i t) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold bernEval1P.go
    rw [evalP_add, evalP_scale, ih, evalP_bernBasisP, RatQ.sumNat_succ]

private theorem evalP_bernEval1P (n : Nat) (c : Nat → RatQ) (t : RatQ) :
    evalP (bernEval1P n c) t = bernEval1 n c t :=
  evalP_bernEval1P_go n c (n + 1) t

/-! ### Curved Bregman Geometry on E_cone = {q3^2 = q1^2 + q2^2} & Self-Concordant Bounds -/

abbrev Vec3Q := RatQ × RatQ × RatQ

def dot3 (a b : Vec3Q) : RatQ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def sub3 (a b : Vec3Q) : Vec3Q := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- Cubic Legendre potential F_3(q) = (1/3) sum q_i^3 (e-flat on E_cone). -/
def potF3 (q : Vec3Q) : RatQ :=
  RatQ.mk 1 3 * (q.1 * q.1 * q.1 + q.2.1 * q.2.1 * q.2.1 + q.2.2 * q.2.2 * q.2.2)

def gradF3 (q : Vec3Q) : Vec3Q := (q.1 * q.1, q.2.1 * q.2.1, q.2.2 * q.2.2)

def bregDivF3 (p q : Vec3Q) : RatQ :=
  potF3 p - potF3 q - dot3 (gradF3 q) (sub3 p q)

def pythDefectF3 (p qStar q : Vec3Q) : RatQ :=
  bregDivF3 p q - bregDivF3 p qStar - bregDivF3 qStar q

/-- Quartic Legendre potential F_4(q) = (1/4) sum q_i^4 (genuinely e-curved on E_cone!). -/
def potF4 (q : Vec3Q) : RatQ :=
  RatQ.mk 1 4 * (q.1 ^ 4 + q.2.1 ^ 4 + q.2.2 ^ 4)

def gradF4 (q : Vec3Q) : Vec3Q := (q.1 ^ 3, q.2.1 ^ 3, q.2.2 ^ 3)

def bregDivF4 (p q : Vec3Q) : RatQ :=
  potF4 p - potF4 q - dot3 (gradF4 q) (sub3 p q)

def pythDefectF4 (p qStar q : Vec3Q) : RatQ :=
  bregDivF4 p q - bregDivF4 p qStar - bregDivF4 qStar q

/-- Exact universal Bregman 3-point identity (for ANY potential F and gradient gradF):
    D_F(p || q) - D_F(p || q*) - D_F(q* || q) = <p - q*, gradF(q*) - gradF(q)>. -/
theorem bregman_three_point_general (F : Vec3Q → RatQ) (gF : Vec3Q → Vec3Q) (p qStar q : Vec3Q) :
    (F p - F q - dot3 (gF q) (sub3 p q)) -
      (F p - F qStar - dot3 (gF qStar) (sub3 p qStar)) -
      (F qStar - F q - dot3 (gF q) (sub3 qStar q)) =
    dot3 (sub3 p qStar) (sub3 (gF qStar) (gF q)) := by
  have hscalar : ∀ (gp gq x y z : RatQ),
      -(gq * (x - z)) + gp * (x - y) + gq * (y - z) = (x - y) * (gp - gq) := by
    intro gp gq x y z
    rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    have hm1 : gq * x = x * gq := RatQ.mul_comm _ _
    have hm2 : gp * x = x * gp := RatQ.mul_comm _ _
    have hm3 : gp * y = y * gp := RatQ.mul_comm _ _
    have hm4 : gq * y = y * gq := RatQ.mul_comm _ _
    rw [hm1, hm2, hm3, hm4]
    have hperm : -(x * gq) + gq * z + (x * gp + -(y * gp)) + (y * gq + -(gq * z)) =
        (x * gp + -(x * gq) + (-(y * gp) + y * gq)) + (gq * z + -(gq * z)) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
  have hF : ∀ (a b c d1 d2 d3 : RatQ),
      (a - b - d1) - (a - c - d2) - (c - b - d3) = -d1 + d2 + d3 := by
    intro a b c d1 d2 d3
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    have hperm : a + -b + -d1 + (-a + c + d2) + (-c + b + d3) =
        (-d1 + d2 + d3) + (a + -a) + (b + -b) + (c + -c) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_neg_cancel, RatQ.add_neg_cancel]
    simp only [RatQ.add_zero]
  rw [hF]
  unfold dot3 sub3
  simp only [RatQ.neg_add]
  have hsplit :
      -((gF q).1 * (p.1 - q.1)) + -((gF q).2.1 * (p.2.1 - q.2.1)) + -((gF q).2.2 * (p.2.2 - q.2.2)) +
      ((gF qStar).1 * (p.1 - qStar.1) + (gF qStar).2.1 * (p.2.1 - qStar.2.1) + (gF qStar).2.2 * (p.2.2 - qStar.2.2)) +
      ((gF q).1 * (qStar.1 - q.1) + (gF q).2.1 * (qStar.2.1 - q.2.1) + (gF q).2.2 * (qStar.2.2 - q.2.2)) =
      (-((gF q).1 * (p.1 - q.1)) + (gF qStar).1 * (p.1 - qStar.1) + (gF q).1 * (qStar.1 - q.1)) +
      (-((gF q).2.1 * (p.2.1 - q.2.1)) + (gF qStar).2.1 * (p.2.1 - qStar.2.1) + (gF q).2.1 * (qStar.2.1 - q.2.1)) +
      (-((gF q).2.2 * (p.2.2 - q.2.2)) + (gF qStar).2.2 * (p.2.2 - qStar.2.2) + (gF q).2.2 * (qStar.2.2 - q.2.2)) := by
    ac_rfl
  rw [hsplit, hscalar, hscalar, hscalar]

/-- Exact scalar factorization of quartic Bregman divergence:
    (1/4)(x^4 - y^4) - y^3(x - y) = (1/4)(x - y)^2 (x^2 + 2xy + 3y^2) >= 0 for x, y >= 0. -/
theorem bregDivF4_scalar_factor (x y : RatQ) :
    RatQ.mk 1 4 * (x ^ 4 - y ^ 4) - y ^ 3 * (x - y) =
      RatQ.mk 1 4 * ((x - y) * (x - y) * (x * x + RatQ.ofNat 2 * x * y + RatQ.ofNat 3 * y * y)) := by
  have h14_4 : RatQ.mk 1 4 * RatQ.ofNat 4 = 1 := by decide
  -- Proof via univariate polynomial reflection for y != 0 (setting t = x / y), and direct for y = 0!
  by_cases hy : y = 0
  · rw [hy]
    have h04 : (0 : RatQ) ^ 4 = 0 := by decide
    have h03 : (0 : RatQ) ^ 3 = 0 := by decide
    rw [h04, h03, RatQ.zero_mul, RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
    congr 1
    simp only [RatQ.pow_succ, RatQ.pow_zero, RatQ.one_mul]; ac_rfl
  · let t := x / y
    have hx : x = t * y := (RatQ.div_mul_cancel hy).symm
    have hunit : RatQ.mk 1 4 * (t ^ 4 - 1) - (t - 1) =
        RatQ.mk 1 4 * ((t - 1) * (t - 1) * (t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3)) := by
      have hL : RatQ.mk 1 4 * (t ^ 4 - 1) - (t - 1) =
          evalP (pSub (pScale (RatQ.mk 1 4) (pSub (pPow [0, 1] 4) [1])) [-1, 1]) t := by
        rw [evalP_sub, evalP_scale, evalP_sub, evalP_pow]
        have ht : evalP [0, 1] t = t := by simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_one, RatQ.zero_add]
        have h1 : evalP [1] t = 1 := by simp only [evalP, RatQ.mul_zero, RatQ.add_zero]
        have htm1 : evalP [-1, 1] t = t - 1 := by
          simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_one]
          rw [RatQ.add_comm, ← RatQ.sub_eq_add_neg]
        rw [ht, h1, htm1]
      have hR : RatQ.mk 1 4 * ((t - 1) * (t - 1) * (t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3)) =
          evalP (pScale (RatQ.mk 1 4) (pMul (pMul [-1, 1] [-1, 1]) [RatQ.ofNat 3, RatQ.ofNat 2, 1])) t := by
        rw [evalP_scale, evalP_mul, evalP_mul]
        have htm1 : evalP [-1, 1] t = t - 1 := by
          simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_one]
          rw [RatQ.add_comm, ← RatQ.sub_eq_add_neg]
        have hq : evalP [RatQ.ofNat 3, RatQ.ofNat 2, 1] t = t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3 := by
          simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_one, RatQ.mul_add]; ac_rfl
        rw [htm1, hq]
      rw [hL, hR]
      exact evalP_eq_of_norm_eq (by decide) t
    -- Multiply hunit by y^4
    have hmul := congrArg (fun z => z * y ^ 4) hunit
    have hLHS : (RatQ.mk 1 4 * (t ^ 4 - 1) - (t - 1)) * y ^ 4 =
        RatQ.mk 1 4 * (x ^ 4 - y ^ 4) - y ^ 3 * (x - y) := by
      rw [hx, RatQ.mul_pow, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.sub_mul, RatQ.mul_one,
          RatQ.mul_sub]
      congr 1
      · rw [RatQ.mul_assoc]
      · have hy4 : y ^ 4 = y ^ 3 * y := RatQ.pow_succ y 3
        rw [hy4, RatQ.sub_mul, RatQ.one_mul]; congr 1 <;> ac_rfl
    have hRHS : (RatQ.mk 1 4 * ((t - 1) * (t - 1) * (t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3))) * y ^ 4 =
        RatQ.mk 1 4 * ((x - y) * (x - y) * (x * x + RatQ.ofNat 2 * x * y + RatQ.ofNat 3 * y * y)) := by
      rw [hx]
      have hy4 : y ^ 4 = (y * y) * (y * y) := by
        simp only [RatQ.pow_succ, RatQ.pow_zero, RatQ.one_mul]; ac_rfl
      have h1 : (t - 1) * y = t * y - y := by rw [RatQ.sub_mul, RatQ.one_mul]
      have h2 : (t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3) * (y * y) =
          t * y * (t * y) + RatQ.ofNat 2 * (t * y) * y + RatQ.ofNat 3 * y * y := by
        simp only [RatQ.add_mul]
        congr 1
        · congr 1 <;> ac_rfl
        · ac_rfl
      calc RatQ.mk 1 4 * ((t - 1) * (t - 1) * (t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3)) * y ^ 4
          = RatQ.mk 1 4 * ((((t - 1) * y) * ((t - 1) * y)) *
              ((t * t + RatQ.ofNat 2 * t + RatQ.ofNat 3) * (y * y))) := by rw [hy4]; ac_rfl
        _ = RatQ.mk 1 4 * ((t * y - y) * (t * y - y) *
              (t * y * (t * y) + RatQ.ofNat 2 * (t * y) * y + RatQ.ofNat 3 * y * y)) := by
            rw [h1, h2]
    rwa [hLHS, hRHS] at hmul

/-- Exact nonnegativity of quartic Bregman divergence D_{F_4}(p || q) >= 0 on Q_{>=0}^3. -/
theorem bregDivF4_nonneg (p q : Vec3Q)
    (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2.1) (hp3 : 0 ≤ p.2.2)
    (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2.1) (hq3 : 0 ≤ q.2.2) :
    0 ≤ bregDivF4 p q := by
  have h1 : ∀ x y : RatQ, 0 ≤ x → 0 ≤ y → 0 ≤ RatQ.mk 1 4 * (x ^ 4 - y ^ 4) - y ^ 3 * (x - y) := by
    intro x y hx hy
    rw [bregDivF4_scalar_factor]
    apply RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.mk 1 4)
    apply RatQ.mul_nonneg (RatQ.sq_nonneg (x - y))
    have ha : 0 ≤ x * x := RatQ.sq_nonneg x
    have hb : 0 ≤ RatQ.ofNat 2 * x * y :=
      RatQ.mul_nonneg (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofNat 2) hx) hy
    have hc : 0 ≤ RatQ.ofNat 3 * y * y :=
      RatQ.mul_nonneg (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofNat 3) hy) hy
    have hab : 0 ≤ x * x + RatQ.ofNat 2 * x * y := by
      have := RatQ.add_le_add ha hb; rwa [RatQ.add_zero] at this
    have := RatQ.add_le_add hab hc; rwa [RatQ.add_zero] at this
  have hsplit : bregDivF4 p q =
      (RatQ.mk 1 4 * (p.1 ^ 4 - q.1 ^ 4) - q.1 ^ 3 * (p.1 - q.1)) +
      (RatQ.mk 1 4 * (p.2.1 ^ 4 - q.2.1 ^ 4) - q.2.1 ^ 3 * (p.2.1 - q.2.1)) +
      (RatQ.mk 1 4 * (p.2.2 ^ 4 - q.2.2 ^ 4) - q.2.2 ^ 3 * (p.2.2 - q.2.2)) := by
    unfold bregDivF4 potF4 gradF4 dot3 sub3
    simp only [RatQ.mul_add, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.mul_neg]
    ac_rfl
  rw [hsplit]
  have h12 : 0 ≤ (RatQ.mk 1 4 * (p.1 ^ 4 - q.1 ^ 4) - q.1 ^ 3 * (p.1 - q.1)) +
      (RatQ.mk 1 4 * (p.2.1 ^ 4 - q.2.1 ^ 4) - q.2.1 ^ 3 * (p.2.1 - q.2.1)) := by
    have := RatQ.add_le_add (h1 p.1 q.1 hp1 hq1) (h1 p.2.1 q.2.1 hp2 hq2)
    rwa [RatQ.add_zero] at this
  have := RatQ.add_le_add h12 (h1 p.2.2 q.2.2 hp3 hq3)
  rwa [RatQ.add_zero] at this

/-- Rational Pythagorean cone parameterization: q(u, v) = (u^2 - v^2, 2uv, u^2 + v^2) in E_cone. -/
def conePt (u v : RatQ) : Vec3Q :=
  (u * u - v * v, RatQ.ofNat 2 * u * v, u * u + v * v)

theorem conePt_on_E_cone (u v : RatQ) :
    let q := conePt u v
    q.1 * q.1 + q.2.1 * q.2.1 = q.2.2 * q.2.2 := by
  unfold conePt
  change (u * u - v * v) * (u * u - v * v) + (RatQ.ofNat 2 * u * v) * (RatQ.ofNat 2 * u * v) =
    (u * u + v * v) * (u * u + v * v)
  have h2sq : (RatQ.ofNat 2 * u * v) * (RatQ.ofNat 2 * u * v) =
      (u * u * (v * v) + u * u * (v * v)) + (u * u * (v * v) + u * u * (v * v)) := by
    have h4 : RatQ.ofNat 2 * RatQ.ofNat 2 = ((1 : RatQ) + 1) + (1 + 1) := by decide
    calc (RatQ.ofNat 2 * u * v) * (RatQ.ofNat 2 * u * v)
        = (RatQ.ofNat 2 * RatQ.ofNat 2) * (u * u * (v * v)) := by ac_rfl
      _ = (((1 : RatQ) + 1) + (1 + 1)) * (u * u * (v * v)) := by rw [h4]
      _ = _ := by simp only [RatQ.add_mul, RatQ.one_mul]
  rw [h2sq]
  simp only [RatQ.sub_eq_add_neg, RatQ.add_mul, RatQ.mul_add, RatQ.neg_mul, RatQ.mul_neg,
             RatQ.neg_add, RatQ.neg_neg]
  have h1 : v * v * (u * u) = u * u * (v * v) := by ac_rfl
  rw [h1]
  have hperm :
      u * u * (u * u) + -(u * u * (v * v)) + (-(u * u * (v * v)) + v * v * (v * v)) +
        (u * u * (v * v) + u * u * (v * v) + (u * u * (v * v) + u * u * (v * v))) =
      u * u * (u * u) + u * u * (v * v) + (u * u * (v * v) + v * v * (v * v)) +
        ((u * u * (v * v) + -(u * u * (v * v))) + (u * u * (v * v) + -(u * u * (v * v)))) := by ac_rfl
  rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_zero]

private theorem add_sub_cancel_left (a b : RatQ) : a + b - a = b := by
  rw [RatQ.sub_eq_add_neg]
  have hperm : a + b + -a = (a + -a) + b := by ac_rfl
  rw [hperm, RatQ.add_neg_cancel, RatQ.zero_add]

private theorem sub_sub_cancel_left (a b : RatQ) : a - b - a = -b := by
  simp only [RatQ.sub_eq_add_neg]
  have hperm : a + -b + -a = (a + -a) + -b := by ac_rfl
  rw [hperm, RatQ.add_neg_cancel, RatQ.zero_add]

/-- Exact e-flat control for the cubic potential F_3(q) = (1/3) sum q_i^3:
    in expectation coordinates eta = gradF3(q) = (q1^2, q2^2, q3^2), the cone
    E_cone = {q3^2 = q1^2 + q2^2} is the hyperplane {eta1 + eta2 - eta3 = 0}, hence e-flat.
    For ANY reference point qStar on E_cone and ANY point pFlat on the e-flat normal line
    pFlat = qStar + t * (1, 1, -1) (arbitrary t : RatQ), the Pythagorean defect vanishes
    for EVERY q on E_cone. The fixed witness (qStar, pFlat, t) = ((3,4,5), (4,5,4), 1)
    is the instance used in NonVacuity (q_adapt = (5,12,13)). -/
theorem bregman_F3_cone_eflat_pythagoras (qStar pFlat q : Vec3Q) (t : RatQ)
    (hstar : qStar.1 * qStar.1 + qStar.2.1 * qStar.2.1 = qStar.2.2 * qStar.2.2)
    (hflat : pFlat = (qStar.1 + t, qStar.2.1 + t, qStar.2.2 - t))
    (hcone : q.1 * q.1 + q.2.1 * q.2.1 = q.2.2 * q.2.2) :
    pythDefectF3 pFlat qStar q = 0 := by
  unfold pythDefectF3 bregDivF3
  rw [bregman_three_point_general potF3 gradF3 pFlat qStar q]
  unfold dot3 sub3 gradF3
  rw [hflat]
  have hd1 : qStar.1 + t - qStar.1 = t := add_sub_cancel_left qStar.1 t
  have hd2 : qStar.2.1 + t - qStar.2.1 = t := add_sub_cancel_left qStar.2.1 t
  have hd3 : qStar.2.2 - t - qStar.2.2 = -t := sub_sub_cancel_left qStar.2.2 t
  rw [hd1, hd2, hd3]
  have hfac : t * (qStar.1 * qStar.1 - q.1 * q.1) + t * (qStar.2.1 * qStar.2.1 - q.2.1 * q.2.1) +
      -t * (qStar.2.2 * qStar.2.2 - q.2.2 * q.2.2) =
      t * (qStar.1 * qStar.1 + qStar.2.1 * qStar.2.1 - qStar.2.2 * qStar.2.2) -
        t * (q.1 * q.1 + q.2.1 * q.2.1 - q.2.2 * q.2.2) := by
    simp only [RatQ.sub_eq_add_neg, RatQ.mul_add, RatQ.neg_add, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
    ac_rfl
  rw [hfac, hstar, hcone]
  simp only [RatQ.sub_self, RatQ.mul_zero]

/-- Exact integer Bernstein coefficients [8, 16, 24, 30, 24] of the global degree-4
    curved Bregman cone quotient Q_4(t) on t = v/u in [0, 1]. -/
def coneQ4BernCoeffs : Nat → RatQ
  | 0 => RatQ.ofNat 8
  | 1 => RatQ.ofNat 16
  | 2 => RatQ.ofNat 24
  | 3 => RatQ.ofNat 30
  | 4 => RatQ.ofNat 24
  | _ => 0

theorem coneQ4BernCoeffs_ge_8 (i : Nat) (hi : i ≤ 4) : RatQ.ofNat 8 ≤ coneQ4BernCoeffs i := by
  match i with
  | 0 => exact RatQ.le_refl _
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | n + 5 => omega

/-- Exact degree-6 polynomial identity on E_cone proved cleanly via our constructive polynomial
    reflection kernel:
    20(1 - t^2)^3 + 15(2t)^3 - 12(1 + t^2)^3 = (1 - 2t)^2 * bernEval1 4 [8, 16, 24, 30, 24] t! -/
private theorem cone_bernstein_poly_identity (t : RatQ) :
    RatQ.ofNat 20 * (1 - t * t) ^ 3 + RatQ.ofNat 15 * (RatQ.ofNat 2 * t) ^ 3 -
      RatQ.ofNat 12 * (1 + t * t) ^ 3 =
    (1 - RatQ.ofNat 2 * t) * (1 - RatQ.ofNat 2 * t) * bernEval1 4 coneQ4BernCoeffs t := by
  let pL := pSub (pAdd (pScale (RatQ.ofNat 20) (pPow [1, 0, -1] 3))
                       (pScale (RatQ.ofNat 15) (pPow [0, RatQ.ofNat 2] 3)))
                 (pScale (RatQ.ofNat 12) (pPow [1, 0, 1] 3))
  let pR := pMul (pMul [1, -RatQ.ofNat 2] [1, -RatQ.ofNat 2]) (bernEval1P 4 coneQ4BernCoeffs)
  have hL : RatQ.ofNat 20 * (1 - t * t) ^ 3 + RatQ.ofNat 15 * (RatQ.ofNat 2 * t) ^ 3 -
      RatQ.ofNat 12 * (1 + t * t) ^ 3 = evalP pL t := by
    simp only [pL, evalP_sub, evalP_add, evalP_scale, evalP_pow]
    have h1 : evalP [1, 0, -1] t = 1 - t * t := by
      simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_neg, RatQ.mul_one, RatQ.zero_add]
      rw [← RatQ.sub_eq_add_neg]
    have h2 : evalP [0, RatQ.ofNat 2] t = RatQ.ofNat 2 * t := by
      simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add]; ac_rfl
    have h3 : evalP [1, 0, 1] t = 1 + t * t := by
      simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_one, RatQ.zero_add]
    rw [h1, h2, h3]
  have hR : (1 - RatQ.ofNat 2 * t) * (1 - RatQ.ofNat 2 * t) * bernEval1 4 coneQ4BernCoeffs t =
      evalP pR t := by
    simp only [pR, evalP_mul, evalP_bernEval1P]
    have h12 : evalP [1, -RatQ.ofNat 2] t = 1 - RatQ.ofNat 2 * t := by
      simp only [evalP, RatQ.mul_zero, RatQ.add_zero, RatQ.mul_neg]
      rw [RatQ.mul_comm t, ← RatQ.sub_eq_add_neg]
    rw [h12]
  rw [hL, hR]
  exact evalP_eq_of_norm_eq (by decide) t

/-- Global curved Bregman Pythagorean-defect positivity on E_cone via a Bernstein certificate.
    For the quartic Legendre potential F_4(q) = (1/4) sum q_i^4, the fixed reference point
    q* = (3, 4, 5) on E_cone (no projection property of q* is claimed or used),
    and interior truth p = (2, 13/4, 28/5):
    For EVERY rational cone point q(u, v) = (u^2 - v^2, 2uv, u^2 + v^2) with 0 <= v <= u and u > 0:
      (1) pythDefectF4 p q* (conePt u v) >= 0 globally on E_cone, AND
      (2) STRICTLY > 0 whenever u != 2v (quantitatively >= (2/5)(u - 2v)^2 u^4),
    certified via the univariate Bernstein theorem on the coefficients [8, 16, 24, 30, 24]. -/
theorem bregman_F4_cone_global_bernstein_pos (u v : RatQ) (hu : 0 < u) (hv0 : 0 ≤ v) (hvu : v ≤ u) :
    let qStar : Vec3Q := (RatQ.ofNat 3, RatQ.ofNat 4, RatQ.ofNat 5)
    let pInt : Vec3Q := (RatQ.ofNat 2, RatQ.mk 13 4, RatQ.mk 28 5)
    pythDefectF4 pInt qStar (conePt u v) =
      RatQ.mk 1 20 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * (u ^ 4) *
        bernEval1 4 coneQ4BernCoeffs (v / u) ∧
    (RatQ.mk 2 5 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * (u ^ 4) ≤
      pythDefectF4 pInt qStar (conePt u v)) ∧
    (u ≠ RatQ.ofNat 2 * v → 0 < pythDefectF4 pInt qStar (conePt u v)) := by
  intro qStar pInt
  have hu_ne : u ≠ 0 := RatQ.ne_of_gt hu
  let t := v / u
  have hv_eq : v = t * u := (RatQ.div_mul_cancel hu_ne).symm
  have ht0 : 0 ≤ t := RatQ.div_nonneg hv0 hu
  have ht1 : t ≤ 1 := by
    rw [RatQ.div_le_iff hu, RatQ.one_mul]
    exact hvu
  have hfact : pythDefectF4 pInt qStar (conePt u v) =
      RatQ.mk 1 20 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * (u ^ 4) *
        bernEval1 4 coneQ4BernCoeffs t := by
    unfold pythDefectF4 bregDivF4
    rw [bregman_three_point_general potF4 gradF4 pInt qStar (conePt u v)]
    unfold dot3 sub3 gradF4 conePt
    have hd1 : RatQ.ofNat 2 - RatQ.ofNat 3 = -1 := by decide
    have hd2 : RatQ.mk 13 4 - RatQ.ofNat 4 = RatQ.mk (-3) 4 := by decide
    have hd3 : RatQ.mk 28 5 - RatQ.ofNat 5 = RatQ.mk 3 5 := by decide
    change (RatQ.ofNat 2 - RatQ.ofNat 3) * (RatQ.ofNat 3 ^ 3 - (u * u - v * v) ^ 3) +
           (RatQ.mk 13 4 - RatQ.ofNat 4) * (RatQ.ofNat 4 ^ 3 - (RatQ.ofNat 2 * u * v) ^ 3) +
           (RatQ.mk 28 5 - RatQ.ofNat 5) * (RatQ.ofNat 5 ^ 3 - (u * u + v * v) ^ 3) = _
    rw [hd1, hd2, hd3]
    have hconst0 : (-1 : RatQ) * (RatQ.ofNat 3 ^ 3) + RatQ.mk (-3) 4 * (RatQ.ofNat 4 ^ 3) +
        RatQ.mk 3 5 * (RatQ.ofNat 5 ^ 3) = 0 := by decide
    have hc1 : -(-1 : RatQ) = RatQ.mk 1 20 * RatQ.ofNat 20 := by decide
    have hc2 : -(RatQ.mk (-3) 4) = RatQ.mk 1 20 * RatQ.ofNat 15 := by decide
    have hc3 : -(RatQ.mk 3 5) = -(RatQ.mk 1 20 * RatQ.ofNat 12) := by decide
    have hlin : (-1 : RatQ) * (RatQ.ofNat 3 ^ 3 - (u * u - v * v) ^ 3) +
        RatQ.mk (-3) 4 * (RatQ.ofNat 4 ^ 3 - (RatQ.ofNat 2 * u * v) ^ 3) +
        RatQ.mk 3 5 * (RatQ.ofNat 5 ^ 3 - (u * u + v * v) ^ 3) =
        RatQ.mk 1 20 * (RatQ.ofNat 20 * (u * u - v * v) ^ 3 +
          RatQ.ofNat 15 * (RatQ.ofNat 2 * u * v) ^ 3 -
          RatQ.ofNat 12 * (u * u + v * v) ^ 3) := by
      simp only [RatQ.mul_sub]
      have hre : (-1 : RatQ) * RatQ.ofNat 3 ^ 3 - (-1) * (u * u - v * v) ^ 3 +
          (RatQ.mk (-3) 4 * RatQ.ofNat 4 ^ 3 - RatQ.mk (-3) 4 * (RatQ.ofNat 2 * u * v) ^ 3) +
          (RatQ.mk 3 5 * RatQ.ofNat 5 ^ 3 - RatQ.mk 3 5 * (u * u + v * v) ^ 3) =
          ((-1 : RatQ) * RatQ.ofNat 3 ^ 3 + RatQ.mk (-3) 4 * RatQ.ofNat 4 ^ 3 + RatQ.mk 3 5 * RatQ.ofNat 5 ^ 3) +
          (-(-1 : RatQ)) * (u * u - v * v) ^ 3 +
          (-(RatQ.mk (-3) 4)) * (RatQ.ofNat 2 * u * v) ^ 3 +
          (-(RatQ.mk 3 5)) * (u * u + v * v) ^ 3 := by
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_mul]; ac_rfl
      rw [hre, hconst0, RatQ.zero_add, hc1, hc2, hc3]
      simp only [RatQ.mul_add, RatQ.mul_assoc, RatQ.neg_mul, RatQ.sub_eq_add_neg]
    rw [hlin]
    have hq1 : (u * u - v * v) ^ 3 = u ^ 6 * (1 - t * t) ^ 3 := by
      rw [hv_eq]
      have hfac : u * u - t * u * (t * u) = (u * u) * (1 - t * t) := by
        rw [RatQ.mul_sub, RatQ.mul_one]; congr 1; ac_rfl
      rw [hfac, RatQ.mul_pow]
      congr 1
      simp only [RatQ.pow_succ, RatQ.pow_zero, RatQ.one_mul]; ac_rfl
    have hq2 : (RatQ.ofNat 2 * u * v) ^ 3 = u ^ 6 * (RatQ.ofNat 2 * t) ^ 3 := by
      rw [hv_eq]
      have hfac : RatQ.ofNat 2 * u * (t * u) = (u * u) * (RatQ.ofNat 2 * t) := by ac_rfl
      rw [hfac, RatQ.mul_pow]
      congr 1
      simp only [RatQ.pow_succ, RatQ.pow_zero, RatQ.one_mul]; ac_rfl
    have hq3 : (u * u + v * v) ^ 3 = u ^ 6 * (1 + t * t) ^ 3 := by
      rw [hv_eq]
      have hfac : u * u + t * u * (t * u) = (u * u) * (1 + t * t) := by
        rw [RatQ.mul_add, RatQ.mul_one]; congr 1; ac_rfl
      rw [hfac, RatQ.mul_pow]
      congr 1
      simp only [RatQ.pow_succ, RatQ.pow_zero, RatQ.one_mul]; ac_rfl
    rw [hq1, hq2, hq3]
    have hpull : RatQ.ofNat 20 * (u ^ 6 * (1 - t * t) ^ 3) +
        RatQ.ofNat 15 * (u ^ 6 * (RatQ.ofNat 2 * t) ^ 3) -
        RatQ.ofNat 12 * (u ^ 6 * (1 + t * t) ^ 3) =
        u ^ 6 * (RatQ.ofNat 20 * (1 - t * t) ^ 3 + RatQ.ofNat 15 * (RatQ.ofNat 2 * t) ^ 3 -
          RatQ.ofNat 12 * (1 + t * t) ^ 3) := by
      rw [RatQ.mul_sub, RatQ.mul_add]
      congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl
    rw [hpull, cone_bernstein_poly_identity t]
    have hu2v : (u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v) * u ^ 4 =
        u ^ 6 * ((1 - RatQ.ofNat 2 * t) * (1 - RatQ.ofNat 2 * t)) := by
      rw [hv_eq]
      have hlin2 : u - RatQ.ofNat 2 * (t * u) = u * (1 - RatQ.ofNat 2 * t) := by
        rw [RatQ.mul_sub, RatQ.mul_one]; congr 1; ac_rfl
      rw [hlin2]
      have hu6 : u ^ 6 = (u * u) * u ^ 4 := by
        simp only [RatQ.pow_succ, RatQ.pow_zero, RatQ.one_mul]; ac_rfl
      rw [hu6]; ac_rfl
    calc RatQ.mk 1 20 * (u ^ 6 * ((1 - RatQ.ofNat 2 * t) * (1 - RatQ.ofNat 2 * t) *
            bernEval1 4 coneQ4BernCoeffs t))
        = RatQ.mk 1 20 * (u ^ 6 * ((1 - RatQ.ofNat 2 * t) * (1 - RatQ.ofNat 2 * t))) *
            bernEval1 4 coneQ4BernCoeffs t := by ac_rfl
      _ = RatQ.mk 1 20 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v) * u ^ 4) *
            bernEval1 4 coneQ4BernCoeffs t := by rw [← hu2v]
      _ = RatQ.mk 1 20 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * u ^ 4 *
            bernEval1 4 coneQ4BernCoeffs t := by ac_rfl
  have hbern_ge : RatQ.ofNat 8 ≤ bernEval1 4 coneQ4BernCoeffs t :=
    bernEval1_lower_bound 4 coneQ4BernCoeffs (RatQ.ofNat 8) coneQ4BernCoeffs_ge_8 t ht0 ht1
  have hpref_nn : 0 ≤ RatQ.mk 1 20 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * u ^ 4 :=
    RatQ.mul_nonneg
      (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.mk 1 20) (RatQ.sq_nonneg _))
      (RatQ.pow_nonneg (RatQ.le_of_lt hu) 4)
  have hlb : RatQ.mk 2 5 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * u ^ 4 ≤
      pythDefectF4 pInt qStar (conePt u v) := by
    rw [hfact]
    have hmul := RatQ.mul_le_mul_of_nonneg_left hbern_ge hpref_nn
    have h25 : RatQ.mk 1 20 * RatQ.ofNat 8 = RatQ.mk 2 5 := by decide
    have hL : RatQ.mk 1 20 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * u ^ 4 * RatQ.ofNat 8 =
        RatQ.mk 2 5 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * u ^ 4 := by
      rw [← h25]; ac_rfl
    rwa [hL] at hmul
  refine ⟨hfact, hlb, ?_⟩
  intro hne
  have hdiff_ne : u - RatQ.ofNat 2 * v ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun z => z + RatQ.ofNat 2 * v) h0
    rwa [RatQ.zero_add, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at this
  have hpos_lb : 0 < RatQ.mk 2 5 * ((u - RatQ.ofNat 2 * v) * (u - RatQ.ofNat 2 * v)) * u ^ 4 :=
    RatQ.mul_pos (RatQ.mul_pos (by decide : (0 : RatQ) < RatQ.mk 2 5) (RatQ.sq_pos hdiff_ne))
      (RatQ.pow_pos hu 4)
  exact RatQ.lt_of_lt_of_le hpos_lb hlb

/-- Exterior sign reversal by linear reflection. The exterior point is the reflection
    p_ext = 2 q* - p_int of p_int = (2, 13/4, 28/5) through q* = (3, 4, 5), i.e.
    p_ext = (4, 19/4, 22/5). The Pythagorean defect is affine-linear in p - q* (three-point
    identity), so it changes sign exactly: Delta(p_ext) = -Delta(p_int) < 0 on the cone
    points with 0 <= v <= u, u > 0, u != 2v. No geometric boundary statement is claimed. -/
theorem bregman_F4_cone_exterior_sign_reversal (u v : RatQ)
    (hu : 0 < u) (hv0 : 0 ≤ v) (hvu : v ≤ u) (hne : u ≠ RatQ.ofNat 2 * v) :
    let qStar : Vec3Q := (RatQ.ofNat 3, RatQ.ofNat 4, RatQ.ofNat 5)
    let pInt : Vec3Q := (RatQ.ofNat 2, RatQ.mk 13 4, RatQ.mk 28 5)
    let pExt : Vec3Q := (RatQ.ofNat 4, RatQ.mk 19 4, RatQ.mk 22 5)
    pythDefectF4 pExt qStar (conePt u v) = -pythDefectF4 pInt qStar (conePt u v) ∧
    pythDefectF4 pExt qStar (conePt u v) < 0 := by
  intro qStar pInt pExt
  have hneg : pythDefectF4 pExt qStar (conePt u v) = -pythDefectF4 pInt qStar (conePt u v) := by
    unfold pythDefectF4 bregDivF4
    rw [bregman_three_point_general potF4 gradF4 pExt qStar (conePt u v),
        bregman_three_point_general potF4 gradF4 pInt qStar (conePt u v)]
    unfold dot3 sub3
    have e1 : pExt.1 - qStar.1 = -(pInt.1 - qStar.1) := by decide
    have e2 : pExt.2.1 - qStar.2.1 = -(pInt.2.1 - qStar.2.1) := by decide
    have e3 : pExt.2.2 - qStar.2.2 = -(pInt.2.2 - qStar.2.2) := by decide
    rw [e1, e2, e3]
    simp only [RatQ.neg_mul, RatQ.neg_add]
  have hpos := (bregman_F4_cone_global_bernstein_pos u v hu hv0 hvu).2.2 hne
  refine ⟨hneg, ?_⟩
  rw [hneg]
  have := RatQ.add_lt_add_right hpos (-pythDefectF4 pInt qStar (conePt u v))
  rwa [RatQ.zero_add, RatQ.add_neg_cancel] at this

/-- Certified width-1/8 patch around (u, v) = (3, 2), which maps to (5, 12, 13) on E_cone:
    For EVERY rational point (u, v) in the width-1/8 patch [47/16, 49/16] x [31/16, 33/16]
    centered at (3, 2) (mapping to [5, 12, 13] on E_cone), Delta_Pyth^{F_4}(p, [3,4,5], q(u,v)) > 0! -/
theorem bregman_F4_width_one_eighth_patch_cert (u v : RatQ)
    (huL : RatQ.mk 47 16 ≤ u) (huU : u ≤ RatQ.mk 49 16)
    (hvL : RatQ.mk 31 16 ≤ v) (hvU : v ≤ RatQ.mk 33 16) :
    let qStar : Vec3Q := (RatQ.ofNat 3, RatQ.ofNat 4, RatQ.ofNat 5)
    let pInt : Vec3Q := (RatQ.ofNat 2, RatQ.mk 13 4, RatQ.mk 28 5)
    0 < pythDefectF4 pInt qStar (conePt u v) := by
  have hu : 0 < u := RatQ.lt_of_lt_of_le (by decide : (0 : RatQ) < RatQ.mk 47 16) huL
  have hv0 : 0 ≤ v := RatQ.le_trans (by decide : (0 : RatQ) ≤ RatQ.mk 31 16) hvL
  have hvu : v ≤ u := RatQ.le_trans hvU (RatQ.le_trans (by decide : RatQ.mk 33 16 ≤ RatQ.mk 47 16) huL)
  have hne : u ≠ RatQ.ofNat 2 * v := by
    have h2v : RatQ.mk 62 16 ≤ RatQ.ofNat 2 * v := by
      have h := RatQ.mul_le_mul_of_nonneg_left hvL (by decide : (0 : RatQ) ≤ RatQ.ofNat 2)
      have h62 : RatQ.ofNat 2 * RatQ.mk 31 16 = RatQ.mk 62 16 := by decide
      rwa [h62] at h
    have hlt : u < RatQ.ofNat 2 * v :=
      RatQ.lt_of_le_of_lt huU (RatQ.lt_of_lt_of_le (by decide : RatQ.mk 49 16 < RatQ.mk 62 16) h2v)
    exact RatQ.ne_of_lt hlt
  exact (bregman_F4_cone_global_bernstein_pos u v hu hv0 hvu).2.2 hne

/-! ### Self-Concordant / Quartic Dikin-Ball Two-Sided Rational Convexity Certificates -/

/-- Exact Bernstein coefficients [1/2, 5/6, 11/6] for the quartic Dikin-ball Hessian ratio
    1 + (2/3)s + (1/6)s^2 on s = 2t - 1 in [-1, 1] (t in [0, 1]). -/
def dikinRatioBernCoeffs : Nat → RatQ
  | 0 => RatQ.mk 1 2
  | 1 => RatQ.mk 5 6
  | 2 => RatQ.mk 11 6
  | _ => 0

theorem dikin_ratio_bernstein_exact (t : RatQ) :
    let s := RatQ.ofNat 2 * t - 1
    1 + RatQ.mk 2 3 * s + RatQ.mk 1 6 * (s * s) = bernEval1 2 dikinRatioBernCoeffs t := by
  intro s
  let pL := pAdd (pAdd [1] (pScale (RatQ.mk 2 3) [-1, RatQ.ofNat 2]))
                 (pScale (RatQ.mk 1 6) (pMul [-1, RatQ.ofNat 2] [-1, RatQ.ofNat 2]))
  have hL : 1 + RatQ.mk 2 3 * s + RatQ.mk 1 6 * (s * s) = evalP pL t := by
    simp only [pL, evalP_add, evalP_scale, evalP_mul]
    have h1 : evalP [1] t = 1 := by simp only [evalP, RatQ.mul_zero, RatQ.add_zero]
    have hs : evalP [-1, RatQ.ofNat 2] t = s := by
      simp only [evalP, RatQ.mul_zero, RatQ.add_zero, s]
      rw [RatQ.mul_comm t, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
    rw [h1, hs]
  rw [hL, ← evalP_bernEval1P 2 dikinRatioBernCoeffs t]
  exact evalP_eq_of_norm_eq (by decide) t

/-- Two-sided envelope of the quadratic ratio 1 + (2/3)s + (1/6)s^2 on s = 2t - 1 in [-1, 1]
    (t in [0, 1]), bracketed in [1/2, 11/6] via the Bernstein coefficients [1/2, 5/6, 11/6]. -/
theorem self_concordant_dikin_bernstein_envelope (t : RatQ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let s := RatQ.ofNat 2 * t - 1
    RatQ.mk 1 2 ≤ 1 + RatQ.mk 2 3 * s + RatQ.mk 1 6 * (s * s) ∧
    1 + RatQ.mk 2 3 * s + RatQ.mk 1 6 * (s * s) ≤ RatQ.mk 11 6 := by
  intro s
  rw [dikin_ratio_bernstein_exact t]
  constructor
  · apply bernEval1_lower_bound 2 dikinRatioBernCoeffs (RatQ.mk 1 2) _ t ht0 ht1
    intro i hi
    match i with
    | 0 => exact RatQ.le_refl _
    | 1 => decide
    | 2 => decide
    | n + 3 => omega
  · have hpart : RatQ.mk 11 6 = RatQ.sumNat 3 (fun i => RatQ.mk 11 6 * bernBasis 2 i t) := by
      rw [RatQ.sumNat_mul_left, bern_partition_of_unity 2 t, RatQ.mul_one]
    rw [hpart]
    unfold bernEval1
    apply RatQ.sumNat_le_sumNat
    intro i hi
    apply RatQ.mul_le_mul_of_nonneg_right _ (bernBasis_nonneg 2 i t ht0 ht1)
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => exact RatQ.le_refl _
    | n + 3 => omega

/-- Bivariate tensor-product envelope certified by bernEval2 with the 3x3 product
    coefficients c_i c_j of [1/2, 5/6, 11/6]: the bivariate Bernstein polynomial factors as
    the product of the two univariate ratios, and lies in [1/4, 121/36] on [0, 1]^2. -/
theorem bivariate_dikin_product_bernstein_cert (tx ty : RatQ)
    (hx0 : 0 ≤ tx) (hx1 : tx ≤ 1) (hy0 : 0 ≤ ty) (hy1 : ty ≤ 1) :
    let c2 : Nat → Nat → RatQ := fun i j => dikinRatioBernCoeffs i * dikinRatioBernCoeffs j
    bernEval2 2 2 c2 tx ty = bernEval1 2 dikinRatioBernCoeffs tx * bernEval1 2 dikinRatioBernCoeffs ty ∧
    RatQ.mk 1 4 ≤ bernEval2 2 2 c2 tx ty ∧ bernEval2 2 2 c2 tx ty ≤ RatQ.mk 121 36 := by
  intro c2
  have hfac : bernEval2 2 2 c2 tx ty =
      bernEval1 2 dikinRatioBernCoeffs tx * bernEval1 2 dikinRatioBernCoeffs ty :=
    bernEval2_product_factor 2 2 dikinRatioBernCoeffs dikinRatioBernCoeffs tx ty
  have hlo : ∀ i, i ≤ 2 → RatQ.mk 1 2 ≤ dikinRatioBernCoeffs i := by
    intro i hi
    match i with | 0 => exact RatQ.le_refl _ | 1 => decide | 2 => decide | n + 3 => omega
  have hhi : ∀ i, i ≤ 2 → dikinRatioBernCoeffs i ≤ RatQ.mk 11 6 := by
    intro i hi
    match i with | 0 => decide | 1 => decide | 2 => exact RatQ.le_refl _ | n + 3 => omega
  have hxL := bernEval1_lower_bound 2 dikinRatioBernCoeffs (RatQ.mk 1 2) hlo tx hx0 hx1
  have hyL := bernEval1_lower_bound 2 dikinRatioBernCoeffs (RatQ.mk 1 2) hlo ty hy0 hy1
  have hxU := bernEval1_upper_bound 2 dikinRatioBernCoeffs (RatQ.mk 11 6) hhi tx hx0 hx1
  have hyU := bernEval1_upper_bound 2 dikinRatioBernCoeffs (RatQ.mk 11 6) hhi ty hy0 hy1
  have hhalf : (0 : RatQ) ≤ RatQ.mk 1 2 := by decide
  have hxN : 0 ≤ bernEval1 2 dikinRatioBernCoeffs tx := RatQ.le_trans hhalf hxL
  refine ⟨hfac, ?_, ?_⟩
  · rw [hfac]
    have h14 : RatQ.mk 1 4 = RatQ.mk 1 2 * RatQ.mk 1 2 := by decide
    rw [h14]
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hyL hhalf)
      (RatQ.mul_le_mul_of_nonneg_right hxL (RatQ.le_trans hhalf hyL))
  · rw [hfac]
    have h121 : RatQ.mk 121 36 = RatQ.mk 11 6 * RatQ.mk 11 6 := by decide
    rw [h121]
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hyU hxN)
      (RatQ.mul_le_mul_of_nonneg_right hxU (by decide))

end Strike3.BernsteinBregman
