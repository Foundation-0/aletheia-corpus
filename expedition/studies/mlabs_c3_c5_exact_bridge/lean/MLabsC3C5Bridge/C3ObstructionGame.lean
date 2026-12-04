/-
  MLabsC3C5Bridge/C3ObstructionGame.lean

  Convergence C3: Unified Schur / Farkas / Krein / Anti-Goodhart Obstruction Game
  & Cross-Repo Certification Bridges (`continuum`, `holosphere`, `silisense`,
  `siliquant`, `transverse-interp`, `holoemit`, `mcproof`, `warp-drive`).

  Strictly Pure-`Init` Lean 4.36.0 (`packages = []`), ZERO axioms (`[]`:
  0 `Classical.choice`, 0 `propext`, 0 `Quot.sound`, 0 `sorryAx`).
-/

import MLabsC3C5Bridge.ZeroAxiomRing
import MLabsC3C5Bridge.C5MantissaCliffs

namespace MLabsC3C5Bridge

/-! ## 1. Finite Sums Over Constructive `Z` & `GZ` (0 Axioms) -/

def zSum : Nat → (Nat → Z) → Z
  | 0, _ => zZero
  | k + 1, f => zAdd (zSum k f) (f k)

theorem zSum_congr (f g : Nat → Z) :
    ∀ k : Nat, (∀ i : Nat, i < k → zEq (f i) (g i)) → zEq (zSum k f) (zSum k g)
  | 0, _ => zEq_refl zZero
  | k + 1, h =>
    zAdd_congr
      (zSum_congr f g k (fun i hi => h i (nat_le_step hi)))
      (h k Nat.le.refl)

theorem zSum_zero : ∀ k : Nat, zEq (zSum k (fun _ => zZero)) zZero
  | 0 => zEq_refl zZero
  | k + 1 => zEq_trans (zAdd_congr (zSum_zero k) (zEq_refl zZero)) (zAdd_zero zZero)

theorem zSum_add (f g : Nat → Z) :
    ∀ k : Nat, zEq (zSum k (fun i => zAdd (f i) (g i))) (zAdd (zSum k f) (zSum k g))
  | 0 => zEq_symm (zAdd_zero zZero)
  | k + 1 => by
    unfold zSum
    have ih := zSum_add f g k
    have h1 := zAdd_congr ih (zEq_refl (zAdd (f k) (g k)))
    -- ((A + B) + (C + D)) = ((A + C) + (B + D))
    have hswap : ∀ A B C D : Z, zEq (zAdd (zAdd A B) (zAdd C D)) (zAdd (zAdd A C) (zAdd B D)) := by
      intro A B C D
      exact zEq_trans (zAdd_assoc A B (zAdd C D))
        (zEq_trans (zAdd_congr (zEq_refl A)
          (zEq_trans (zEq_symm (zAdd_assoc B C D))
            (zEq_trans (zAdd_congr (zAdd_comm B C) (zEq_refl D)) (zAdd_assoc C B D))))
          (zEq_symm (zAdd_assoc A C (zAdd B D))))
    exact zEq_trans h1 (hswap (zSum k f) (zSum k g) (f k) (g k))

theorem zSum_scale_left (c : Z) (f : Nat → Z) :
    ∀ k : Nat, zEq (zSum k (fun i => zMul c (f i))) (zMul c (zSum k f))
  | 0 => zEq_symm (zMul_zero c)
  | k + 1 =>
    zEq_trans (zAdd_congr (zSum_scale_left c f k) (zEq_refl (zMul c (f k))))
      (zEq_symm (zMul_add c (zSum k f) (f k)))

theorem zSum_scale_right (f : Nat → Z) (c : Z) (k : Nat) :
    zEq (zSum k (fun i => zMul (f i) c)) (zMul (zSum k f) c) :=
  zEq_trans
    (zSum_congr (fun i => zMul (f i) c) (fun i => zMul c (f i)) k (fun i _ => zMul_comm (f i) c))
    (zEq_trans (zSum_scale_left c f k) (zMul_comm c (zSum k f)))

theorem zSum_swap (F : Nat → Nat → Z) :
    ∀ m n : Nat,
      zEq (zSum m (fun i => zSum n (fun j => F i j)))
          (zSum n (fun j => zSum m (fun i => F i j)))
  | 0, n => zEq_symm (zSum_zero n)
  | m + 1, n =>
    let ih := zSum_swap F m n
    zEq_trans (zAdd_congr ih (zEq_refl (zSum n (fun j => F m j))))
      (zEq_symm (zSum_add (fun j => zSum m (fun i => F i j)) (fun j => F m j) n))

theorem zSum_le_zSum (f g : Nat → Z) :
    ∀ k : Nat, (∀ i : Nat, i < k → zLe (f i) (g i)) → zLe (zSum k f) (zSum k g)
  | 0, _ => zLe_refl zZero
  | k + 1, h =>
    zLe_add
      (zSum_le_zSum f g k (fun i hi => h i (nat_le_step hi)))
      (h k Nat.le.refl)

/-! ## 2. Exact `2 × 2` Cleared-Denominator Schur Complement & Range-Inclusion Equivalence -/

/-- Exact symmetric `2 × 2` integer matrix `[[a, b], [b, d]]`. -/
structure Sym2Z where
  a : Z
  b : Z
  d : Z

/-- Quadratic form `Q_M(x, y) = a x^2 + 2 b x y + d y^2` over `Z`. -/
def quad2 (M : Sym2Z) (x y : Z) : Z :=
  zAdd (zAdd (zMul M.a (zSq x)) (zMul (zAdd M.b M.b) (zMul x y))) (zMul M.d (zSq y))

/-- Cleared-denominator Schur complement `S_d = a*d - b^2`. -/
def schurDet2 (M : Sym2Z) : Z :=
  zSub (zMul M.a M.d) (zSq M.b)

/-- Helper: `a - b + c = a + c - b` and ring reassociation on `Z`. -/
private theorem zAdd_left_comm (a b c : Z) : zEq (zAdd a (zAdd b c)) (zAdd b (zAdd a c)) :=
  zEq_trans (zEq_symm (zAdd_assoc a b c))
    (zEq_trans (zAdd_congr (zAdd_comm a b) (zEq_refl c)) (zAdd_assoc b a c))

private theorem zAdd_right_comm (a b c : Z) : zEq (zAdd (zAdd a b) c) (zAdd (zAdd a c) b) :=
  zEq_trans (zAdd_assoc a b c)
    (zEq_trans (zAdd_congr (zEq_refl a) (zAdd_comm b c)) (zEq_symm (zAdd_assoc a c b)))

private theorem zSq_add (u v : Z) :
    zEq (zSq (zAdd u v)) (zAdd (zAdd (zSq u) (zAdd (zMul u v) (zMul u v))) (zSq v)) := by
  unfold zSq
  have h1 := zMul_add (zAdd u v) u v
  have h2 := zAdd_congr (zAdd_mul u v u) (zAdd_mul u v v)
  have h3 := zEq_trans h1 h2
  -- ((u*u + v*u) + (u*v + v*v)) = ((u*u + (u*v + u*v)) + v*v)
  have hvu : zEq (zMul v u) (zMul u v) := zMul_comm v u
  have h4 := zEq_trans h3 (zAdd_congr (zAdd_congr (zEq_refl (zMul u u)) hvu) (zEq_refl (zAdd (zMul u v) (zMul v v))))
  have h5 := zEq_trans h4 (zEq_symm (zAdd_assoc (zAdd (zMul u u) (zMul u v)) (zMul u v) (zMul v v)))
  exact zEq_trans h5 (zAdd_congr (zAdd_assoc (zMul u u) (zMul u v) (zMul u v)) (zEq_refl (zMul v v)))

/-- **THEOREM (`schur2_congruence_exact`) — Universal Cleared-Denominator Schur Congruence:**
    For EVERY symmetric `2 × 2` integer matrix `M = [[a, b], [b, d]]` and EVERY `(x, y) ∈ Z^2`,
    `d * Q_M(x, y) = (a*d - b^2) * x^2 + (b*x + d*y)^2`. -/
theorem schur2_congruence_exact (M : Sym2Z) (x y : Z) :
    zEq (zMul M.d (quad2 M x y))
        (zAdd (zMul (schurDet2 M) (zSq x)) (zSq (zAdd (zMul M.b x) (zMul M.d y)))) := by
  -- Expand LHS: d*(a*x^2) + d*((b+b)*(x*y)) + d*(d*y^2)
  have hl1 : zEq (zMul M.d (quad2 M x y))
      (zAdd (zAdd (zMul M.d (zMul M.a (zSq x))) (zMul M.d (zMul (zAdd M.b M.b) (zMul x y))))
            (zMul M.d (zMul M.d (zSq y)))) :=
    zEq_trans (zMul_add M.d _ _) (zAdd_congr (zMul_add M.d _ _) (zEq_refl _))
  -- Expand term 1: d*(a*x^2) = (a*d)*x^2
  have ht1 : zEq (zMul M.d (zMul M.a (zSq x))) (zMul (zMul M.a M.d) (zSq x)) :=
    zEq_trans (zEq_symm (zMul_assoc M.d M.a (zSq x))) (zMul_congr_left (zMul_comm M.d M.a) (zSq x))
  -- Expand term 2: d*((b+b)*(x*y)) = (b*x)*(d*y) + (b*x)*(d*y)
  have hbxdy : zEq (zMul M.d (zMul M.b (zMul x y))) (zMul (zMul M.b x) (zMul M.d y)) :=
    zEq_trans (zMul_left_comm M.d M.b (zMul x y))
      (zEq_trans (zMul_congr (zEq_refl M.b) (zMul_left_comm M.d x y))
        (zEq_symm (zMul_assoc M.b x (zMul M.d y))))
  have ht2 : zEq (zMul M.d (zMul (zAdd M.b M.b) (zMul x y)))
      (zAdd (zMul (zMul M.b x) (zMul M.d y)) (zMul (zMul M.b x) (zMul M.d y))) :=
    zEq_trans (zMul_congr (zEq_refl M.d) (zAdd_mul M.b M.b (zMul x y)))
      (zEq_trans (zMul_add M.d _ _) (zAdd_congr hbxdy hbxdy))
  -- Expand term 3: d*(d*y^2) = (d*y)^2
  have ht3 : zEq (zMul M.d (zMul M.d (zSq y))) (zSq (zMul M.d y)) := by
    unfold zSq
    exact zEq_trans (zMul_congr (zEq_refl M.d) (zEq_symm (zMul_assoc M.d y y)))
      (zEq_trans (zEq_symm (zMul_assoc M.d (zMul M.d y) y))
        (zEq_trans (zMul_congr_left (zMul_left_comm M.d M.d y) y)
          (zEq_trans (zMul_assoc M.d (zMul M.d y) y)
            (zEq_trans (zMul_left_comm M.d (zMul M.d y) y)
              (zEq_refl (zMul (zMul M.d y) (zMul M.d y)))))))
  have hlhs : zEq (zMul M.d (quad2 M x y))
      (zAdd (zAdd (zMul (zMul M.a M.d) (zSq x))
                  (zAdd (zMul (zMul M.b x) (zMul M.d y)) (zMul (zMul M.b x) (zMul M.d y))))
            (zSq (zMul M.d y))) :=
    zEq_trans hl1 (zAdd_congr (zAdd_congr ht1 ht2) ht3)
  -- Expand RHS: ((a*d)*x^2 - b^2*x^2) + ((b*x)^2 + 2*(b*x)*(d*y) + (d*y)^2)
  have hsd : zEq (zMul (schurDet2 M) (zSq x))
      (zAdd (zMul (zMul M.a M.d) (zSq x)) (zNeg (zMul (zSq M.b) (zSq x)))) :=
    zEq_trans (zAdd_mul (zMul M.a M.d) (zNeg (zSq M.b)) (zSq x))
      (zAdd_congr (zEq_refl _) (zNeg_mul (zSq M.b) (zSq x)))
  have hbxsq : zEq (zSq (zMul M.b x)) (zMul (zSq M.b) (zSq x)) := by
    unfold zSq
    exact zEq_trans (zMul_assoc M.b x (zMul M.b x))
      (zEq_trans (zMul_congr (zEq_refl M.b) (zMul_left_comm x M.b x))
        (zEq_symm (zMul_assoc M.b M.b (zMul x x))))
  have hr1 : zEq (zAdd (zMul (schurDet2 M) (zSq x)) (zSq (zAdd (zMul M.b x) (zMul M.d y))))
      (zAdd (zAdd (zMul (zMul M.a M.d) (zSq x)) (zNeg (zMul (zSq M.b) (zSq x))))
            (zAdd (zAdd (zMul (zSq M.b) (zSq x))
                        (zAdd (zMul (zMul M.b x) (zMul M.d y)) (zMul (zMul M.b x) (zMul M.d y))))
                  (zSq (zMul M.d y)))) :=
    zAdd_congr hsd (zEq_trans (zSq_add (zMul M.b x) (zMul M.d y))
      (zAdd_congr (zAdd_congr hbxsq (zEq_refl _)) (zEq_refl _)))
  -- Cancel (-b^2 x^2) + b^2 x^2 = 0
  have hcancel : ∀ P Q R S : Z,
      zEq (zAdd (zAdd P (zNeg Q)) (zAdd (zAdd Q R) S)) (zAdd (zAdd P R) S) := by
    intro P Q R S
    have hstep1 := zAdd_assoc P (zNeg Q) (zAdd (zAdd Q R) S)
    have hstep2 : zEq (zAdd (zNeg Q) (zAdd (zAdd Q R) S)) (zAdd R S) :=
      zEq_trans (zEq_symm (zAdd_assoc (zNeg Q) (zAdd Q R) S))
        (zEq_trans (zAdd_congr (zEq_trans (zEq_symm (zAdd_assoc (zNeg Q) Q R))
          (zEq_trans (zAdd_congr (zEq_trans (zAdd_comm (zNeg Q) Q) (zAdd_neg_self Q)) (zEq_refl R))
            (zZero_add R))) (zEq_refl S)) (zEq_refl (zAdd R S)))
    exact zEq_trans hstep1 (zEq_trans (zAdd_congr (zEq_refl P) hstep2) (zEq_symm (zAdd_assoc P R S)))
  have hr2 := zEq_trans hr1
    (hcancel (zMul (zMul M.a M.d) (zSq x)) (zMul (zSq M.b) (zSq x))
             (zAdd (zMul (zMul M.b x) (zMul M.d y)) (zMul (zMul M.b x) (zMul M.d y)))
             (zSq (zMul M.d y)))
  exact zEq_trans hlhs (zEq_symm hr2)

/-- Exact evaluation of `quad2 M d (-b) = d * (a*d - b^2)`. -/
theorem quad2_at_schur_witness (M : Sym2Z) :
    zEq (quad2 M M.d (zNeg M.b)) (zMul M.d (schurDet2 M)) := by
  have ht1 : zEq (zMul M.a (zSq M.d)) (zMul M.d (zMul M.a M.d)) :=
    zEq_trans (zEq_symm (zMul_assoc M.a M.d M.d))
      (zEq_trans (zMul_comm (zMul M.a M.d) M.d) (zEq_refl _))
  have hnb : zEq (zMul M.d (zNeg M.b)) (zNeg (zMul M.d M.b)) := zMul_neg M.d M.b
  have hdb : zEq (zMul (zAdd M.b M.b) (zMul M.d (zNeg M.b)))
      (zAdd (zNeg (zMul M.d (zSq M.b))) (zNeg (zMul M.d (zSq M.b)))) := by
    have h1 : zEq (zMul M.b (zMul M.d (zNeg M.b))) (zNeg (zMul M.d (zSq M.b))) :=
      zEq_trans (zMul_congr (zEq_refl M.b) hnb)
        (zEq_trans (zMul_neg M.b (zMul M.d M.b))
          (zNeg_congr (zMul_left_comm M.b M.d M.b)))
    exact zEq_trans (zAdd_mul M.b M.b (zMul M.d (zNeg M.b))) (zAdd_congr h1 h1)
  have ht3 : zEq (zMul M.d (zSq (zNeg M.b))) (zMul M.d (zSq M.b)) :=
    zMul_congr (zEq_refl M.d)
      (zEq_trans (zNeg_mul M.b (zNeg M.b)) (zEq_trans (zNeg_congr (zMul_neg M.b M.b)) (zNeg_neg (zSq M.b))))
  have hq : zEq (quad2 M M.d (zNeg M.b))
      (zAdd (zAdd (zMul M.d (zMul M.a M.d))
                  (zAdd (zNeg (zMul M.d (zSq M.b))) (zNeg (zMul M.d (zSq M.b)))))
            (zMul M.d (zSq M.b))) :=
    zAdd_congr (zAdd_congr ht1 hdb) ht3
  have hstep : ∀ A B : Z, zEq (zAdd (zAdd A (zAdd (zNeg B) (zNeg B))) B) (zAdd A (zNeg B)) := by
    intro A B
    exact zEq_trans (zAdd_assoc A (zAdd (zNeg B) (zNeg B)) B)
      (zAdd_congr (zEq_refl A)
        (zEq_trans (zAdd_assoc (zNeg B) (zNeg B) B)
          (zEq_trans (zAdd_congr (zEq_refl (zNeg B)) (zEq_trans (zAdd_comm (zNeg B) B) (zAdd_neg_self B)))
            (zAdd_zero (zNeg B)))))
  have hq2 := zEq_trans hq (hstep (zMul M.d (zMul M.a M.d)) (zMul M.d (zSq M.b)))
  have hrhs : zEq (zMul M.d (schurDet2 M)) (zAdd (zMul M.d (zMul M.a M.d)) (zNeg (zMul M.d (zSq M.b)))) :=
    zEq_trans (zMul_add M.d (zMul M.a M.d) (zNeg (zSq M.b)))
      (zAdd_congr (zEq_refl _) (zMul_neg M.d (zSq M.b)))
  exact zEq_trans hq2 (zEq_symm hrhs)

/-- **THEOREM (`schur2_psd_iff`) — Universal Cleared-Denominator Schur PSD Equivalence:**
    For EVERY `M : Sym2Z` with `d > 0`, `M` is PSD (`∀ x y, 0 ≤ Q_M(x, y)`)
    IF AND ONLY IF its cleared Schur complement satisfies `0 ≤ a*d - b^2`. -/
theorem schur2_psd_iff (M : Sym2Z) (hd : zPos M.d) :
    (∀ x y : Z, zNonneg (quad2 M x y)) ↔ zNonneg (schurDet2 M) := by
  constructor
  · intro hpsd
    have hw : zNonneg (quad2 M M.d (zNeg M.b)) := hpsd M.d (zNeg M.b)
    have hmul : zNonneg (zMul M.d (schurDet2 M)) :=
      zLe_of_zEq_right (quad2_at_schur_witness M) hw
    exact zNonneg_of_pos_mul_nonneg hd hmul
  · intro hdet x y
    have hterm1 : zNonneg (zMul (schurDet2 M) (zSq x)) := zMul_nonneg hdet (zSq_nonneg x)
    have hterm2 : zNonneg (zSq (zAdd (zMul M.b x) (zMul M.d y))) := zSq_nonneg _
    have hsum : zNonneg (zAdd (zMul (schurDet2 M) (zSq x)) (zSq (zAdd (zMul M.b x) (zMul M.d y)))) :=
      zAdd_nonneg hterm1 hterm2
    have hdm : zNonneg (zMul M.d (quad2 M x y)) :=
      zLe_of_zEq_right (zEq_symm (schur2_congruence_exact M x y)) hsum
    exact zNonneg_of_pos_mul_nonneg hd hdm

/-- **THEOREM (`schur2_not_psd_of_neg_pivot`) — Negative Pivot Refutes PSD:**
    Whenever `d < 0`, the basis vector `(0, 1)` evaluates to `Q_M(0, 1) = d < 0`, so `M` is NOT PSD. -/
theorem schur2_not_psd_of_neg_pivot (M : Sym2Z) (hd : zLt M.d zZero) :
    ¬ (∀ x y : Z, zNonneg (quad2 M x y)) := by
  intro hpsd
  have h01 : zNonneg (quad2 M zZero zOne) := hpsd zZero zOne
  have heval : zEq (quad2 M zZero zOne) M.d := by
    unfold quad2 zSq
    have t1 : zEq (zMul M.a (zMul zZero zZero)) zZero :=
      zEq_trans (zMul_congr (zEq_refl _) (zMul_zero zZero)) (zMul_zero M.a)
    have t2 : zEq (zMul (zAdd M.b M.b) (zMul zZero zOne)) zZero :=
      zEq_trans (zMul_congr (zEq_refl _) (zZero_mul zOne)) (zMul_zero _)
    have t3 : zEq (zMul M.d (zMul zOne zOne)) M.d := zMul_one M.d
    exact zEq_trans (zAdd_congr (zAdd_congr t1 t2) t3)
      (zEq_trans (zAdd_congr (zAdd_zero zZero) (zEq_refl M.d)) (zZero_add M.d))
  exact zNot_lt_and_le hd (zLe_of_zEq_right heval h01)

/-- **THEOREM (`schur2_neg_witness_of_det_neg`) — Constructive Integer Rejection Witness:**
    Whenever `d > 0` and `a*d - b^2 < 0`, the explicit vector `(d, -b)` satisfies `Q_M(d, -b) < 0`. -/
theorem schur2_neg_witness_of_det_neg (M : Sym2Z) (hd : zPos M.d) (hneg : zLt (schurDet2 M) zZero) :
    zLt (quad2 M M.d (zNeg M.b)) zZero :=
  zLt_of_zEq_left (zEq_symm (quad2_at_schur_witness M)) (zPos_mul_neg_lt_zero hd hneg)

/-- **THEOREM (`schur2_range_inclusion_failure_witness`) — Universal Singular Range-Inclusion Obstruction:**
    When the pivot is singular (`d = 0`) and range-inclusion fails (`b ≠ 0`, i.e., `col(B) ⊄ col(D)`),
    the explicit integer vector `w = (2b, -(a+1))` evaluates to `Q_M(w) = -4 b^2 < 0`! -/
theorem schur2_range_inclusion_failure_witness (M : Sym2Z)
    (hd : zEq M.d zZero) (hb : ¬ zEq M.b zZero) :
    zLt (quad2 M (zAdd M.b M.b) (zNeg (zAdd M.a zOne))) zZero := by
  -- Set S := (2b)^2 > 0; then a*S + (2b)*(2b)*(-(a+1)) + 0 = a*S - (a*S + S) = -S < 0.
  have h2b_ne : ¬ zEq (zAdd M.b M.b) zZero := by
    intro h0
    unfold zEq zAdd zZero at h0
    rw [nat_add_zero, nat_zero_add] at h0
    have h2 : 2 * M.b.p = 2 * M.b.n := by
      rw [nat_two_mul, nat_two_mul]
      exact h0
    have heq : M.b.p = M.b.n := nat_eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h2
    have hb0 : zEq M.b zZero := by
      unfold zEq zZero
      rw [nat_add_zero, nat_zero_add]
      exact heq
    exact hb hb0
  have hSpos : zPos (zSq (zAdd M.b M.b)) := zSq_pos_of_ne_zero h2b_ne
  have hnegS : zLt (zNeg (zSq (zAdd M.b M.b))) zZero := zNeg_lt_zero_of_pos hSpos
  -- Now prove quad2 M (2b) (-(a+1)) = - S
  have hmid : zEq (zMul (zAdd M.b M.b) (zMul (zAdd M.b M.b) (zNeg (zAdd M.a zOne))))
                  (zAdd (zNeg (zMul M.a (zSq (zAdd M.b M.b)))) (zNeg (zSq (zAdd M.b M.b)))) := by
    have h1 := zEq_symm (zMul_assoc (zAdd M.b M.b) (zAdd M.b M.b) (zNeg (zAdd M.a zOne)))
    have h2 := zEq_trans h1 (zMul_neg (zSq (zAdd M.b M.b)) (zAdd M.a zOne))
    have h3 := zEq_trans h2 (zNeg_congr (zEq_trans (zMul_comm (zSq (zAdd M.b M.b)) (zAdd M.a zOne))
      (zEq_trans (zAdd_mul M.a zOne (zSq (zAdd M.b M.b)))
        (zAdd_congr (zEq_refl _) (zOne_mul _)))))
    -- zNeg (A + B) = zNeg A + zNeg B (rfl!)
    exact h3
  have hdterm : zEq (zMul M.d (zSq (zNeg (zAdd M.a zOne)))) zZero :=
    zEq_trans (zMul_congr_left hd _) (zZero_mul _)
  have hq : zEq (quad2 M (zAdd M.b M.b) (zNeg (zAdd M.a zOne))) (zNeg (zSq (zAdd M.b M.b))) := by
    unfold quad2
    have hstep1 := zAdd_congr (zAdd_congr (zEq_refl (zMul M.a (zSq (zAdd M.b M.b)))) hmid) hdterm
    have hstep2 := zEq_trans hstep1 (zAdd_zero _)
    have hstep3 := zEq_trans hstep2
      (zEq_symm (zAdd_assoc (zMul M.a (zSq (zAdd M.b M.b)))
                            (zNeg (zMul M.a (zSq (zAdd M.b M.b))))
                            (zNeg (zSq (zAdd M.b M.b)))))
    have hstep4 := zEq_trans hstep3
      (zEq_trans (zAdd_congr (zAdd_neg_self _) (zEq_refl _)) (zZero_add _))
    exact hstep4
  exact zLt_of_zEq_left (zEq_symm hq) hnegS

/-- **THEOREM (`schur2_singular_range_inclusion_iff`) — Singular Pivot PSD iff Range Inclusion (`b = 0 ∧ a ≥ 0`):**
    When `d = 0`, `M = [[a, b], [b, 0]]` is PSD IF AND ONLY IF `b = 0` (`col(B) ⊆ col(D)`) AND `a ≥ 0`. -/
theorem schur2_singular_range_inclusion_iff (M : Sym2Z) (hd : zEq M.d zZero) :
    (∀ x y : Z, zNonneg (quad2 M x y)) ↔ (zEq M.b zZero ∧ zNonneg M.a) := by
  constructor
  · intro hpsd
    have hb0 : zEq M.b zZero := by
      -- Prove b.p = b.n via total order on Nat (no Classical.choice!)
      match nat_lt_or_ge M.b.p M.b.n with
      | Or.inl hlt =>
        have hne : ¬ zEq M.b zZero := by
          intro h0
          unfold zEq zZero at h0
          rw [nat_add_zero, nat_zero_add] at h0
          rw [h0] at hlt
          exact nat_lt_irrefl M.b.n hlt
        have hw := schur2_range_inclusion_failure_witness M hd hne
        exact False.elim (zNot_lt_and_le hw (hpsd _ _))
      | Or.inr hge =>
        match nat_lt_or_ge M.b.n M.b.p with
        | Or.inl hlt2 =>
          have hne : ¬ zEq M.b zZero := by
            intro h0
            unfold zEq zZero at h0
            rw [nat_add_zero, nat_zero_add] at h0
            rw [h0] at hlt2
            exact nat_lt_irrefl M.b.n hlt2
          have hw := schur2_range_inclusion_failure_witness M hd hne
          exact False.elim (zNot_lt_and_le hw (hpsd _ _))
        | Or.inr hge2 =>
          unfold zEq zZero
          rw [nat_add_zero, nat_zero_add]
          exact nat_le_antisymm hge2 hge
    have ha : zNonneg M.a := by
      have h10 := hpsd zOne zZero
      have heval : zEq (quad2 M zOne zZero) M.a := by
        unfold quad2 zSq
        have t1 : zEq (zMul M.a (zMul zOne zOne)) M.a := zMul_one M.a
        have t2 : zEq (zMul (zAdd M.b M.b) (zMul zOne zZero)) zZero :=
          zEq_trans (zMul_congr (zEq_refl _) (zMul_zero zOne)) (zMul_zero _)
        have t3 : zEq (zMul M.d (zMul zZero zZero)) zZero :=
          zEq_trans (zMul_congr (zEq_refl _) (zMul_zero zZero)) (zMul_zero _)
        exact zEq_trans (zAdd_congr (zAdd_congr t1 t2) t3)
          (zEq_trans (zAdd_zero _) (zAdd_zero _))
      exact zLe_of_zEq_right heval h10
    exact ⟨hb0, ha⟩
  · intro ⟨hb0, ha⟩ x y
    have h2b0 : zEq (zAdd M.b M.b) zZero := zEq_trans (zAdd_congr hb0 hb0) (zAdd_zero zZero)
    have ht2 : zEq (zMul (zAdd M.b M.b) (zMul x y)) zZero :=
      zEq_trans (zMul_congr_left h2b0 _) (zZero_mul _)
    have ht3 : zEq (zMul M.d (zSq y)) zZero :=
      zEq_trans (zMul_congr_left hd _) (zZero_mul _)
    have hq : zEq (quad2 M x y) (zMul M.a (zSq x)) := by
      unfold quad2
      exact zEq_trans (zAdd_congr (zAdd_congr (zEq_refl _) ht2) ht3)
        (zEq_trans (zAdd_zero _) (zAdd_zero _))
    exact zLe_of_zEq_right (zEq_symm hq) (zMul_nonneg ha (zSq_nonneg x))

/-! ## 3. Exact Farkas Infeasibility Duality & Dual Floor Lower Bounds (Arbitrary `m × n`) -/

/-- **THEOREM (`farkas_infeasibility_exact`) — Universal `m × n` Exact-`Z` Farkas Certificate Soundness:**
    For ANY `m, n`, matrix `A`, RHS `b`, and ray `y ≥ 0` with `A^T y = 0` and `b^T y < 0`,
    NO primal vector `x : Nat → Z` can satisfy `∀ i < m, (A x)_i ≤ b_i`. -/
theorem farkas_infeasibility_exact (m n : Nat) (A : Nat → Nat → Z) (b y : Nat → Z)
    (hy_nonneg : ∀ i : Nat, i < m → zNonneg (y i))
    (hATy_zero : ∀ j : Nat, j < n → zEq (zSum m (fun i => zMul (y i) (A i j))) zZero)
    (hbTy_neg : zLt (zSum m (fun i => zMul (y i) (b i))) zZero) :
    ¬ ∃ x : Nat → Z, ∀ i : Nat, i < m → zLe (zSum n (fun j => zMul (A i j) (x j))) (b i) := by
  intro ⟨x, hx⟩
  -- Step 1: y^T (A x) ≤ y^T b
  have hle : zLe (zSum m (fun i => zMul (y i) (zSum n (fun j => zMul (A i j) (x j)))))
                 (zSum m (fun i => zMul (y i) (b i))) :=
    zSum_le_zSum _ _ m (fun i hi => zMul_le_mul_of_nonneg_left (hy_nonneg i hi) (hx i hi))
  -- Step 2: y^T (A x) = x^T (A^T y) = 0
  have heq1 : zEq (zSum m (fun i => zMul (y i) (zSum n (fun j => zMul (A i j) (x j)))))
                  (zSum m (fun i => zSum n (fun j => zMul (zMul (y i) (A i j)) (x j)))) :=
    zSum_congr _ _ m (fun i _ =>
      zEq_trans (zEq_symm (zSum_scale_left (y i) (fun j => zMul (A i j) (x j)) n))
        (zSum_congr _ _ n (fun j _ => zEq_symm (zMul_assoc (y i) (A i j) (x j)))))
  have heq2 : zEq (zSum m (fun i => zSum n (fun j => zMul (zMul (y i) (A i j)) (x j))))
                  (zSum n (fun j => zSum m (fun i => zMul (zMul (y i) (A i j)) (x j)))) :=
    zSum_swap (fun i j => zMul (zMul (y i) (A i j)) (x j)) m n
  have heq3 : zEq (zSum n (fun j => zSum m (fun i => zMul (zMul (y i) (A i j)) (x j))))
                  (zSum n (fun _ => zZero)) :=
    zSum_congr _ _ n (fun j hj =>
      zEq_trans (zSum_scale_right (fun i => zMul (y i) (A i j)) (x j) m)
        (zEq_trans (zMul_congr_left (hATy_zero j hj) (x j)) (zZero_mul (x j))))
  have hzero : zEq (zSum m (fun i => zMul (y i) (zSum n (fun j => zMul (A i j) (x j))))) zZero :=
    zEq_trans heq1 (zEq_trans heq2 (zEq_trans heq3 (zSum_zero n)))
  -- Step 3: 0 ≤ y^T b contradicts y^T b < 0!
  have h0le : zLe zZero (zSum m (fun i => zMul (y i) (b i))) := zLe_of_zEq_left hzero hle
  exact zNot_lt_and_le hbTy_neg h0le

/-- **THEOREM (`farkas_lp_weak_duality`) — Universal Exact-`Z` LP Weak Duality (`quotient-lp-bounds`/`mcproof`):**
    If `x ≥ 0`, `A x ≥ c`, `y ≥ 0`, `A^T y ≤ w`, then `c^T y ≤ w^T x`. -/
theorem farkas_lp_weak_duality (m n : Nat) (A : Nat → Nat → Z) (c w x y : Nat → Z)
    (hx_nonneg : ∀ j : Nat, j < n → zNonneg (x j))
    (hy_nonneg : ∀ i : Nat, i < m → zNonneg (y i))
    (hprimal : ∀ i : Nat, i < m → zLe (c i) (zSum n (fun j => zMul (A i j) (x j))))
    (hdual : ∀ j : Nat, j < n → zLe (zSum m (fun i => zMul (y i) (A i j))) (w j)) :
    zLe (zSum m (fun i => zMul (y i) (c i))) (zSum n (fun j => zMul (w j) (x j))) := by
  have h1 : zLe (zSum m (fun i => zMul (y i) (c i)))
                (zSum m (fun i => zMul (y i) (zSum n (fun j => zMul (A i j) (x j))))) :=
    zSum_le_zSum _ _ m (fun i hi => zMul_le_mul_of_nonneg_left (hy_nonneg i hi) (hprimal i hi))
  have heq : zEq (zSum m (fun i => zMul (y i) (zSum n (fun j => zMul (A i j) (x j)))))
                 (zSum n (fun j => zMul (x j) (zSum m (fun i => zMul (y i) (A i j))))) := by
    have ha := zSum_congr _ _ m (fun i _ =>
      zEq_trans (zEq_symm (zSum_scale_left (y i) (fun j => zMul (A i j) (x j)) n))
        (zSum_congr _ _ n (fun j _ => zEq_symm (zMul_assoc (y i) (A i j) (x j)))))
    have hb := zSum_swap (fun i j => zMul (zMul (y i) (A i j)) (x j)) m n
    have hc := zSum_congr _ _ n (fun j _ =>
      zEq_trans (zSum_scale_right (fun i => zMul (y i) (A i j)) (x j) m)
        (zMul_comm _ (x j)))
    exact zEq_trans ha (zEq_trans hb hc)
  have h2 : zLe (zSum n (fun j => zMul (x j) (zSum m (fun i => zMul (y i) (A i j)))))
                (zSum n (fun j => zMul (x j) (w j))) :=
    zSum_le_zSum _ _ n (fun j hj => zMul_le_mul_of_nonneg_left (hx_nonneg j hj) (hdual j hj))
  have hcomm : zEq (zSum n (fun j => zMul (x j) (w j))) (zSum n (fun j => zMul (w j) (x j))) :=
    zSum_congr _ _ n (fun j _ => zMul_comm (x j) (w j))
  exact zLe_trans (zLe_of_zEq_right heq h1) (zLe_of_zEq_right hcomm h2)

/-- `mcproof` dual floor exact admissibility & concrete witness `dualFloorNat 2 [(2,9),(1,8)] = 13`. -/
def dualFloorSum : List (Nat × Nat) → Nat
  | [] => 0
  | (c, w) :: rest => c * w + dualFloorSum rest

def dualFloorNat (scale : Nat) (pairs : List (Nat × Nat)) : Nat :=
  dualFloorSum pairs / scale

theorem mcproof_dual_floor_witness :
    dualFloorNat 2 [(2, 9), (1, 8)] = 13 ∧
    2 * 13 = dualFloorSum [(2, 9), (1, 8)] :=
  ⟨rfl, rfl⟩

/-- Exact `continuum` Wall-Breaker Farkas ray `3^53 - 2^84 = 40432553845953101497907 > 0`. -/
theorem farkas_wall_breaker_3_53_gt_2_84 :
    2 ^ 84 + 40432553845953101497907 = 3 ^ 53 ∧
    2 ^ 84 < 3 ^ 53 :=
  ⟨rfl, nat_lt_of_ble_succ_true (a := 2 ^ 84) (b := 3 ^ 53) rfl⟩

/-! ## 4. Exact Krein Inner Product Conservation & `BRIDGE_12` Non-Scalar Inertia Split -/

def gzSum : Nat → (Nat → GZ) → GZ
  | 0, _ => gzZero
  | k + 1, f => gzAdd (gzSum k f) (f k)

theorem gzSum_congr (f g : Nat → GZ) :
    ∀ k : Nat, (∀ i : Nat, i < k → gzEq (f i) (g i)) → gzEq (gzSum k f) (gzSum k g)
  | 0, _ => gzEq_refl gzZero
  | k + 1, h =>
    gzAdd_congr
      (gzSum_congr f g k (fun i hi => h i (nat_le_step hi)))
      (h k Nat.le.refl)

theorem gzSum_scale_left (c : GZ) (f : Nat → GZ) :
    ∀ k : Nat, gzEq (gzMul c (gzSum k f)) (gzSum k (fun i => gzMul c (f i)))
  | 0 => gzMul_zero c
  | k + 1 =>
    gzEq_trans (gzMul_add c (gzSum k f) (f k))
      (gzAdd_congr (gzSum_scale_left c f k) (gzEq_refl (gzMul c (f k))))

theorem gzSum_scale_right (f : Nat → GZ) (c : GZ) :
    ∀ k : Nat, gzEq (gzMul (gzSum k f) c) (gzSum k (fun i => gzMul (f i) c))
  | 0 => gzZero_mul c
  | k + 1 =>
    gzEq_trans (gzAdd_mul (gzSum k f) (f k) c)
      (gzAdd_congr (gzSum_scale_right f c k) (gzEq_refl (gzMul (f k) c)))

/-- Exact Krein inner product `⟨u, v⟩_η = Σ_{i,j} conj(u_i) * η_{ij} * v_j` over `GZ`. -/
def kreinInner (n : Nat) (eta : Nat → Nat → GZ) (u v : Nat → GZ) : GZ :=
  gzSum n (fun i => gzMul (gzConj (u i)) (gzSum n (fun j => gzMul (eta i j) (v j))))

theorem kreinInner_scale_left (n : Nat) (eta : Nat → Nat → GZ) (lam : GZ) (u v : Nat → GZ) :
    gzEq (kreinInner n eta (fun i => gzMul lam (u i)) v)
         (gzMul (gzConj lam) (kreinInner n eta u v)) := by
  unfold kreinInner
  have h1 : gzEq (gzSum n (fun i => gzMul (gzConj (gzMul lam (u i))) (gzSum n (fun j => gzMul (eta i j) (v j)))))
      (gzSum n (fun i => gzMul (gzConj lam) (gzMul (gzConj (u i)) (gzSum n (fun j => gzMul (eta i j) (v j)))))) :=
    gzSum_congr _ _ n (fun i _ =>
      gzEq_trans (gzMul_congr (gzConj_mul lam (u i)) (gzEq_refl _))
        (gzMul_assoc (gzConj lam) (gzConj (u i)) _))
  exact gzEq_trans h1 (gzEq_symm (gzSum_scale_left (gzConj lam) _ n))

theorem kreinInner_scale_right (n : Nat) (eta : Nat → Nat → GZ) (mu : GZ) (u v : Nat → GZ) :
    gzEq (kreinInner n eta u (fun j => gzMul mu (v j)))
         (gzMul mu (kreinInner n eta u v)) := by
  unfold kreinInner
  have h1 : gzEq (gzSum n (fun i => gzMul (gzConj (u i)) (gzSum n (fun j => gzMul (eta i j) (gzMul mu (v j))))))
      (gzSum n (fun i => gzMul mu (gzMul (gzConj (u i)) (gzSum n (fun j => gzMul (eta i j) (v j)))))) :=
    gzSum_congr _ _ n (fun i _ => by
      have hin : gzEq (gzSum n (fun j => gzMul (eta i j) (gzMul mu (v j))))
          (gzMul mu (gzSum n (fun j => gzMul (eta i j) (v j)))) :=
        gzEq_trans
          (gzSum_congr _ _ n (fun j _ =>
            gzEq_trans (gzEq_symm (gzMul_assoc (eta i j) mu (v j)))
              (gzEq_trans (gzMul_congr (gzMul_comm (eta i j) mu) (gzEq_refl (v j)))
                (gzMul_assoc mu (eta i j) (v j)))))
          (gzEq_symm (gzSum_scale_left mu (fun j => gzMul (eta i j) (v j)) n))
      exact gzEq_trans (gzMul_congr (gzEq_refl (gzConj (u i))) hin)
        (gzEq_trans (gzEq_symm (gzMul_assoc (gzConj (u i)) mu _))
          (gzEq_trans (gzMul_congr (gzMul_comm (gzConj (u i)) mu) (gzEq_refl _))
            (gzMul_assoc mu (gzConj (u i)) _))))
  exact gzEq_trans h1 (gzEq_symm (gzSum_scale_left mu _ n))

/-- **THEOREM (`krein_eigen_pairing_zero_exact`) — Exact Pseudo-Hermitian Krein Eigen-Pairing (`continuum`):**
    If `⟨H u, v⟩_η = ⟨u, H v⟩_η` (pseudo-Hermitian conservation), `⟨H u, v⟩_η = conj(λ) * ⟨u, v⟩_η`,
    and `⟨u, H v⟩_η = μ * ⟨u, v⟩_η`, then `(conj(λ) - μ) * ⟨u, v⟩_η = 0` over exact `GZ`! -/
theorem krein_eigen_pairing_zero_exact (lam mu ip : GZ)
    (hcons : gzEq (gzMul (gzConj lam) ip) (gzMul mu ip)) :
    gzEq (gzMul (gzSub (gzConj lam) mu) ip) gzZero := by
  have hsub_z : ∀ a b : Z, zEq a b → zEq (zSub a b) zZero := by
    intro a b hab
    exact zEq_trans (zSub_congr hab (zEq_refl b)) (zAdd_neg_self b)
  -- Expand (conj(lam) - mu) * ip = conj(lam)*ip - mu*ip componentwise
  have hre : zEq (gzMul (gzSub (gzConj lam) mu) ip).re (zSub (gzMul (gzConj lam) ip).re (gzMul mu ip).re) := by
    unfold gzMul gzSub gzAdd gzNeg gzConj zSub
    -- (a1 - b1)*c1 - (a2 - b2)*c2 = (a1*c1 - a2*c2) - (b1*c1 - b2*c2)
    have t1 : zEq (zMul (zAdd lam.re (zNeg mu.re)) ip.re) (zAdd (zMul lam.re ip.re) (zNeg (zMul mu.re ip.re))) :=
      zEq_trans (zAdd_mul lam.re (zNeg mu.re) ip.re) (zAdd_congr (zEq_refl _) (zNeg_mul mu.re ip.re))
    have hneg_add : ∀ a b : Z, zEq (zNeg (zAdd a b)) (zAdd (zNeg a) (zNeg b)) := fun _ _ => rfl
    have t2 : zEq (zNeg (zMul (zAdd (zNeg lam.im) (zNeg mu.im)) ip.im))
                  (zAdd (zNeg (zMul (zNeg lam.im) ip.im)) (zMul mu.im ip.im)) := by
      have h1 := zAdd_mul (zNeg lam.im) (zNeg mu.im) ip.im
      have h2 := zAdd_congr (zEq_refl (zMul (zNeg lam.im) ip.im)) (zNeg_mul mu.im ip.im)
      have h3 := zNeg_congr (zEq_trans h1 h2)
      exact zEq_trans h3
        (zEq_trans (hneg_add (zMul (zNeg lam.im) ip.im) (zNeg (zMul mu.im ip.im)))
          (zAdd_congr (zEq_refl _) (zNeg_neg (zMul mu.im ip.im))))
    have hl := zAdd_congr t1 t2
    have hr : zEq (zAdd (zAdd (zMul lam.re ip.re) (zNeg (zMul (zNeg lam.im) ip.im)))
                        (zNeg (zAdd (zMul mu.re ip.re) (zNeg (zMul mu.im ip.im)))))
                  (zAdd (zAdd (zMul lam.re ip.re) (zNeg (zMul (zNeg lam.im) ip.im)))
                        (zAdd (zNeg (zMul mu.re ip.re)) (zMul mu.im ip.im))) :=
      zAdd_congr (zEq_refl _)
        (zEq_trans (hneg_add (zMul mu.re ip.re) (zNeg (zMul mu.im ip.im)))
          (zAdd_congr (zEq_refl _) (zNeg_neg (zMul mu.im ip.im))))
    -- Swap middle two terms: (A + B) + (C + D) = (A + C) + (B + D)
    have hswap : ∀ A B C D : Z, zEq (zAdd (zAdd A B) (zAdd C D)) (zAdd (zAdd A C) (zAdd B D)) := by
      intro A B C D
      exact zEq_trans (zAdd_assoc A B (zAdd C D))
        (zEq_trans (zAdd_congr (zEq_refl A)
          (zEq_trans (zEq_symm (zAdd_assoc B C D))
            (zEq_trans (zAdd_congr (zAdd_comm B C) (zEq_refl D)) (zAdd_assoc C B D))))
          (zEq_symm (zAdd_assoc A C (zAdd B D))))
    exact zEq_trans hl (zEq_trans (hswap _ _ _ _) (zEq_symm hr))
  have him : zEq (gzMul (gzSub (gzConj lam) mu) ip).im (zSub (gzMul (gzConj lam) ip).im (gzMul mu ip).im) := by
    unfold gzMul gzSub gzAdd gzNeg gzConj zSub
    have t1 : zEq (zMul (zAdd lam.re (zNeg mu.re)) ip.im) (zAdd (zMul lam.re ip.im) (zNeg (zMul mu.re ip.im))) :=
      zEq_trans (zAdd_mul lam.re (zNeg mu.re) ip.im) (zAdd_congr (zEq_refl _) (zNeg_mul mu.re ip.im))
    have t2 : zEq (zMul (zAdd (zNeg lam.im) (zNeg mu.im)) ip.re)
                  (zAdd (zMul (zNeg lam.im) ip.re) (zNeg (zMul mu.im ip.re))) :=
      zEq_trans (zAdd_mul (zNeg lam.im) (zNeg mu.im) ip.re) (zAdd_congr (zEq_refl _) (zNeg_mul mu.im ip.re))
    have hl := zAdd_congr t1 t2
    have hswap : ∀ A B C D : Z, zEq (zAdd (zAdd A B) (zAdd C D)) (zAdd (zAdd A C) (zAdd B D)) := by
      intro A B C D
      exact zEq_trans (zAdd_assoc A B (zAdd C D))
        (zEq_trans (zAdd_congr (zEq_refl A)
          (zEq_trans (zEq_symm (zAdd_assoc B C D))
            (zEq_trans (zAdd_congr (zAdd_comm B C) (zEq_refl D)) (zAdd_assoc C B D))))
          (zEq_symm (zAdd_assoc A C (zAdd B D))))
    exact zEq_trans hl (hswap _ _ _ _)
  exact ⟨zEq_trans hre (hsub_z _ _ hcons.1), zEq_trans him (hsub_z _ _ hcons.2)⟩

/-- **THEOREM (`krein_broken_pt_null_norm_exact`) — Broken-PT Non-Real Eigenvalue Forces Null Krein Norm:**
    For a real Krein self-pairing `ip = ⟨v, v⟩_η` (`ip.im = 0`) and non-real eigenvalue `lam`
    (`lam.im ≠ 0`), pseudo-Hermitian conservation `conj(lam) * ip = lam * ip` forces `ip = 0`! -/
theorem krein_broken_pt_null_norm_exact (lam ip : GZ)
    (hreal : zEq ip.im zZero)
    (hnonreal : ¬ zEq lam.im zZero)
    (hcons : gzEq (gzMul (gzConj lam) ip) (gzMul lam ip)) :
    gzEq ip gzZero := by
  have hzero := krein_eigen_pairing_zero_exact lam lam ip hcons
  -- Imaginary part of (conj(lam) - lam) * ip = (-2 * lam.im) * ip.re + 0 = 0
  have him_zero : zEq (zMul (zAdd (zNeg lam.im) (zNeg lam.im)) ip.re) zZero := by
    have h1 := hzero.2
    -- h1 : ((lam.re + (-lam.re))*ip.im + ((-lam.im) + (-lam.im))*ip.re) = 0
    have hre0 : zEq (zAdd lam.re (zNeg lam.re)) zZero := zAdd_neg_self lam.re
    have ht1 : zEq (zMul (zAdd lam.re (zNeg lam.re)) ip.im) zZero :=
      zEq_trans (zMul_congr_left hre0 ip.im) (zZero_mul ip.im)
    have hsum := zEq_trans (zEq_symm (zZero_add _))
      (zEq_trans (zAdd_congr (zEq_symm ht1) (zEq_refl _)) h1)
    exact hsum
  -- Prove ip.re = 0 from (-2 * lam.im) * ip.re = 0 and lam.im ≠ 0
  have hre_zero : zEq ip.re zZero := by
    have h2l_ne : ¬ zEq (zAdd (zNeg lam.im) (zNeg lam.im)) zZero := by
      intro h0
      unfold zEq zAdd zNeg zZero at h0
      rw [nat_add_zero, nat_zero_add] at h0
      have h2 : 2 * lam.im.n = 2 * lam.im.p := by
        rw [nat_two_mul, nat_two_mul]
        exact h0
      have heq : lam.im.n = lam.im.p := nat_eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h2
      have hli0 : zEq lam.im zZero := by
        unfold zEq zZero
        rw [nat_add_zero, nat_zero_add]
        exact Eq.symm heq
      exact hnonreal hli0
    -- If ip.re ≠ 0 then ((-2*lam.im)*ip.re)^2 = (-2*lam.im)^2 * ip.re^2 > 0, contradicting 0!
    match nat_lt_or_ge ip.re.p ip.re.n with
    | Or.inl hlt =>
      have hipne : ¬ zEq ip.re zZero := by
        intro h0; unfold zEq zZero at h0; rw [nat_add_zero, nat_zero_add] at h0; rw [h0] at hlt; exact nat_lt_irrefl _ hlt
      have hpos := zPos_mul_pos (zSq_pos_of_ne_zero h2l_ne) (zSq_pos_of_ne_zero hipne)
      have hsq : zEq (zSq (zMul (zAdd (zNeg lam.im) (zNeg lam.im)) ip.re))
                     (zMul (zSq (zAdd (zNeg lam.im) (zNeg lam.im))) (zSq ip.re)) := by
        unfold zSq
        exact zEq_trans (zMul_assoc _ _ _)
          (zEq_trans (zMul_congr (zEq_refl _) (zMul_left_comm _ _ _)) (zEq_symm (zMul_assoc _ _ _)))
      have hsq0 : zEq (zSq (zMul (zAdd (zNeg lam.im) (zNeg lam.im)) ip.re)) zZero :=
        zEq_trans (zMul_congr him_zero him_zero) (zMul_zero zZero)
      have h0pos : zPos zZero := zLt_of_zEq_right (zEq_trans (zEq_symm hsq) hsq0) hpos
      exact False.elim (nat_lt_irrefl 0 ((zPos_iff zZero).mp h0pos))
    | Or.inr hge =>
      match nat_lt_or_ge ip.re.n ip.re.p with
      | Or.inl hlt2 =>
        have hipne : ¬ zEq ip.re zZero := by
          intro h0; unfold zEq zZero at h0; rw [nat_add_zero, nat_zero_add] at h0; rw [h0] at hlt2; exact nat_lt_irrefl _ hlt2
        have hpos := zPos_mul_pos (zSq_pos_of_ne_zero h2l_ne) (zSq_pos_of_ne_zero hipne)
        have hsq : zEq (zSq (zMul (zAdd (zNeg lam.im) (zNeg lam.im)) ip.re))
                       (zMul (zSq (zAdd (zNeg lam.im) (zNeg lam.im))) (zSq ip.re)) := by
          unfold zSq
          exact zEq_trans (zMul_assoc _ _ _)
            (zEq_trans (zMul_congr (zEq_refl _) (zMul_left_comm _ _ _)) (zEq_symm (zMul_assoc _ _ _)))
        have hsq0 : zEq (zSq (zMul (zAdd (zNeg lam.im) (zNeg lam.im)) ip.re)) zZero :=
          zEq_trans (zMul_congr him_zero him_zero) (zMul_zero zZero)
        have h0pos : zPos zZero := zLt_of_zEq_right (zEq_trans (zEq_symm hsq) hsq0) hpos
        exact False.elim (nat_lt_irrefl 0 ((zPos_iff zZero).mp h0pos))
      | Or.inr hge2 =>
        unfold zEq zZero
        rw [nat_add_zero, nat_zero_add]
        exact nat_le_antisymm hge2 hge
  exact ⟨hre_zero, hreal⟩

/-- Exact `3 × 3` diagonal integer matrix representing Krein defect `25*(G - A^T G A)`. -/
structure Diag3Z where
  d0 : Z
  d1 : Z
  d2 : Z

def quadDiag3 (D : Diag3Z) (x0 x1 x2 : Z) : Z :=
  zAdd (zAdd (zMul D.d0 (zSq x0)) (zMul D.d1 (zSq x1))) (zMul D.d2 (zSq x2))

def isNegBoolZ (a : Z) : Bool := Nat.ble (a.p + 1) a.n

def countNeg3 (D : Diag3Z) : Nat :=
  (Bool.casesOn (isNegBoolZ D.d0) 0 1) +
  (Bool.casesOn (isNegBoolZ D.d1) 0 1) +
  (Bool.casesOn (isNegBoolZ D.d2) 0 1)

/-- Concrete `BRIDGE_12` (`holosphere` / `silisense`) Krein defects scaled by `25`:
    `U = cyclic shift`, `L = diag(3/5, 6/5, 3/5)`. -/
def bridge12ScalarUL : Diag3Z := ⟨zOfNat 16, zNegNat 11, zOfNat 16⟩
def bridge12ScalarLU : Diag3Z := ⟨zOfNat 16, zOfNat 16, zNegNat 11⟩
def bridge12NonScalarUL : Diag3Z := ⟨zOfNat 66, zNegNat 83, zOfNat 16⟩
def bridge12NonScalarLU : Diag3Z := ⟨zOfNat 66, zNegNat 2, zNegNat 11⟩

/-- **THEOREM (`bridge12_nonscalar_krein_order_split`) — Exact Scalar Blindness vs Non-Scalar Split:**
    1. Scalar `G = I_3` gives `n_-(UL) = 1 = n_-(LU)` (strictly blind to operator order!),
    2. Non-scalar `G_3 = diag(3, 1, 1)` gives `n_-(UL) = 1 ≠ 2 = n_-(LU)`,
    3. `UL` is strictly negative on `e_1` (`-83 < 0`) and PSD on `span(e_0, e_2)`,
       whereas `LU` is strictly negative on BOTH `e_1` (`-2 < 0`) and `e_2` (`-11 < 0`)! -/
theorem bridge12_nonscalar_krein_order_split :
    countNeg3 bridge12ScalarUL = 1 ∧
    countNeg3 bridge12ScalarLU = 1 ∧
    countNeg3 bridge12NonScalarUL = 1 ∧
    countNeg3 bridge12NonScalarLU = 2 ∧
    countNeg3 bridge12NonScalarUL ≠ countNeg3 bridge12NonScalarLU ∧
    zLt (quadDiag3 bridge12NonScalarUL zZero zOne zZero) zZero ∧
    zLt (quadDiag3 bridge12NonScalarLU zZero zOne zZero) zZero ∧
    zLt (quadDiag3 bridge12NonScalarLU zZero zZero zOne) zZero ∧
    (∀ x0 x2 : Z, zNonneg (quadDiag3 bridge12NonScalarUL x0 zZero x2)) := by
  refine ⟨rfl, rfl, rfl, rfl, nat_ne_of_beq_false (a := 1) (b := 2) rfl, ?_, ?_, ?_, ?_⟩
  · exact nat_lt_of_ble_succ_true (a := 0) (b := 83) rfl
  · exact nat_lt_of_ble_succ_true (a := 0) (b := 2) rfl
  · exact nat_lt_of_ble_succ_true (a := 0) (b := 11) rfl
  · intro x0 x2
    have h0 : zNonneg (zMul (zOfNat 66) (zSq x0)) :=
      zMul_nonneg ((zNonneg_iff _).mpr (nat_zero_le 66)) (zSq_nonneg x0)
    have h1 : zNonneg (zMul (zNegNat 83) (zSq zZero)) :=
      zLe_of_zEq_right (zEq_symm (zMul_zero (zNegNat 83))) (zLe_refl zZero)
    have h2 : zNonneg (zMul (zOfNat 16) (zSq x2)) :=
      zMul_nonneg ((zNonneg_iff _).mpr (nat_zero_le 16)) (zSq_nonneg x2)
    exact zAdd_nonneg (zAdd_nonneg h0 h1) h2

/-- **THEOREM (`kreinInner_eigen_pairing_zero`) — Matrix-Level `kreinInner` Eigen-Pairing Law:**
    Connects the concrete `n`-dimensional sesquilinear form `kreinInner n eta u v` directly to
    `krein_eigen_pairing_zero_exact`: if `⟨λu, v⟩_η = ⟨u, μv⟩_η`, then `(conj(λ) - μ) * ⟨u, v⟩_η = 0`. -/
theorem kreinInner_eigen_pairing_zero (n : Nat) (eta : Nat → Nat → GZ) (lam mu : GZ) (u v : Nat → GZ)
    (hcons : gzEq (kreinInner n eta (fun i => gzMul lam (u i)) v)
                  (kreinInner n eta u (fun j => gzMul mu (v j)))) :
    gzEq (gzMul (gzSub (gzConj lam) mu) (kreinInner n eta u v)) gzZero :=
  krein_eigen_pairing_zero_exact lam mu (kreinInner n eta u v)
    (gzEq_trans (gzEq_symm (kreinInner_scale_left n eta lam u v))
      (gzEq_trans hcons (kreinInner_scale_right n eta mu u v)))

/-- **THEOREM (`krein_neg_subspace_blocks_psd_congruence`) — Sylvester Congruence Obstruction:**
    For ANY `2 × 2` symmetric operators `M, P` connected by a quadratic-form pullback/congruence
    `Q_M(u, v) = Q_P(f1 u v, f2 u v)` (in particular any linear congruence `M = C^T P C` or `P = M`),
    a negative witness `Q_M(x, y) < 0` refutes PSD of `P`! -/
theorem krein_neg_subspace_blocks_psd_congruence (M P : Sym2Z) (f1 f2 : Z → Z → Z)
    (hcong : ∀ u v : Z, zEq (quad2 M u v) (quad2 P (f1 u v) (f2 u v)))
    (x y : Z) (hneg : zLt (quad2 M x y) zZero) :
    ¬ (∀ u v : Z, zNonneg (quad2 P u v)) := by
  intro hpsd
  have hge : zNonneg (quad2 M x y) := zLe_of_zEq_right (zEq_symm (hcong x y)) (hpsd (f1 x y) (f2 x y))
  exact zNot_lt_and_le hneg hge

/-- **THEOREM (`c3_obstruction_game_master`) — Unified Schur / Farkas / Krein Certificate Duality:**
    For EVERY symmetric `2 × 2` operator `M` with `0 < M.d`:
      (1) Primal PSD (`∀ x y, 0 ≤ Q_M(x, y)`) ↔ Cleared Schur PSD (`0 ≤ a*d - b^2`).
      (2) Primal PSD and ANY negative witness `Q_M(w_1, w_2) < 0` are mutually exclusive (including under congruence).
      (3) Whenever `a*d - b^2 < 0`, the explicit vector `w = (d, -b)` is SIMULTANEOUSLY:
          - a Schur complement failure witness (`Q_M(w) < 0`),
          - a non-vacuous `2 × 1` (`m = 2, n = 1`) Farkas infeasibility certificate via `farkas_infeasibility_exact`
            with `A = [[1], [-1]]`, `b = [Q_M(w), 0]`, `y = [1, 1]` refuting `∃ x_0, x_0 ≤ Q_M(w) ∧ -x_0 ≤ 0`, AND
          - a Krein negative-inertia witness blocking PSD congruence (`∀ P f1 f2, M ~ P → ¬ PSD P`). -/
theorem c3_obstruction_game_master (M : Sym2Z) (hd : zPos M.d) :
    ((∀ x y : Z, zNonneg (quad2 M x y)) ↔ zNonneg (schurDet2 M)) ∧
    (∀ P : Sym2Z, ∀ f1 f2 : Z → Z → Z,
      (∀ u v : Z, zEq (quad2 M u v) (quad2 P (f1 u v) (f2 u v))) →
      ∀ x y : Z, zLt (quad2 M x y) zZero → ¬ (∀ u v : Z, zNonneg (quad2 P u v))) ∧
    (zLt (schurDet2 M) zZero →
      zLt (quad2 M M.d (zNeg M.b)) zZero ∧
      (¬ ∃ x : Nat → Z, ∀ i : Nat, i < 2 →
        zLe (zSum 1 (fun j => zMul (if Nat.beq i 0 then zOne else zNeg zOne) (x j)))
            (if Nat.beq i 0 then quad2 M M.d (zNeg M.b) else zZero)) ∧
      ¬ (∀ u v : Z, zNonneg (quad2 M u v))) := by
  refine ⟨schur2_psd_iff M hd, ?_, ?_⟩
  · intro P f1 f2 hcong x y hneg
    exact krein_neg_subspace_blocks_psd_congruence M P f1 f2 hcong x y hneg
  · intro hdet
    have hw : zLt (quad2 M M.d (zNeg M.b)) zZero := schur2_neg_witness_of_det_neg M hd hdet
    have hfarkas : ¬ ∃ x : Nat → Z, ∀ i : Nat, i < 2 →
        zLe (zSum 1 (fun j => zMul (if Nat.beq i 0 then zOne else zNeg zOne) (x j)))
            (if Nat.beq i 0 then quad2 M M.d (zNeg M.b) else zZero) := by
      apply farkas_infeasibility_exact 2 1
        (fun i _ => if Nat.beq i 0 then zOne else zNeg zOne)
        (fun i => if Nat.beq i 0 then quad2 M M.d (zNeg M.b) else zZero)
        (fun _ => zOne)
      · intro _ _; exact zOfNat_nonneg 1
      · intro _ _
        -- zSum 2 = (0 + 1*1) + 1*(-1) = 1 + (-1) = 0
        exact zEq_trans
          (zAdd_congr (zEq_trans (zZero_add _) (zOne_mul zOne)) (zOne_mul (zNeg zOne)))
          (zAdd_neg_self zOne)
      · -- zSum 2 = (0 + 1*Q_M(w)) + 1*0 = Q_M(w) < 0
        have heq : zEq (zSum 2 (fun i => zMul zOne (if Nat.beq i 0 then quad2 M M.d (zNeg M.b) else zZero)))
                       (quad2 M M.d (zNeg M.b)) :=
          zEq_trans
            (zAdd_congr (zEq_trans (zZero_add _) (zOne_mul _)) (zMul_zero zOne))
            (zAdd_zero _)
        exact zLt_of_zEq_left (zEq_symm heq) hw
    exact ⟨hw, hfarkas,
      krein_neg_subspace_blocks_psd_congruence M M (fun u _ => u) (fun _ v => v)
        (fun _ _ => zEq_refl _) M.d (zNeg M.b) hw⟩

/-- **THEOREM (`c3_anti_goodhart_holdout_bound`) — Exact Division-Free Anti-Goodhart Bound (`loom`):**
    For `M = 10` hypotheses, failure rate `ε = 1/10`, confidence `δ = 1/100`, `k_h = 70` holdouts:
    `M * δ_den * (10 - 1)^70 < δ_num * 10^70`, proved via `2 * 9^7 < 10^7` -> `1000 < 1024 = 2^10`! -/
theorem c3_anti_goodhart_holdout_bound :
    1000 * (9 ^ 7) ^ 10 < (10 ^ 7) ^ 10 ∧
    (9 ^ 7) ^ 10 = 9 ^ 70 ∧
    (10 ^ 7) ^ 10 = 10 ^ 70 := by
  have hbase : 2 * 9 ^ 7 < 10 ^ 7 :=
    nat_lt_of_ble_succ_true (a := 2 * 9 ^ 7) (b := 10 ^ 7) rfl
  have hpow : (2 * 9 ^ 7) ^ 10 < (10 ^ 7) ^ 10 :=
    nat_pow_lt_pow_left hbase 10 (Nat.zero_lt_succ 9)
  have mul_pow : ∀ (x y n : Nat), (x * y) ^ n = x ^ n * y ^ n := by
    intro x y n
    induction n with
    | zero => rfl
    | succ k ih =>
      change (x * y) ^ k * (x * y) = (x ^ k * x) * (y ^ k * y)
      rw [ih, nat_mul_assoc, nat_mul_left_comm (y ^ k) x y, ← nat_mul_assoc]
  rw [mul_pow] at hpow
  have h1000 : 1000 ≤ 2 ^ 10 := nat_le_of_ble_true (a := 1000) (b := 2 ^ 10) rfl
  have hle : 1000 * (9 ^ 7) ^ 10 ≤ 2 ^ 10 * (9 ^ 7) ^ 10 :=
    nat_mul_le_mul_right h1000 ((9 ^ 7) ^ 10)
  exact ⟨nat_lt_of_le_of_lt hle hpow, Eq.symm (nat_pow_mul 9 7 10), Eq.symm (nat_pow_mul 10 7 10)⟩

/-- Exact `2 × 2` integer matrix for `transverse-interp` `GL(2)` dual bilinear readout invariance. -/
structure Mat2Z where
  m00 : Z
  m01 : Z
  m10 : Z
  m11 : Z

def mat2Mul (A B : Mat2Z) : Mat2Z :=
  ⟨zAdd (zMul A.m00 B.m00) (zMul A.m01 B.m10),
   zAdd (zMul A.m00 B.m01) (zMul A.m01 B.m11),
   zAdd (zMul A.m10 B.m00) (zMul A.m11 B.m10),
   zAdd (zMul A.m10 B.m01) (zMul A.m11 B.m11)⟩

def mat2Trans (A : Mat2Z) : Mat2Z := ⟨A.m00, A.m10, A.m01, A.m11⟩
def mat2Adj (A : Mat2Z) : Mat2Z := ⟨A.m11, zNeg A.m01, zNeg A.m10, A.m00⟩
def mat2Det (A : Mat2Z) : Z := zSub (zMul A.m00 A.m11) (zMul A.m01 A.m10)
def mat2Scale (s : Z) (A : Mat2Z) : Mat2Z := ⟨zMul s A.m00, zMul s A.m01, zMul s A.m10, zMul s A.m11⟩
def mat2Eq (A B : Mat2Z) : Prop :=
  zEq A.m00 B.m00 ∧ zEq A.m01 B.m01 ∧ zEq A.m10 B.m10 ∧ zEq A.m11 B.m11

/-- **THEOREM (`transverse_gl2_adjugate_identity`) — Cleared `GL(2)` Adjugate Cancellation (`transverse-interp`):**
    For EVERY `2 × 2` integer matrix `A`, `A * adj(A) = det(A) * I_2`. -/
theorem transverse_gl2_adjugate_identity (A : Mat2Z) :
    mat2Eq (mat2Mul A (mat2Adj A))
           ⟨mat2Det A, zZero, zZero, mat2Det A⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zAdd_congr (zEq_refl _) (zMul_neg A.m01 A.m10)
  · exact zEq_trans
      (zAdd_congr (zMul_neg A.m00 A.m01) (zMul_comm A.m01 A.m00))
      (zEq_trans (zAdd_comm _ _) (zAdd_neg_self (zMul A.m00 A.m01)))
  · exact zEq_trans
      (zAdd_congr (zEq_refl _) (zEq_trans (zMul_neg A.m11 A.m10) (zNeg_congr (zMul_comm A.m11 A.m10))))
      (zAdd_neg_self (zMul A.m10 A.m11))
  · exact zEq_trans
      (zAdd_comm _ _)
      (zAdd_congr (zMul_comm A.m11 A.m00)
        (zEq_trans (zMul_neg A.m10 A.m01) (zNeg_congr (zMul_comm A.m10 A.m01))))

theorem mat2Mul_congr {A A' B B' : Mat2Z} (hA : mat2Eq A A') (hB : mat2Eq B B') :
    mat2Eq (mat2Mul A B) (mat2Mul A' B') :=
  ⟨zAdd_congr (zMul_congr hA.1 hB.1) (zMul_congr hA.2.1 hB.2.2.1),
   zAdd_congr (zMul_congr hA.1 hB.2.1) (zMul_congr hA.2.1 hB.2.2.2),
   zAdd_congr (zMul_congr hA.2.2.1 hB.1) (zMul_congr hA.2.2.2 hB.2.2.1),
   zAdd_congr (zMul_congr hA.2.2.1 hB.2.1) (zMul_congr hA.2.2.2 hB.2.2.2)⟩

private theorem mat2_dot_assoc (a b c d e f g h : Z) :
    zEq (zAdd (zMul (zAdd (zMul a c) (zMul b e)) g) (zMul (zAdd (zMul a d) (zMul b f)) h))
        (zAdd (zMul a (zAdd (zMul c g) (zMul d h))) (zMul b (zAdd (zMul e g) (zMul f h)))) := by
  have h1 := zAdd_congr (zAdd_mul (zMul a c) (zMul b e) g) (zAdd_mul (zMul a d) (zMul b f) h)
  have h2 := zAdd_congr (zAdd_congr (zMul_assoc a c g) (zMul_assoc b e g))
                        (zAdd_congr (zMul_assoc a d h) (zMul_assoc b f h))
  have hswap : ∀ P Q R S : Z, zEq (zAdd (zAdd P Q) (zAdd R S)) (zAdd (zAdd P R) (zAdd Q S)) := by
    intro P Q R S
    exact zEq_trans (zAdd_assoc P Q (zAdd R S))
      (zEq_trans (zAdd_congr (zEq_refl P)
        (zEq_trans (zEq_symm (zAdd_assoc Q R S))
          (zEq_trans (zAdd_congr (zAdd_comm Q R) (zEq_refl S)) (zAdd_assoc R Q S))))
        (zEq_symm (zAdd_assoc P R (zAdd Q S))))
  have h3 := zEq_trans (zEq_trans h1 h2) (hswap _ _ _ _)
  exact zEq_trans h3 (zAdd_congr (zEq_symm (zMul_add a (zMul c g) (zMul d h)))
                                 (zEq_symm (zMul_add b (zMul e g) (zMul f h))))

theorem mat2Mul_assoc (A B C : Mat2Z) :
    mat2Eq (mat2Mul (mat2Mul A B) C) (mat2Mul A (mat2Mul B C)) :=
  ⟨mat2_dot_assoc A.m00 A.m01 B.m00 B.m01 B.m10 B.m11 C.m00 C.m10,
   mat2_dot_assoc A.m00 A.m01 B.m00 B.m01 B.m10 B.m11 C.m01 C.m11,
   mat2_dot_assoc A.m10 A.m11 B.m00 B.m01 B.m10 B.m11 C.m00 C.m10,
   mat2_dot_assoc A.m10 A.m11 B.m00 B.m01 B.m10 B.m11 C.m01 C.m11⟩

theorem mat2Trans_mul (A B : Mat2Z) :
    mat2Eq (mat2Trans (mat2Mul A B)) (mat2Mul (mat2Trans B) (mat2Trans A)) :=
  ⟨zAdd_congr (zMul_comm A.m00 B.m00) (zMul_comm A.m01 B.m10),
   zAdd_congr (zMul_comm A.m10 B.m00) (zMul_comm A.m11 B.m10),
   zAdd_congr (zMul_comm A.m00 B.m01) (zMul_comm A.m01 B.m11),
   zAdd_congr (zMul_comm A.m10 B.m01) (zMul_comm A.m11 B.m11)⟩

theorem mat2Mul_diagScale_left (s : Z) (A : Mat2Z) :
    mat2Eq (mat2Mul ⟨s, zZero, zZero, s⟩ A) (mat2Scale s A) :=
  ⟨zEq_trans (zAdd_congr (zEq_refl _) (zZero_mul _)) (zAdd_zero _),
   zEq_trans (zAdd_congr (zEq_refl _) (zZero_mul _)) (zAdd_zero _),
   zEq_trans (zAdd_congr (zZero_mul _) (zEq_refl _)) (zZero_add _),
   zEq_trans (zAdd_congr (zZero_mul _) (zEq_refl _)) (zZero_add _)⟩

theorem mat2Mul_scale_right (s : Z) (A B : Mat2Z) :
    mat2Eq (mat2Mul A (mat2Scale s B)) (mat2Scale s (mat2Mul A B)) :=
  ⟨zEq_trans (zAdd_congr (zMul_left_comm A.m00 s B.m00) (zMul_left_comm A.m01 s B.m10)) (zEq_symm (zMul_add s _ _)),
   zEq_trans (zAdd_congr (zMul_left_comm A.m00 s B.m01) (zMul_left_comm A.m01 s B.m11)) (zEq_symm (zMul_add s _ _)),
   zEq_trans (zAdd_congr (zMul_left_comm A.m10 s B.m00) (zMul_left_comm A.m11 s B.m10)) (zEq_symm (zMul_add s _ _)),
   zEq_trans (zAdd_congr (zMul_left_comm A.m10 s B.m01) (zMul_left_comm A.m11 s B.m11)) (zEq_symm (zMul_add s _ _))⟩

theorem mat2Eq_trans {A B C : Mat2Z} (h1 : mat2Eq A B) (h2 : mat2Eq B C) : mat2Eq A C :=
  ⟨zEq_trans h1.1 h2.1, zEq_trans h1.2.1 h2.2.1, zEq_trans h1.2.2.1 h2.2.2.1, zEq_trans h1.2.2.2 h2.2.2.2⟩

theorem mat2Eq_refl (A : Mat2Z) : mat2Eq A A := ⟨rfl, rfl, rfl, rfl⟩

/-- **THEOREM (`transverse_gl2_bilinear_readout_invariant`) — Full `GL(2)` Dual Bilinear Invariance:**
    For ALL `2 × 2` integer matrices `W, W', A`,
    `(W * A) * (W' * adj(A)^T)^T = det(A) * (W * W'^T)`!
    Directly bridges `transverse-interp`'s `BilinearGLGaugeObstruction.lean` into the 0-axiom C3 core. -/
theorem transverse_gl2_bilinear_readout_invariant (W W' A : Mat2Z) :
    mat2Eq (mat2Mul (mat2Mul W A) (mat2Trans (mat2Mul W' (mat2Trans (mat2Adj A)))))
           (mat2Scale (mat2Det A) (mat2Mul W (mat2Trans W'))) := by
  -- (W' * adj(A)^T)^T = adj(A) * W'^T
  have htr : mat2Eq (mat2Trans (mat2Mul W' (mat2Trans (mat2Adj A))))
                    (mat2Mul (mat2Adj A) (mat2Trans W')) :=
    mat2Trans_mul W' (mat2Trans (mat2Adj A))
  have h1 : mat2Eq (mat2Mul (mat2Mul W A) (mat2Trans (mat2Mul W' (mat2Trans (mat2Adj A)))))
                   (mat2Mul (mat2Mul W A) (mat2Mul (mat2Adj A) (mat2Trans W'))) :=
    mat2Mul_congr (mat2Eq_refl (mat2Mul W A)) htr
  -- (W A) (adj(A) W'^T) = W (A (adj(A) W'^T)) = W ((A adj(A)) W'^T)
  have h2 := mat2Mul_assoc W A (mat2Mul (mat2Adj A) (mat2Trans W'))
  have h3 := mat2Mul_congr (mat2Eq_refl W) (mat2Mul_assoc A (mat2Adj A) (mat2Trans W'))
  have h3' : mat2Eq (mat2Mul W (mat2Mul A (mat2Mul (mat2Adj A) (mat2Trans W'))))
                    (mat2Mul W (mat2Mul (mat2Mul A (mat2Adj A)) (mat2Trans W'))) :=
    ⟨zEq_symm h3.1, zEq_symm h3.2.1, zEq_symm h3.2.2.1, zEq_symm h3.2.2.2⟩
  have h4 := mat2Mul_congr (mat2Eq_refl W)
    (mat2Mul_congr (transverse_gl2_adjugate_identity A) (mat2Eq_refl (mat2Trans W')))
  have h5 := mat2Mul_congr (mat2Eq_refl W) (mat2Mul_diagScale_left (mat2Det A) (mat2Trans W'))
  have h6 := mat2Mul_scale_right (mat2Det A) W (mat2Trans W')
  exact mat2Eq_trans h1 (mat2Eq_trans h2 (mat2Eq_trans h3' (mat2Eq_trans h4 (mat2Eq_trans h5 h6))))

def mat2Vec0 (M : Mat2Z) (v0 v1 : Z) : Z := zAdd (zMul M.m00 v0) (zMul M.m01 v1)
def mat2Vec1 (M : Mat2Z) (v0 v1 : Z) : Z := zAdd (zMul M.m10 v0) (zMul M.m11 v1)

/-- **THEOREM (`warp_drive_stacked_gram_range_inclusion`) — Singular `G_B` Range-Inclusion (`warp-drive`):**
    For ANY `2 × 2` matrices `G_B, G_A`, scalar `s`, and vector `v` in `ker(G_B)` (`G_B * v = 0`),
    `(s * G_B - G_B * G_A * G_B) * v = 0` (`ker(G_B) ⊆ ker(Q_stack(s))` identically even when `G_B` is singular!). -/
theorem warp_drive_stacked_gram_range_inclusion (GB GA : Mat2Z) (s v0 v1 : Z)
    (hker0 : zEq (mat2Vec0 GB v0 v1) zZero)
    (hker1 : zEq (mat2Vec1 GB v0 v1) zZero) :
    zEq (zSub (zMul s (mat2Vec0 GB v0 v1))
              (mat2Vec0 GB (mat2Vec0 GA (mat2Vec0 GB v0 v1) (mat2Vec1 GB v0 v1))
                           (mat2Vec1 GA (mat2Vec0 GB v0 v1) (mat2Vec1 GB v0 v1)))) zZero ∧
    zEq (zSub (zMul s (mat2Vec1 GB v0 v1))
              (mat2Vec1 GB (mat2Vec0 GA (mat2Vec0 GB v0 v1) (mat2Vec1 GB v0 v1))
                           (mat2Vec1 GA (mat2Vec0 GB v0 v1) (mat2Vec1 GB v0 v1)))) zZero := by
  have hu0 : zEq (mat2Vec0 GA (mat2Vec0 GB v0 v1) (mat2Vec1 GB v0 v1)) zZero :=
    zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hker0) (zMul_zero _))
                          (zEq_trans (zMul_congr (zEq_refl _) hker1) (zMul_zero _)))
              (zAdd_zero zZero)
  have hu1 : zEq (mat2Vec1 GA (mat2Vec0 GB v0 v1) (mat2Vec1 GB v0 v1)) zZero :=
    zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hker0) (zMul_zero _))
                          (zEq_trans (zMul_congr (zEq_refl _) hker1) (zMul_zero _)))
              (zAdd_zero zZero)
  constructor
  · exact zEq_trans
      (zSub_congr (zEq_trans (zMul_congr (zEq_refl s) hker0) (zMul_zero s))
        (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hu0) (zMul_zero _))
                               (zEq_trans (zMul_congr (zEq_refl _) hu1) (zMul_zero _)))
                   (zAdd_zero zZero)))
      (zAdd_zero zZero)
  · exact zEq_trans
      (zSub_congr (zEq_trans (zMul_congr (zEq_refl s) hker1) (zMul_zero s))
        (zEq_trans (zAdd_congr (zEq_trans (zMul_congr (zEq_refl _) hu0) (zMul_zero _))
                               (zEq_trans (zMul_congr (zEq_refl _) hu1) (zMul_zero _)))
                   (zAdd_zero zZero)))
      (zAdd_zero zZero)

/-- **THEOREM (`siliquant_rcross_reversal_exact`) — Exact Cross-Layer Interference Reversal (`siliquant`):**
    `(D - d)*(G + g) - D*G = g*(D - d) - d*G` universally over constructive `Z` (0 axioms). -/
theorem siliquant_rcross_reversal_exact (D d G g : Z) :
    zEq (zSub (zMul (zSub D d) (zAdd G g)) (zMul D G))
        (zSub (zMul g (zSub D d)) (zMul d G)) := by
  have hl1 : zEq (zMul (zSub D d) (zAdd G g)) (zAdd (zMul (zSub D d) G) (zMul (zSub D d) g)) :=
    zMul_add (zSub D d) G g
  have hl2 : zEq (zMul (zSub D d) G) (zAdd (zMul D G) (zNeg (zMul d G))) :=
    zEq_trans (zAdd_mul D (zNeg d) G) (zAdd_congr (zEq_refl _) (zNeg_mul d G))
  have hl3 := zEq_trans hl1 (zAdd_congr hl2 (zMul_comm (zSub D d) g))
  -- ((DG + (-dG)) + g(D-d)) + (-DG) = g(D-d) + (-dG)
  have hre : zEq (zAdd (zAdd (zAdd (zMul D G) (zNeg (zMul d G))) (zMul g (zSub D d))) (zNeg (zMul D G)))
                 (zAdd (zMul g (zSub D d)) (zNeg (zMul d G))) := by
    have h1 := zAdd_right_comm (zAdd (zMul D G) (zNeg (zMul d G))) (zMul g (zSub D d)) (zNeg (zMul D G))
    have h2 : zEq (zAdd (zAdd (zMul D G) (zNeg (zMul d G))) (zNeg (zMul D G))) (zNeg (zMul d G)) :=
      zEq_trans (zAdd_right_comm (zMul D G) (zNeg (zMul d G)) (zNeg (zMul D G)))
        (zEq_trans (zAdd_congr (zAdd_neg_self (zMul D G)) (zEq_refl _)) (zZero_add _))
    exact zEq_trans h1 (zEq_trans (zAdd_congr h2 (zEq_refl _)) (zAdd_comm _ _))
  exact zEq_trans (zSub_congr hl3 (zEq_refl (zMul D G))) hre

/-! ## 6. Exact `3 × 3` Hermitian `Z[i]` Schur Complement PSD Bridge (`P1-4`) -/

/-- Exact `2 × 2` Hermitian matrix `[[a00, a01], [conj(a01), a11]]` over `GZ`. -/
structure Herm2GZ where
  a00 : Z
  a01 : GZ
  a11 : Z

/-- Exact `3 × 3` Hermitian block matrix `[[A_2x2, b], [b^*, d]]` over `GZ`. -/
structure Herm3GZ where
  a00 : Z
  a01 : GZ
  a11 : Z
  b0  : GZ
  b1  : GZ
  d   : Z

/-- Cleared-denominator `2 × 2` Hermitian Schur complement `S = d * A - b * b^*` over `GZ`. -/
def herm3Schur2 (H : Herm3GZ) : Herm2GZ :=
  ⟨zSub (zMul H.d H.a00) (gzNormSq H.b0),
   gzSub ⟨zMul H.d H.a01.re, zMul H.d H.a01.im⟩ (gzMul H.b0 (gzConj H.b1)),
   zSub (zMul H.d H.a11) (gzNormSq H.b1)⟩

/-- Exact real-valued Hermitian quadratic form `z^* S z = s00 |z0|^2 + 2 Re(conj(z0) * s01 * z1) + s11 |z1|^2`. -/
def hermQuad2 (S : Herm2GZ) (z0 z1 : GZ) : Z :=
  let cross := (gzMul (gzConj z0) (gzMul S.a01 z1)).re
  zAdd (zAdd (zMul S.a00 (gzNormSq z0)) (zAdd cross cross)) (zMul S.a11 (gzNormSq z1))

/-- Exact determinant `s00 * s11 - |s01|^2` of a `2 × 2` Hermitian `Z[i]` matrix. -/
def herm2Det (S : Herm2GZ) : Z :=
  zSub (zMul S.a00 S.a11) (gzNormSq S.a01)

private theorem gz_cross_re_symm (u v : GZ) :
    zEq (gzMul u (gzConj v)).re (gzMul (gzConj u) v).re := by
  unfold gzMul gzConj
  have h1 : zEq (zSub (zMul u.re v.re) (zMul u.im (zNeg v.im)))
                (zAdd (zMul u.re v.re) (zMul u.im v.im)) :=
    zAdd_congr (zEq_refl _) (zEq_trans (zNeg_congr (zMul_neg u.im v.im)) (zNeg_neg (zMul u.im v.im)))
  have h2 : zEq (zSub (zMul u.re v.re) (zMul (zNeg u.im) v.im))
                (zAdd (zMul u.re v.re) (zMul u.im v.im)) :=
    zAdd_congr (zEq_refl _) (zEq_trans (zNeg_congr (zNeg_mul u.im v.im)) (zNeg_neg (zMul u.im v.im)))
  exact zEq_trans h1 (zEq_symm h2)

private theorem gzNormSq_add (u v : GZ) :
    zEq (gzNormSq (gzAdd u v))
        (zAdd (zAdd (gzNormSq u) (zAdd (gzMul (gzConj u) v).re (gzMul (gzConj u) v).re)) (gzNormSq v)) := by
  have hre : zEq (zSq (zAdd u.re v.re))
      (zAdd (zAdd (zSq u.re) (zAdd (zMul u.re v.re) (zMul u.re v.re))) (zSq v.re)) :=
    zSq_add u.re v.re
  have him : zEq (zSq (zAdd u.im v.im))
      (zAdd (zAdd (zSq u.im) (zAdd (zMul u.im v.im) (zMul u.im v.im))) (zSq v.im)) :=
    zSq_add u.im v.im
  have hcross : zEq (gzMul (gzConj u) v).re (zAdd (zMul u.re v.re) (zMul u.im v.im)) := by
    unfold gzMul gzConj
    exact zAdd_congr (zEq_refl _) (zEq_trans (zNeg_congr (zNeg_mul u.im v.im)) (zNeg_neg (zMul u.im v.im)))
  have h2cross : zEq (zAdd (gzMul (gzConj u) v).re (gzMul (gzConj u) v).re)
      (zAdd (zAdd (zMul u.re v.re) (zMul u.re v.re)) (zAdd (zMul u.im v.im) (zMul u.im v.im))) :=
    zEq_trans (zAdd_congr hcross hcross) (zAdd4_swap _ _ _ _)
  unfold gzNormSq gzAdd
  exact zEq_trans (zAdd_congr hre him)
    (zEq_trans (zAdd4_swap _ _ _ _)
      (zAdd_congr
        (zEq_trans (zAdd4_swap _ _ _ _) (zAdd_congr (zEq_refl _) (zEq_symm h2cross)))
        (zEq_refl _)))

/-- **THEOREM (`herm2_schur_congruence_exact`) — Universal Cleared `2 × 2` Hermitian `Z[i]` Schur Identity:**
    For EVERY `2 × 2` Hermitian `Z[i]` matrix `S` and EVERY `z0, z1 ∈ Z[i]`,
    `s11 * (z^* S z) = det(S) * |z0|^2 + |conj(s01)*z0 + s11*z1|^2`. -/
theorem herm2_schur_congruence_exact (S : Herm2GZ) (z0 z1 : GZ) :
    zEq (zMul S.a11 (hermQuad2 S z0 z1))
        (zAdd (zMul (herm2Det S) (gzNormSq z0))
              (gzNormSq (gzAdd (gzMul (gzConj S.a01) z0) (gzMul ⟨S.a11, zZero⟩ z1)))) := by
  let u := gzMul (gzConj S.a01) z0
  let v := gzMul ⟨S.a11, zZero⟩ z1
  have hu_norm : zEq (gzNormSq u) (zMul (gzNormSq S.a01) (gzNormSq z0)) := by
    have hc : zEq (gzNormSq (gzConj S.a01)) (gzNormSq S.a01) :=
      zAdd_congr (zEq_refl _)
        (zEq_trans (zNeg_mul S.a01.im (zNeg S.a01.im))
          (zEq_trans (zNeg_congr (zMul_neg S.a01.im S.a01.im)) (zNeg_neg (zSq S.a01.im))))
    exact zEq_trans (gzNormSq_mul (gzConj S.a01) z0) (zMul_congr_left hc (gzNormSq z0))
  have hv_norm : zEq (gzNormSq v) (zMul (zSq S.a11) (gzNormSq z1)) := by
    have hre : zEq (gzNormSq ⟨S.a11, zZero⟩) (zSq S.a11) :=
      zEq_trans (zAdd_congr (zEq_refl _) (zMul_zero zZero)) (zAdd_zero _)
    exact zEq_trans (gzNormSq_mul ⟨S.a11, zZero⟩ z1) (zMul_congr_left hre (gzNormSq z1))
  have hcross_eq : zEq (gzMul (gzConj u) v).re (zMul S.a11 (gzMul (gzConj z0) (gzMul S.a01 z1)).re) := by
    have hconj_u : gzEq (gzConj u) (gzMul S.a01 (gzConj z0)) :=
      gzEq_trans (gzConj_mul (gzConj S.a01) z0) (gzMul_congr (gzConj_conj S.a01) (gzEq_refl _))
    have hprod : gzEq (gzMul (gzConj u) v) (gzMul ⟨S.a11, zZero⟩ (gzMul (gzConj z0) (gzMul S.a01 z1))) :=
      gzEq_trans (gzMul_congr hconj_u (gzEq_refl v))
        (gzEq_trans (gzMul_congr (gzMul_comm S.a01 (gzConj z0)) (gzEq_refl v))
          (gzEq_trans (gzMul_assoc (gzConj z0) S.a01 v)
            (gzEq_trans
              (gzMul_congr (gzEq_refl (gzConj z0))
                (gzEq_trans (gzEq_symm (gzMul_assoc S.a01 ⟨S.a11, zZero⟩ z1))
                  (gzEq_trans (gzMul_congr (gzMul_comm S.a01 ⟨S.a11, zZero⟩) (gzEq_refl z1))
                    (gzMul_assoc ⟨S.a11, zZero⟩ S.a01 z1))))
              (gzEq_trans (gzEq_symm (gzMul_assoc (gzConj z0) ⟨S.a11, zZero⟩ (gzMul S.a01 z1)))
                (gzEq_trans (gzMul_congr (gzMul_comm (gzConj z0) ⟨S.a11, zZero⟩) (gzEq_refl _))
                  (gzMul_assoc ⟨S.a11, zZero⟩ (gzConj z0) (gzMul S.a01 z1)))))))
    exact zEq_trans hprod.1
      (zEq_trans (zSub_congr (zEq_refl _) (zZero_mul _)) (zAdd_zero _))
  -- Expand LHS = s11*s00*|z0|^2 + (s11*c + s11*c) + s11^2*|z1|^2
  have hlhs : zEq (zMul S.a11 (hermQuad2 S z0 z1))
      (zAdd (zAdd (zMul (zMul S.a00 S.a11) (gzNormSq z0))
                  (zAdd (zMul S.a11 (gzMul (gzConj z0) (gzMul S.a01 z1)).re)
                        (zMul S.a11 (gzMul (gzConj z0) (gzMul S.a01 z1)).re)))
            (zMul (zSq S.a11) (gzNormSq z1))) := by
    unfold hermQuad2
    exact zEq_trans (zMul_add S.a11 _ _)
      (zAdd_congr
        (zEq_trans (zMul_add S.a11 _ _)
          (zAdd_congr
            (zEq_trans (zEq_symm (zMul_assoc S.a11 S.a00 (gzNormSq z0)))
              (zMul_congr_left (zMul_comm S.a11 S.a00) (gzNormSq z0)))
            (zMul_add S.a11 _ _)))
        (zEq_symm (zMul_assoc S.a11 S.a11 (gzNormSq z1))))
  -- Expand RHS = (s00*s11*|z0|^2 - |s01|^2*|z0|^2) + (|s01|^2*|z0|^2 + 2*s11*c + s11^2*|z1|^2)
  have hdet_mul : zEq (zMul (herm2Det S) (gzNormSq z0))
      (zAdd (zMul (zMul S.a00 S.a11) (gzNormSq z0)) (zNeg (zMul (gzNormSq S.a01) (gzNormSq z0)))) :=
    zEq_trans (zAdd_mul (zMul S.a00 S.a11) (zNeg (gzNormSq S.a01)) (gzNormSq z0))
      (zAdd_congr (zEq_refl _) (zNeg_mul (gzNormSq S.a01) (gzNormSq z0)))
  have hnorm_rhs : zEq (gzNormSq (gzAdd u v))
      (zAdd (zAdd (zMul (gzNormSq S.a01) (gzNormSq z0))
                  (zAdd (zMul S.a11 (gzMul (gzConj z0) (gzMul S.a01 z1)).re)
                        (zMul S.a11 (gzMul (gzConj z0) (gzMul S.a01 z1)).re)))
            (zMul (zSq S.a11) (gzNormSq z1))) :=
    zEq_trans (gzNormSq_add u v)
      (zAdd_congr (zAdd_congr hu_norm (zAdd_congr hcross_eq hcross_eq)) hv_norm)
  have hcancel : ∀ P Q R W : Z,
      zEq (zAdd (zAdd P (zNeg Q)) (zAdd (zAdd Q R) W)) (zAdd (zAdd P R) W) := by
    intro P Q R W
    have h1 := zAdd_assoc P (zNeg Q) (zAdd (zAdd Q R) W)
    have h2 : zEq (zAdd (zNeg Q) (zAdd (zAdd Q R) W)) (zAdd R W) :=
      zEq_trans (zEq_symm (zAdd_assoc (zNeg Q) (zAdd Q R) W))
        (zAdd_congr
          (zEq_trans (zEq_symm (zAdd_assoc (zNeg Q) Q R))
            (zEq_trans (zAdd_congr (zEq_trans (zAdd_comm (zNeg Q) Q) (zAdd_neg_self Q)) (zEq_refl R))
              (zZero_add R)))
          (zEq_refl W))
    exact zEq_trans h1 (zEq_trans (zAdd_congr (zEq_refl P) h2) (zEq_symm (zAdd_assoc P R W)))
  exact zEq_trans hlhs (zEq_symm (zEq_trans (zAdd_congr hdet_mul hnorm_rhs) (hcancel _ _ _ _)))

/-- **THEOREM (`herm2_psd_of_det_nonneg`) — Exact Hermitian `2 × 2` Schur PSD Sufficiency (`0` axioms):**
    Whenever `s11 > 0` and `s00 * s11 - |s01|^2 ≥ 0`, `z^* S z ≥ 0` for EVERY `z0, z1 ∈ Z[i]`! -/
theorem herm2_psd_of_det_nonneg (S : Herm2GZ) (hs11 : zPos S.a11) (hdet : zNonneg (herm2Det S)) :
    ∀ z0 z1 : GZ, zNonneg (hermQuad2 S z0 z1) := by
  intro z0 z1
  have hsum : zNonneg (zAdd (zMul (herm2Det S) (gzNormSq z0))
                            (gzNormSq (gzAdd (gzMul (gzConj S.a01) z0) (gzMul ⟨S.a11, zZero⟩ z1)))) :=
    zAdd_nonneg (zMul_nonneg hdet (gzNormSq_nonneg z0)) (gzNormSq_nonneg _)
  exact zNonneg_of_pos_mul_nonneg hs11
    (zLe_of_zEq_right (zEq_symm (herm2_schur_congruence_exact S z0 z1)) hsum)

/-- Concrete `3 × 3` Hermitian `Z[i]` witness `H = [[5, 1, 1], [1, 5, i], [1, -i, 2]]`:
    cleared Schur complement `2*A - b*b^* = [[9, 2+i], [2-i, 9]]`, `det = 76 > 0`, universally PSD over `Z[i]^2`. -/
def herm3WitnessH : Herm3GZ :=
  ⟨zOfNat 5, ⟨zOfNat 1, zZero⟩, zOfNat 5, ⟨zOfNat 1, zZero⟩, ⟨zZero, zOfNat 1⟩, zOfNat 2⟩

theorem hermitian_3x3_schur_psd_witness :
    zEq (herm3Schur2 herm3WitnessH).a00 (zOfNat 9) ∧
    gzEq (herm3Schur2 herm3WitnessH).a01 ⟨zOfNat 2, zOfNat 1⟩ ∧
    zEq (herm3Schur2 herm3WitnessH).a11 (zOfNat 9) ∧
    zEq (herm2Det (herm3Schur2 herm3WitnessH)) (zOfNat 76) ∧
    (∀ z0 z1 : GZ, zNonneg (hermQuad2 (herm3Schur2 herm3WitnessH) z0 z1)) := by
  have hs00 : zEq (herm3Schur2 herm3WitnessH).a00 (zOfNat 9) := rfl
  have hs01 : gzEq (herm3Schur2 herm3WitnessH).a01 ⟨zOfNat 2, zOfNat 1⟩ := ⟨rfl, rfl⟩
  have hs11 : zEq (herm3Schur2 herm3WitnessH).a11 (zOfNat 9) := rfl
  have hdet : zEq (herm2Det (herm3Schur2 herm3WitnessH)) (zOfNat 76) := rfl
  have hpos : zPos (herm3Schur2 herm3WitnessH).a11 :=
    zLt_of_zEq_right (zEq_symm hs11) (zOfNat_pos (Nat.zero_lt_succ 8))
  have hdet_nn : zNonneg (herm2Det (herm3Schur2 herm3WitnessH)) :=
    zLe_of_zEq_right (zEq_symm hdet) (zOfNat_nonneg 76)
  exact ⟨hs00, hs01, hs11, hdet, herm2_psd_of_det_nonneg (herm3Schur2 herm3WitnessH) hpos hdet_nn⟩

/-! ## 7. Genuine Operational-Semantics `holoemit` 12-Op `HoloIR` Obstruction (`IR.lean:70-161`) -/

def andBool : Bool → Bool → Bool
  | false, false => false
  | false, true  => false
  | true,  false => false
  | true,  true  => true

def orBool : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => true

/-- Pure `0`-axiom 32-bit word representation (`Nat → Bool`, canonical zero for bit index `k ≥ 32`). -/
abbrev W32 := Nat → Bool

def w32Zero : W32 := fun _ => false
def w32One  : W32 := fun k => Nat.beq k 0
def w32Two  : W32 := fun k => Nat.beq k 1

/-- Exact bit `k` of `n mod 2^32` using constructive `0`-axiom `divModFuel`. -/
def w32OfNat (n : Nat) : W32 :=
  fun k =>
    Bool.casesOn (Nat.blt k 32) false
      (let q := (divModFuel n 32 (2 ^ k)).1
       Nat.beq (divModFuel q 32 2).2 1)

def w32EqAux : Nat → W32 → W32 → Bool
  | 0, _, _ => true
  | k + 1, a, b =>
    Bool.casesOn (Bool.casesOn (a k) (Bool.casesOn (b k) true false) (Bool.casesOn (b k) false true))
      false (w32EqAux k a b)

def w32Eq (a b : W32) : Bool := w32EqAux 32 a b

def w32PopcAux : Nat → W32 → Nat
  | 0, _ => 0
  | k + 1, w => (Bool.casesOn (w k) 0 1) + w32PopcAux k w

def w32Low5 (w : W32) : Nat :=
  (Bool.casesOn (w 0) 0 1) +
  (Bool.casesOn (w 1) 0 2) +
  (Bool.casesOn (w 2) 0 4) +
  (Bool.casesOn (w 3) 0 8) +
  (Bool.casesOn (w 4) 0 16)

def lop3Bit (imm8 : Nat) (a b c : Bool) : Bool :=
  let idx := (Bool.casesOn a 0 4) + (Bool.casesOn b 0 2) + (Bool.casesOn c 0 1)
  let q := (divModFuel imm8 8 (2 ^ idx)).1
  Nat.beq (divModFuel q 8 2).2 1

/-- Exact 12-constructor `HoloEmit` IR instruction type reflected from `holoemit/lean/HoloEmit/IR.lean:70-83`. -/
inductive HoloInsn where
  | constU32 (dst : Nat) (imm : Nat)
  | mov      (dst src : Nat)
  | and32    (dst lhs rhs : Nat)
  | or32     (dst lhs rhs : Nat)
  | xor32    (dst lhs rhs : Nat)
  | shlImm   (dst src : Nat) (sh : Nat)
  | shrImm   (dst src : Nat) (sh : Nat)
  | shlReg   (dst lhs rhs : Nat)
  | lop3     (imm8 : Nat) (dst a b c : Nat)
  | popc     (dst src : Nat)
  | cmpEq    (dst lhs rhs : Nat)
  | selp     (dst cond tVal fVal : Nat)

/-- Straight-line `HoloIR` program matching `holoemit/lean/HoloEmit/IR.lean:86-90`. -/
structure HoloProg where
  body   : List HoloInsn
  retReg : Nat

def holoInsnDefReg : HoloInsn → Nat
  | .constU32 dst _     => dst
  | .mov dst _          => dst
  | .and32 dst _ _      => dst
  | .or32 dst _ _       => dst
  | .xor32 dst _ _      => dst
  | .shlImm dst _ _     => dst
  | .shrImm dst _ _     => dst
  | .shlReg dst _ _     => dst
  | .lop3 _ dst _ _ _   => dst
  | .popc dst _         => dst
  | .cmpEq dst _ _      => dst
  | .selp dst _ _ _     => dst

def holoWriteReg (st : Nat → W32) (r : Nat) (v : W32) : Nat → W32 :=
  fun r' => Bool.casesOn (Nat.beq r' r) (st r') v

/-- Exact small-step RHS semantics of all 12 `HoloInsn` constructors (`holoemit/lean/HoloEmit/IR.lean:127-140`). -/
def evalHoloRhs : HoloInsn → (Nat → W32) → W32
  | .constU32 _ imm, _ => w32OfNat imm
  | .mov _ s, st       => st s
  | .and32 _ l r, st   => fun k => andBool (st l k) (st r k)
  | .or32 _ l r, st    => fun k => orBool (st l k) (st r k)
  | .xor32 _ l r, st   => fun k => xorBool (st l k) (st r k)
  | .shlImm _ s sh, st =>
    fun k => Bool.casesOn (Nat.blt k 32) false
      (Bool.casesOn (Nat.ble (divModFuel sh 32 32).2 k) false (st s (k - (divModFuel sh 32 32).2)))
  | .shrImm _ s sh, st =>
    fun k => Bool.casesOn (Nat.blt (k + (divModFuel sh 32 32).2) 32) false
      (st s (k + (divModFuel sh 32 32).2))
  | .shlReg _ l r, st  =>
    fun k => Bool.casesOn (Nat.blt k 32) false
      (Bool.casesOn (Nat.ble (w32Low5 (st r)) k) false (st l (k - w32Low5 (st r))))
  | .lop3 imm8 _ a b c, st =>
    fun k => Bool.casesOn (Nat.blt k 32) false (lop3Bit imm8 (st a k) (st b k) (st c k))
  | .popc _ s, st      => w32OfNat (w32PopcAux 32 (st s))
  | .cmpEq _ l r, st   => Bool.casesOn (w32Eq (st l) (st r)) w32Zero w32One
  | .selp _ c t f, st  => Bool.casesOn (w32Eq (st c) w32Zero) (st t) (st f)

def evalHoloInsn (insn : HoloInsn) (st : Nat → W32) : Nat → W32 :=
  holoWriteReg st (holoInsnDefReg insn) (evalHoloRhs insn st)

def evalHoloInsns : List HoloInsn → (Nat → W32) → (Nat → W32)
  | [], st => st
  | i :: is, st => evalHoloInsns is (evalHoloInsn i st)

def evalHoloProg (prog : HoloProg) (st0 : Nat → W32) : W32 :=
  evalHoloInsns prog.body st0 prog.retReg

/-- Multi-lane warp execution of a `HoloProg` across lanes `lane : Nat` (`st : Nat → Nat → W32`). -/
def evalWarpProg (prog : HoloProg) (warp : Nat → Nat → W32) (lane : Nat) : W32 :=
  evalHoloProg prog (warp lane)

/-- Two-input initial register state binding `r0 := a`, `r1 := b`, all other registers `0`. -/
def initPairState (a b : W32) : Nat → W32 :=
  fun r => Bool.casesOn (Nat.beq r 0) (Bool.casesOn (Nat.beq r 1) w32Zero b) a

/-- Purely bit-local (carry-free) subset of `HoloInsn` (all bitwise/logical/move/const ops). -/
def isBitLocalInsn : HoloInsn → Prop
  | .constU32 _ _     => True
  | .mov _ _          => True
  | .and32 _ _ _      => True
  | .or32 _ _ _       => True
  | .xor32 _ _ _      => True
  | .shlImm _ _ _     => False
  | .shrImm _ _ _     => False
  | .shlReg _ _ _     => False
  | .lop3 _ _ _ _ _   => True
  | .popc _ _         => False
  | .cmpEq _ _ _      => False
  | .selp _ _ _ _     => False

def allBitLocal : List HoloInsn → Prop
  | [] => True
  | i :: is => isBitLocalInsn i ∧ allBitLocal is

private theorem initPairState_bit1_eq (a b : W32) (ha : a 1 = false) (hb : b 1 = false) :
    ∀ r : Nat, initPairState a b r 1 = false := by
  intro r
  unfold initPairState
  cases Nat.beq r 0 with
  | true => exact ha
  | false =>
    cases Nat.beq r 1 with
    | true => exact hb
    | false => rfl

private theorem w32PopcAux_zero : ∀ k : Nat, w32PopcAux k w32Zero = 0
  | 0 => rfl
  | k + 1 => Eq.trans (nat_zero_add (w32PopcAux k w32Zero)) (w32PopcAux_zero k)

private theorem shift_zero_bit0 (s5 : Nat) :
    Bool.casesOn (Nat.blt 0 32) false (Bool.casesOn (Nat.ble s5 0) false (w32Zero (0 - s5))) = false := by
  cases Nat.ble s5 0 <;> rfl

private theorem shr_zero_bit0 (s5 : Nat) :
    Bool.casesOn (Nat.blt (0 + s5) 32) false (w32Zero (0 + s5)) = false := by
  cases Nat.blt (0 + s5) 32 <;> rfl

/-- **THEOREM (`holoemit_single_insn_cannot_add32`) — Exact Single-Instruction Carry Obstruction:**
    NO single `HoloInsn` (across all 12 actual constructors, arbitrary register indices & immediates!)
    computes 32-bit addition `(a, b) ↦ (a + b) mod 2^32` (refuted on `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)`). -/
theorem holoemit_single_insn_cannot_add32 (insn : HoloInsn) :
    ¬ ((∀ k : Nat, evalHoloRhs insn (initPairState w32Zero w32Zero) k = w32Zero k) ∧
       (∀ k : Nat, evalHoloRhs insn (initPairState w32One  w32Zero) k = w32One  k) ∧
       (∀ k : Nat, evalHoloRhs insn (initPairState w32Zero w32One)  k = w32One  k) ∧
       (∀ k : Nat, evalHoloRhs insn (initPairState w32One  w32One)  k = w32Two  k)) := by
  intro ⟨h00, h10, h01, h11⟩
  cases insn with
  | constU32 dst imm =>
    have a0 : w32OfNat imm 0 = false := h00 0
    have a1 : w32OfNat imm 0 = true  := h10 0
    exact bool_true_ne_false (Eq.trans (Eq.symm a1) a0)
  | mov dst s =>
    cases hs0 : Nat.beq s 0 with
    | true =>
      have a1 : initPairState w32Zero w32One s 0 = true := h01 0
      unfold initPairState at a1
      rw [hs0] at a1
      exact bool_true_ne_false (Eq.symm a1)
    | false =>
      cases hs1 : Nat.beq s 1 with
      | true =>
        have a1 : initPairState w32One w32Zero s 0 = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1] at a1
        exact bool_true_ne_false (Eq.symm a1)
      | false =>
        have a1 : initPairState w32One w32Zero s 0 = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1] at a1
        exact bool_true_ne_false (Eq.symm a1)
  | and32 dst l r =>
    have hbit := h11 1
    change andBool (initPairState w32One w32One l 1) (initPairState w32One w32One r 1) = true at hbit
    rw [initPairState_bit1_eq w32One w32One rfl rfl l,
        initPairState_bit1_eq w32One w32One rfl rfl r] at hbit
    exact bool_true_ne_false (Eq.symm hbit)
  | or32 dst l r =>
    have hbit := h11 1
    change orBool (initPairState w32One w32One l 1) (initPairState w32One w32One r 1) = true at hbit
    rw [initPairState_bit1_eq w32One w32One rfl rfl l,
        initPairState_bit1_eq w32One w32One rfl rfl r] at hbit
    exact bool_true_ne_false (Eq.symm hbit)
  | xor32 dst l r =>
    have hbit := h11 1
    change xorBool (initPairState w32One w32One l 1) (initPairState w32One w32One r 1) = true at hbit
    rw [initPairState_bit1_eq w32One w32One rfl rfl l,
        initPairState_bit1_eq w32One w32One rfl rfl r] at hbit
    exact bool_true_ne_false (Eq.symm hbit)
  | shlImm dst s sh =>
    cases hs0 : Nat.beq s 0 with
    | true =>
      have a1 : Bool.casesOn (Nat.blt 0 32) false
          (Bool.casesOn (Nat.ble (divModFuel sh 32 32).2 0) false
            (initPairState w32Zero w32One s (0 - (divModFuel sh 32 32).2))) = true := h01 0
      unfold initPairState at a1
      rw [hs0] at a1
      exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shift_zero_bit0 (divModFuel sh 32 32).2))
    | false =>
      cases hs1 : Nat.beq s 1 with
      | true =>
        have a1 : Bool.casesOn (Nat.blt 0 32) false
            (Bool.casesOn (Nat.ble (divModFuel sh 32 32).2 0) false
              (initPairState w32One w32Zero s (0 - (divModFuel sh 32 32).2))) = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1] at a1
        exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shift_zero_bit0 (divModFuel sh 32 32).2))
      | false =>
        have a1 : Bool.casesOn (Nat.blt 0 32) false
            (Bool.casesOn (Nat.ble (divModFuel sh 32 32).2 0) false
              (initPairState w32One w32Zero s (0 - (divModFuel sh 32 32).2))) = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1] at a1
        exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shift_zero_bit0 (divModFuel sh 32 32).2))
  | shrImm dst s sh =>
    cases hs0 : Nat.beq s 0 with
    | true =>
      have a1 : Bool.casesOn (Nat.blt (0 + (divModFuel sh 32 32).2) 32) false
          (initPairState w32Zero w32One s (0 + (divModFuel sh 32 32).2)) = true := h01 0
      unfold initPairState at a1
      rw [hs0] at a1
      exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shr_zero_bit0 (divModFuel sh 32 32).2))
    | false =>
      cases hs1 : Nat.beq s 1 with
      | true =>
        have a1 : Bool.casesOn (Nat.blt (0 + (divModFuel sh 32 32).2) 32) false
            (initPairState w32One w32Zero s (0 + (divModFuel sh 32 32).2)) = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1] at a1
        exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shr_zero_bit0 (divModFuel sh 32 32).2))
      | false =>
        have a1 : Bool.casesOn (Nat.blt (0 + (divModFuel sh 32 32).2) 32) false
            (initPairState w32One w32Zero s (0 + (divModFuel sh 32 32).2)) = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1] at a1
        exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shr_zero_bit0 (divModFuel sh 32 32).2))
  | shlReg dst l r =>
    cases hl0 : Nat.beq l 0 with
    | true =>
      have a1 : Bool.casesOn (Nat.blt 0 32) false
          (Bool.casesOn (Nat.ble (w32Low5 (initPairState w32Zero w32One r)) 0) false
            (initPairState w32Zero w32One l (0 - w32Low5 (initPairState w32Zero w32One r)))) = true := h01 0
      have hlz : initPairState w32Zero w32One l = w32Zero := by
        unfold initPairState
        rw [hl0]
      rw [hlz] at a1
      exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shift_zero_bit0 (w32Low5 (initPairState w32Zero w32One r))))
    | false =>
      cases hl1 : Nat.beq l 1 with
      | true =>
        have a1 : Bool.casesOn (Nat.blt 0 32) false
            (Bool.casesOn (Nat.ble (w32Low5 (initPairState w32One w32Zero r)) 0) false
              (initPairState w32One w32Zero l (0 - w32Low5 (initPairState w32One w32Zero r)))) = true := h10 0
        have hlz : initPairState w32One w32Zero l = w32Zero := by
          unfold initPairState
          rw [hl0, hl1]
        rw [hlz] at a1
        exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shift_zero_bit0 (w32Low5 (initPairState w32One w32Zero r))))
      | false =>
        have a1 : Bool.casesOn (Nat.blt 0 32) false
            (Bool.casesOn (Nat.ble (w32Low5 (initPairState w32One w32Zero r)) 0) false
              (initPairState w32One w32Zero l (0 - w32Low5 (initPairState w32One w32Zero r)))) = true := h10 0
        have hlz : initPairState w32One w32Zero l = w32Zero := by
          unfold initPairState
          rw [hl0, hl1]
        rw [hlz] at a1
        exact bool_true_ne_false (Eq.trans (Eq.symm a1) (shift_zero_bit0 (w32Low5 (initPairState w32One w32Zero r))))
  | lop3 imm8 dst a b c =>
    have b00 := h00 1
    have b11 := h11 1
    change lop3Bit imm8 (initPairState w32Zero w32Zero a 1)
                        (initPairState w32Zero w32Zero b 1)
                        (initPairState w32Zero w32Zero c 1) = false at b00
    change lop3Bit imm8 (initPairState w32One w32One a 1)
                        (initPairState w32One w32One b 1)
                        (initPairState w32One w32One c 1) = true at b11
    rw [initPairState_bit1_eq w32Zero w32Zero rfl rfl a,
        initPairState_bit1_eq w32Zero w32Zero rfl rfl b,
        initPairState_bit1_eq w32Zero w32Zero rfl rfl c] at b00
    rw [initPairState_bit1_eq w32One w32One rfl rfl a,
        initPairState_bit1_eq w32One w32One rfl rfl b,
        initPairState_bit1_eq w32One w32One rfl rfl c] at b11
    exact bool_true_ne_false (Eq.trans (Eq.symm b11) b00)
  | popc dst s =>
    cases hs0 : Nat.beq s 0 with
    | true =>
      have a1 : w32OfNat (w32PopcAux 32 (initPairState w32Zero w32One s)) 0 = true := h01 0
      unfold initPairState at a1
      rw [hs0, w32PopcAux_zero 32] at a1
      exact bool_true_ne_false (Eq.symm a1)
    | false =>
      cases hs1 : Nat.beq s 1 with
      | true =>
        have a1 : w32OfNat (w32PopcAux 32 (initPairState w32One w32Zero s)) 0 = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1, w32PopcAux_zero 32] at a1
        exact bool_true_ne_false (Eq.symm a1)
      | false =>
        have a1 : w32OfNat (w32PopcAux 32 (initPairState w32One w32Zero s)) 0 = true := h10 0
        unfold initPairState at a1
        rw [hs0, hs1, w32PopcAux_zero 32] at a1
        exact bool_true_ne_false (Eq.symm a1)
  | cmpEq dst l r =>
    have hbit : Bool.casesOn (motive := fun _ => W32) (w32Eq (initPairState w32One w32One l) (initPairState w32One w32One r)) w32Zero w32One 1 = true := h11 1
    cases hq : w32Eq (initPairState w32One w32One l) (initPairState w32One w32One r) with
    | false =>
      rw [hq] at hbit
      exact bool_true_ne_false (Eq.symm hbit)
    | true =>
      rw [hq] at hbit
      exact bool_true_ne_false (Eq.symm hbit)
  | selp dst c t f =>
    have hbit : Bool.casesOn (motive := fun _ => W32) (w32Eq (initPairState w32One w32One c) w32Zero) (initPairState w32One w32One t) (initPairState w32One w32One f) 1 = true := h11 1
    cases hq : w32Eq (initPairState w32One w32One c) w32Zero with
    | false =>
      rw [hq] at hbit
      change initPairState w32One w32One t 1 = true at hbit
      rw [initPairState_bit1_eq w32One w32One rfl rfl t] at hbit
      exact bool_true_ne_false (Eq.symm hbit)
    | true =>
      rw [hq] at hbit
      change initPairState w32One w32One f 1 = true at hbit
      rw [initPairState_bit1_eq w32One w32One rfl rfl f] at hbit
      exact bool_true_ne_false (Eq.symm hbit)

private theorem bitLocal_insn_preserves_bit1 (insn : HoloInsn) (hloc : isBitLocalInsn insn)
    (st1 st2 : Nat → W32) (heq1 : ∀ r : Nat, st1 r 1 = st2 r 1) :
    ∀ r : Nat, evalHoloInsn insn st1 r 1 = evalHoloInsn insn st2 r 1 := by
  intro r
  unfold evalHoloInsn holoWriteReg
  cases Nat.beq r (holoInsnDefReg insn) with
  | false => exact heq1 r
  | true =>
    cases insn with
    | constU32 _ _ => rfl
    | mov _ s => exact heq1 s
    | and32 _ l rr =>
      change andBool (st1 l 1) (st1 rr 1) = andBool (st2 l 1) (st2 rr 1)
      rw [heq1 l, heq1 rr]
    | or32 _ l rr =>
      change orBool (st1 l 1) (st1 rr 1) = orBool (st2 l 1) (st2 rr 1)
      rw [heq1 l, heq1 rr]
    | xor32 _ l rr =>
      change xorBool (st1 l 1) (st1 rr 1) = xorBool (st2 l 1) (st2 rr 1)
      rw [heq1 l, heq1 rr]
    | lop3 imm8 _ a b c =>
      change lop3Bit imm8 (st1 a 1) (st1 b 1) (st1 c 1) = lop3Bit imm8 (st2 a 1) (st2 b 1) (st2 c 1)
      rw [heq1 a, heq1 b, heq1 c]
    | shlImm _ _ _ => exact False.elim hloc
    | shrImm _ _ _ => exact False.elim hloc
    | shlReg _ _ _ => exact False.elim hloc
    | popc _ _ => exact False.elim hloc
    | cmpEq _ _ _ => exact False.elim hloc
    | selp _ _ _ _ => exact False.elim hloc

private theorem bitLocal_insns_preserves_bit1 :
    ∀ (body : List HoloInsn), allBitLocal body →
      ∀ (st1 st2 : Nat → W32), (∀ r : Nat, st1 r 1 = st2 r 1) →
        ∀ r : Nat, evalHoloInsns body st1 r 1 = evalHoloInsns body st2 r 1
  | [], _, _, _, heq1, r => heq1 r
  | i :: is, ⟨hi, his⟩, st1, st2, heq1, r =>
    bitLocal_insns_preserves_bit1 is his (evalHoloInsn i st1) (evalHoloInsn i st2)
      (bitLocal_insn_preserves_bit1 i hi st1 st2 heq1) r

/-- **THEOREM (`holoemit_bitwise_prog_cannot_add32`) — Arbitrary-Length Bit-Local Carry Impossibility:**
    NO arbitrary-length `HoloProg` built from the carry-free bitwise instructions
    `{constU32, mov, and32, or32, xor32, lop3}` can compute 32-bit carry addition `(a + b)`! -/
theorem holoemit_bitwise_prog_cannot_add32 (prog : HoloProg) (hloc : allBitLocal prog.body) :
    ¬ (evalHoloProg prog (initPairState w32Zero w32Zero) 1 = false ∧
       evalHoloProg prog (initPairState w32One  w32One)  1 = true) := by
  intro ⟨h00, h11⟩
  have heq : evalHoloProg prog (initPairState w32Zero w32Zero) 1 =
             evalHoloProg prog (initPairState w32One  w32One)  1 :=
    bitLocal_insns_preserves_bit1 prog.body hloc
      (initPairState w32Zero w32Zero) (initPairState w32One w32One)
      (fun r => Eq.trans (initPairState_bit1_eq w32Zero w32Zero rfl rfl r)
                         (Eq.symm (initPairState_bit1_eq w32One w32One rfl rfl r)))
      prog.retReg
  exact bool_true_ne_false (Eq.trans (Eq.symm h11) (Eq.trans (Eq.symm heq) h00))

private theorem evalHoloInsn_ext (insn : HoloInsn) (st1 st2 : Nat → W32)
    (hst : ∀ r k : Nat, st1 r k = st2 r k) :
    ∀ r k : Nat, evalHoloInsn insn st1 r k = evalHoloInsn insn st2 r k := by
  have hpopc : ∀ (n : Nat) (w1 w2 : W32), (∀ k, w1 k = w2 k) → w32PopcAux n w1 = w32PopcAux n w2 := by
    intro n w1 w2 hw
    induction n with
    | zero => rfl
    | succ m ih =>
      unfold w32PopcAux
      rw [hw m, ih]
  have heq_aux : ∀ (n : Nat) (a1 b1 a2 b2 : W32),
      (∀ k, a1 k = a2 k) → (∀ k, b1 k = b2 k) → w32EqAux n a1 b1 = w32EqAux n a2 b2 := by
    intro n a1 b1 a2 b2 ha hb
    induction n with
    | zero => rfl
    | succ m ih =>
      unfold w32EqAux
      rw [ha m, hb m, ih]
  have hlow5 : ∀ (w1 w2 : W32), (∀ k, w1 k = w2 k) → w32Low5 w1 = w32Low5 w2 := by
    intro w1 w2 hw
    unfold w32Low5
    rw [hw 0, hw 1, hw 2, hw 3, hw 4]
  intro r k
  unfold evalHoloInsn holoWriteReg
  cases Nat.beq r (holoInsnDefReg insn) with
  | false => exact hst r k
  | true =>
    cases insn with
    | constU32 _ _ => rfl
    | mov _ s => exact hst s k
    | and32 _ l rr =>
      change andBool (st1 l k) (st1 rr k) = andBool (st2 l k) (st2 rr k)
      rw [hst l k, hst rr k]
    | or32 _ l rr =>
      change orBool (st1 l k) (st1 rr k) = orBool (st2 l k) (st2 rr k)
      rw [hst l k, hst rr k]
    | xor32 _ l rr =>
      change xorBool (st1 l k) (st1 rr k) = xorBool (st2 l k) (st2 rr k)
      rw [hst l k, hst rr k]
    | shlImm _ s sh =>
      change Bool.casesOn (motive := fun _ => Bool) (Nat.blt k 32) false
               (Bool.casesOn (motive := fun _ => Bool) (Nat.ble (divModFuel sh 32 32).2 k) false (st1 s (k - (divModFuel sh 32 32).2))) =
             Bool.casesOn (motive := fun _ => Bool) (Nat.blt k 32) false
               (Bool.casesOn (motive := fun _ => Bool) (Nat.ble (divModFuel sh 32 32).2 k) false (st2 s (k - (divModFuel sh 32 32).2)))
      cases Nat.blt k 32 with
      | false => rfl
      | true =>
        cases Nat.ble (divModFuel sh 32 32).2 k with
        | false => rfl
        | true => exact hst s (k - (divModFuel sh 32 32).2)
    | shrImm _ s sh =>
      change Bool.casesOn (motive := fun _ => Bool) (Nat.blt (k + (divModFuel sh 32 32).2) 32) false (st1 s (k + (divModFuel sh 32 32).2)) =
             Bool.casesOn (motive := fun _ => Bool) (Nat.blt (k + (divModFuel sh 32 32).2) 32) false (st2 s (k + (divModFuel sh 32 32).2))
      cases Nat.blt (k + (divModFuel sh 32 32).2) 32 with
      | false => rfl
      | true => exact hst s (k + (divModFuel sh 32 32).2)
    | shlReg _ l rr =>
      change Bool.casesOn (motive := fun _ => Bool) (Nat.blt k 32) false
               (Bool.casesOn (motive := fun _ => Bool) (Nat.ble (w32Low5 (st1 rr)) k) false (st1 l (k - w32Low5 (st1 rr)))) =
             Bool.casesOn (motive := fun _ => Bool) (Nat.blt k 32) false
               (Bool.casesOn (motive := fun _ => Bool) (Nat.ble (w32Low5 (st2 rr)) k) false (st2 l (k - w32Low5 (st2 rr))))
      rw [hlow5 (st1 rr) (st2 rr) (hst rr)]
      cases Nat.blt k 32 with
      | false => rfl
      | true =>
        cases Nat.ble (w32Low5 (st2 rr)) k with
        | false => rfl
        | true => exact hst l (k - w32Low5 (st2 rr))
    | lop3 imm8 _ a b c =>
      change Bool.casesOn (motive := fun _ => Bool) (Nat.blt k 32) false (lop3Bit imm8 (st1 a k) (st1 b k) (st1 c k)) =
             Bool.casesOn (motive := fun _ => Bool) (Nat.blt k 32) false (lop3Bit imm8 (st2 a k) (st2 b k) (st2 c k))
      cases Nat.blt k 32 with
      | false => rfl
      | true => rw [hst a k, hst b k, hst c k]
    | popc _ s =>
      change w32OfNat (w32PopcAux 32 (st1 s)) k = w32OfNat (w32PopcAux 32 (st2 s)) k
      rw [hpopc 32 (st1 s) (st2 s) (hst s)]
    | cmpEq _ l rr =>
      change Bool.casesOn (motive := fun _ => W32) (w32EqAux 32 (st1 l) (st1 rr)) w32Zero w32One k =
             Bool.casesOn (motive := fun _ => W32) (w32EqAux 32 (st2 l) (st2 rr)) w32Zero w32One k
      rw [heq_aux 32 (st1 l) (st1 rr) (st2 l) (st2 rr) (hst l) (hst rr)]
    | selp _ c t f =>
      change Bool.casesOn (motive := fun _ => W32) (w32EqAux 32 (st1 c) w32Zero) (st1 t) (st1 f) k =
             Bool.casesOn (motive := fun _ => W32) (w32EqAux 32 (st2 c) w32Zero) (st2 t) (st2 f) k
      rw [heq_aux 32 (st1 c) w32Zero (st2 c) w32Zero (hst c) (fun _ => rfl)]
      cases w32EqAux 32 (st2 c) w32Zero with
      | false => exact hst t k
      | true  => exact hst f k

private theorem evalHoloInsns_ext :
    ∀ (body : List HoloInsn) (st1 st2 : Nat → W32),
      (∀ r k : Nat, st1 r k = st2 r k) →
      ∀ r k : Nat, evalHoloInsns body st1 r k = evalHoloInsns body st2 r k
  | [], _, _, hst, r, k => hst r k
  | i :: is, st1, st2, hst, r, k =>
    evalHoloInsns_ext is (evalHoloInsn i st1) (evalHoloInsn i st2)
      (evalHoloInsn_ext i st1 st2 hst) r k

/-- **THEOREM (`holoemit_warp_shuffle_unreachable`) — Arbitrary-Length Multi-Lane Shuffle Obstruction:**
    For EVERY `HoloProg` of ANY length using ALL 12 `HoloInsn` opcodes, lane `0`'s output depends
    strictly on lane `0`'s register file (`lane-isolation`), so NO `HoloProg` can implement either:
      (a) cross-lane `shfl.sync` (`out(lane 0) = in(lane 1)`), OR
      (b) a 2-lane butterfly (`out(lane 0)_0 = in(lane 0)_0 ⊕ in(lane 1)_0`) required by `U_64`/`BW_16^int`. -/
theorem holoemit_warp_shuffle_unreachable (prog : HoloProg) :
    (¬ ∀ warp : Nat → Nat → W32, evalWarpProg prog warp 0 0 = warp 1 0 0) ∧
    (¬ ∀ warp : Nat → Nat → W32, evalWarpProg prog warp 0 0 = xorBool (warp 0 0 0) (warp 1 0 0)) := by
  let wA : Nat → Nat → W32 := fun _ _ => w32Zero
  let wB : Nat → Nat → W32 := fun lane _ => Bool.casesOn (Nat.beq lane 1) w32Zero w32One
  have hlane0 : ∀ r k : Nat, wA 0 r k = wB 0 r k := fun _ _ => rfl
  have hiso : evalWarpProg prog wA 0 0 = evalWarpProg prog wB 0 0 :=
    evalHoloInsns_ext prog.body (wA 0) (wB 0) hlane0 prog.retReg 0
  constructor
  · intro hshfl
    have ha : evalWarpProg prog wA 0 0 = false := hshfl wA
    have hb : evalWarpProg prog wB 0 0 = true  := hshfl wB
    exact bool_true_ne_false (Eq.trans (Eq.symm hb) (Eq.trans (Eq.symm hiso) ha))
  · intro hbfly
    have ha : evalWarpProg prog wA 0 0 = false := hbfly wA
    have hb : evalWarpProg prog wB 0 0 = true  := hbfly wB
    exact bool_true_ne_false (Eq.trans (Eq.symm hb) (Eq.trans (Eq.symm hiso) ha))

/-- **THEOREM (`holoemit_ir_arithmetic_gap_obstruction`) — Master Semantic `HoloIR` Obstruction:**
    Combines all three genuine operational-semantics obstructions over `holoemit`'s actual 12-op `HoloInsn` IR:
      (1) No single `HoloInsn` computes 32-bit carry addition `(a + b) mod 2^32`,
      (2) No arbitrary-length carry-free bitwise `HoloProg` computes `(a + b) mod 2^32`,
      (3) No arbitrary-length all-12-op `HoloProg` computes multi-lane `shfl.sync` or 2-lane butterfly. -/
theorem holoemit_ir_arithmetic_gap_obstruction :
    (∀ insn : HoloInsn,
      ¬ ((∀ k : Nat, evalHoloRhs insn (initPairState w32Zero w32Zero) k = w32Zero k) ∧
         (∀ k : Nat, evalHoloRhs insn (initPairState w32One  w32Zero) k = w32One  k) ∧
         (∀ k : Nat, evalHoloRhs insn (initPairState w32Zero w32One)  k = w32One  k) ∧
         (∀ k : Nat, evalHoloRhs insn (initPairState w32One  w32One)  k = w32Two  k))) ∧
    (∀ prog : HoloProg, allBitLocal prog.body →
      ¬ (evalHoloProg prog (initPairState w32Zero w32Zero) 1 = false ∧
         evalHoloProg prog (initPairState w32One  w32One)  1 = true)) ∧
    (∀ prog : HoloProg,
      (¬ ∀ warp : Nat → Nat → W32, evalWarpProg prog warp 0 0 = warp 1 0 0) ∧
      (¬ ∀ warp : Nat → Nat → W32, evalWarpProg prog warp 0 0 = xorBool (warp 0 0 0) (warp 1 0 0))) :=
  ⟨holoemit_single_insn_cannot_add32,
   holoemit_bitwise_prog_cannot_add32,
   holoemit_warp_shuffle_unreachable⟩

end MLabsC3C5Bridge
