namespace GaugeGroup

/-!
Pure-`Init` Lean 4.36.0 classification of the component-wise maximal zero-runtime-op
intra-block Transformer gauge group `G_free` (`EXP-TRANSFORMER-GAUGE-GROUP`):
  - Family 1: GQA `V -> O` full `GL(d_h)` invariance (`M = U * D^{-1}`), non-orthogonal
    witness outside `O(d_h)`, and GQA broadcast rigidity + obstruction witness.
  - Family 2: `Q <-> K` RoPE 2D centralizer iff (`C^*`), cross-plane Sylvester obstruction
    (`c1 != c2 -> B = 0`), multi-plane RoPE invariance, non-`C^*` relative-position witness,
    QK-Norm obstructions (non-orthogonal norm break, non-uniform `gamma` `SO(2)` break,
    `eps > 0` scalar break) & exact residual symmetries (`eps = 0` scalar, pair-uniform
    `SO(2)` for all `eps >= 0`, discrete sign flips).
  - Family 3: SwiGLU `up -> down` diagonal invariance, universal Hadamard maximality iff
    (`M` commutes with all gate masks iff `M` is diagonal), non-diagonal witness, SiLU `gate`
    strict-monotone non-homogeneity obstruction (+ concrete rational sigmoid witness), and
    shared pre-linear RMSNorm absorption + multi-branch rigidity & Pareto-conflict inequality.
  - Family 4: Full Transformer block composition (with abstract congruent `normFn` and
    coupled softmax-congruence corollary) & full 9/9-field `BlockEq` group-action laws
    (`id`, `inv`, `comp`), exact arbitrary-dimension Lagrange/Cauchy-Schwarz `V -> O`
    distortion identity (under orthogonal `U`-neutrality, forcing `n >= 2`), closed-form
    `D^* = Sigma^{1/4} |W_O|^{-1/2}` strict dominance over orthogonal `R_2` (`O(d_h)`),
    concrete `64 < 289` witness, and `Q <-> K` RoPE scale strict dominance over `SO(2)`.

Note on scope: algebraic maximality is proved component-wise (`rope_centralizer_iff`,
`rope_sylvester_cross_plane_obstruction`, `swiglu_hadamard_maximality_iff`,
`silu_gate_homogeneity_obstruction`, `gqa_broadcast_rigidity`, `pre_rmsnorm_branch_rigidity`,
and QK-Norm obstructions) rather than as a joint cross-layer uniqueness theorem.

Zero Mathlib, zero external packages, zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool` / `Lean.trustCompiler`, zero `grind`.
-/

/-! ## Section 1: Elementary `Int` & Exact Rational (`QRat`) Field + Finite Sums + Matrices -/

private theorem ite_of_true {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_of_false {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hprod : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hprod
    exact hprod

theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have hneg : 0 < -a := by omega
    have hprod : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    rw [Int.neg_mul_neg] at hprod
    exact hprod

theorem int_mul_eq_zero_iff (a b : Int) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · have hp : 0 < (a * b) * (a * b) := by
          have hm := Int.mul_pos (int_sq_pos_of_ne_zero ha) (int_sq_pos_of_ne_zero hb)
          have heq : (a * b) * (a * b) = (a * a) * (b * b) := by
            rw [Int.mul_assoc, Int.mul_left_comm b a b, ← Int.mul_assoc]
          rw [heq]
          exact hm
        rw [h] at hp
        omega
  · intro h
    cases h with
    | inl ha => rw [ha, Int.zero_mul]
    | inr hb => rw [hb, Int.mul_zero]

theorem int_mul_cancel_right {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  have hdisj := (int_mul_eq_zero_iff (a - b) c).mp hsub
  cases hdisj with
  | inl hab => omega
  | inr hc0 => exact absurd hc0 hc

theorem int_mul_le_mul_of_pos_right {a b c : Int} (h : a ≤ b) (hc : 0 < c) : a * c ≤ b * c := by
  have hsub : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul] at hsub
  omega

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hsub : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  rw [Int.sub_mul] at hsub
  omega

theorem int_le_of_mul_le_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul := int_mul_lt_mul_of_pos_right hlt hc
    omega

theorem int_lt_of_mul_lt_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul := int_mul_le_mul_of_pos_right hle hc
    omega

structure QRat where
  num : Int
  den : Int
  den_pos : 0 < den

def qZero : QRat := ⟨0, 1, by omega⟩
def qOne : QRat := ⟨1, 1, by omega⟩
def qOfInt (n : Int) : QRat := ⟨n, 1, by omega⟩

def qNeg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def qAdd (a b : QRat) : QRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qSub (a b : QRat) : QRat := qAdd a (qNeg b)

def qMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def qSq (a : QRat) : QRat := qMul a a

def qEq (a b : QRat) : Prop := a.num * b.den = b.num * a.den
def qLe (a b : QRat) : Prop := a.num * b.den ≤ b.num * a.den
def qLt (a b : QRat) : Prop := a.num * b.den < b.num * a.den
def qNonneg (a : QRat) : Prop := 0 ≤ a.num
def qPos (a : QRat) : Prop := 0 < a.num

def qInv (a : QRat) (hne : ¬ qEq a qZero) : QRat :=
  if hpos : 0 < a.num then
    ⟨a.den, a.num, hpos⟩
  else
    ⟨-a.den, -a.num, by
      have hnz : a.num ≠ 0 := by
        intro hz
        apply hne
        show a.num * 1 = 0 * a.den
        rw [hz, Int.zero_mul, Int.zero_mul]
      omega⟩

theorem qEq_refl (a : QRat) : qEq a a := rfl

theorem qEq_symm {a b : QRat} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : QRat} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  apply int_mul_cancel_right hbne
  calc
    a.num * c.den * b.den = (a.num * b.den) * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = c.num * a.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]

theorem qEq_zero_iff (a : QRat) : qEq a qZero ↔ a.num = 0 := by
  constructor
  · intro h
    change a.num * 1 = 0 * a.den at h
    rw [Int.mul_one, Int.zero_mul] at h
    exact h
  · intro h
    change a.num * 1 = 0 * a.den
    rw [h, Int.zero_mul, Int.zero_mul]

theorem qEq_neg_congr {a b : QRat} (h : qEq a b) : qEq (qNeg a) (qNeg b) := by
  change (-a.num) * b.den = (-b.num) * a.den
  rw [Int.neg_mul, Int.neg_mul, h]

theorem qEq_add_congr {a1 a2 b1 b2 : QRat} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qAdd a1 b1) (qAdd a2 b2) := by
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm b1.den a2.den b2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den b1.den,
            ← Int.mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den a2.den,
            ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den a1.den,
            ← Int.mul_assoc, Int.mul_comm b1.den a1.den]
  rw [h1, h2]

theorem qEq_sub_congr {a1 a2 b1 b2 : QRat} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qSub a1 b1) (qSub a2 b2) :=
  qEq_add_congr ha (qEq_neg_congr hb)

theorem qEq_mul_congr {a1 a2 b1 b2 : QRat} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qMul a1 b1) (qMul a2 b2) := by
  change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
  calc
    (a1.num * b1.num) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.num * b2.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm b1.num a2.den b2.den, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm a1.den b2.num b1.den, ← Int.mul_assoc]

theorem qAdd_comm (a b : QRat) : qEq (qAdd a b) (qAdd b a) := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem qAdd_assoc (a b c : QRat) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
         (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
         ((a.den * b.den) * c.den)
  have hden : a.den * (b.den * c.den) = (a.den * b.den) * c.den := (Int.mul_assoc _ _ _).symm
  rw [hden]
  apply congrArg (fun x => x * (a.den * b.den * c.den))
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
      Int.mul_left_comm b.num a.den c.den, Int.mul_comm a.den (b.num * c.den),
      Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den,
      ← Int.mul_assoc b.num c.den a.den, Int.add_assoc]

theorem qAdd_zero (a : QRat) : qEq (qAdd a qZero) a := by
  change (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  rw [Int.mul_one, Int.zero_mul, Int.add_zero, Int.mul_one]

theorem qZero_add (a : QRat) : qEq (qAdd qZero a) a :=
  qEq_trans (qAdd_comm qZero a) (qAdd_zero a)

theorem qAdd_neg_cancel (a : QRat) : qEq (qAdd a (qNeg a)) qZero := by
  change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem qNeg_neg (a : QRat) : qEq (qNeg (qNeg a)) a := by
  change (- -a.num) * a.den = a.num * a.den
  rw [Int.neg_neg]

theorem qMul_comm (a b : QRat) : qEq (qMul a b) (qMul b a) := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem qMul_assoc (a b c : QRat) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem qMul_one (a : QRat) : qEq (qMul a qOne) a := by
  change (a.num * 1) * a.den = a.num * (a.den * 1)
  rw [Int.mul_one, Int.mul_one]

theorem qOne_mul (a : QRat) : qEq (qMul qOne a) a :=
  qEq_trans (qMul_comm qOne a) (qMul_one a)

theorem qMul_zero (a : QRat) : qEq (qMul a qZero) qZero := by
  change (a.num * 0) * 1 = 0 * (a.den * 1)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem qZero_mul (a : QRat) : qEq (qMul qZero a) qZero :=
  qEq_trans (qMul_comm qZero a) (qMul_zero a)

theorem qMul_neg (a b : QRat) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := by
  change (a.num * -b.num) * (a.den * b.den) = -(a.num * b.num) * (a.den * b.den)
  rw [Int.mul_neg]

theorem qNeg_mul (a b : QRat) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) := by
  change ((-a.num) * b.num) * (a.den * b.den) = -(a.num * b.num) * (a.den * b.den)
  rw [Int.neg_mul]

theorem qMul_add (a b c : QRat) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  change (a.num * (b.num * c.den + c.num * b.den)) * (a.den * b.den * (a.den * c.den)) =
         (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) *
         (a.den * (b.den * c.den))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
    calc
      a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den))
          = (a.num * b.num) * (c.den * (a.den * b.den * (a.den * c.den))) := by
            rw [← Int.mul_assoc a.num b.num c.den, Int.mul_assoc (a.num * b.num)]
      _ = (a.num * b.num) * ((a.den * c.den) * (a.den * (b.den * c.den))) := by
            apply congrArg (fun x => (a.num * b.num) * x)
            calc
              c.den * (a.den * b.den * (a.den * c.den))
                  = (a.den * c.den) * (c.den * (a.den * b.den)) := by
                    rw [Int.mul_comm (a.den * b.den) (a.den * c.den),
                        Int.mul_left_comm c.den (a.den * c.den) (a.den * b.den)]
              _ = (a.den * c.den) * (a.den * (b.den * c.den)) := by
                    apply congrArg (fun x => (a.den * c.den) * x)
                    rw [Int.mul_comm c.den (a.den * b.den), Int.mul_assoc]
      _ = a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
            rw [← Int.mul_assoc]
  have h2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
    calc
      a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den))
          = (a.num * c.num) * (b.den * (a.den * b.den * (a.den * c.den))) := by
            rw [← Int.mul_assoc a.num c.num b.den, Int.mul_assoc (a.num * c.num)]
      _ = (a.num * c.num) * ((a.den * b.den) * (a.den * (b.den * c.den))) := by
            apply congrArg (fun x => (a.num * c.num) * x)
            calc
              b.den * (a.den * b.den * (a.den * c.den))
                  = (a.den * b.den) * (b.den * (a.den * c.den)) := by
                    rw [Int.mul_left_comm b.den (a.den * b.den) (a.den * c.den)]
              _ = (a.den * b.den) * (a.den * (b.den * c.den)) := by
                    apply congrArg (fun x => (a.den * b.den) * x)
                    rw [Int.mul_left_comm b.den a.den c.den]
      _ = a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
            rw [← Int.mul_assoc]
  rw [h1, h2]

theorem qAdd_mul (a b c : QRat) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  exact qEq_trans (qMul_comm (qAdd a b) c)
    (qEq_trans (qMul_add c a b) (qEq_add_congr (qMul_comm c a) (qMul_comm c b)))

theorem qMul_inv_cancel (a : QRat) (hne : ¬ qEq a qZero) : qEq (qMul a (qInv a hne)) qOne := by
  unfold qInv
  split
  · change (a.num * a.den) * 1 = 1 * (a.den * a.num)
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  · change (a.num * -a.den) * 1 = 1 * (a.den * -a.num)
    rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem qInv_mul_cancel (a : QRat) (hne : ¬ qEq a qZero) : qEq (qMul (qInv a hne) a) qOne :=
  qEq_trans (qMul_comm (qInv a hne) a) (qMul_inv_cancel a hne)

theorem qMul_eq_zero_iff (a b : QRat) : qEq (qMul a b) qZero ↔ qEq a qZero ∨ qEq b qZero := by
  rw [qEq_zero_iff, qEq_zero_iff, qEq_zero_iff]
  exact int_mul_eq_zero_iff a.num b.num

theorem qEq_iff_sub_zero (a b : QRat) : qEq a b ↔ qEq (qSub a b) qZero := by
  rw [qEq_zero_iff]
  change a.num * b.den = b.num * a.den ↔ a.num * b.den + (-b.num) * a.den = 0
  rw [Int.neg_mul]
  constructor
  · intro h; omega
  · intro h; omega

theorem qLe_congr {a1 a2 b1 b2 : QRat} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qLe a1 b1 ↔ qLe a2 b2 := by
  have hd1 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
  have hd2 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
  have hL : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm b1.den a2.den b2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den b1.den,
            ← Int.mul_assoc]
  have hR : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den a2.den,
            ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den a1.den,
            ← Int.mul_assoc, Int.mul_comm b1.den a1.den]
  constructor
  · intro h
    have hmul := int_mul_le_mul_of_pos_right h hd2
    rw [hL, hR] at hmul
    exact int_le_of_mul_le_mul_pos_right hd1 hmul
  · intro h
    have hmul := int_mul_le_mul_of_pos_right h hd1
    rw [← hL, ← hR] at hmul
    exact int_le_of_mul_le_mul_pos_right hd2 hmul

theorem qLt_congr {a1 a2 b1 b2 : QRat} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qLt a1 b1 ↔ qLt a2 b2 := by
  have hd1 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
  have hd2 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
  have hL : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm b1.den a2.den b2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den b1.den,
            ← Int.mul_assoc]
  have hR : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
        rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den a2.den,
            ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
        rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den a1.den,
            ← Int.mul_assoc, Int.mul_comm b1.den a1.den]
  constructor
  · intro h
    have hmul := int_mul_lt_mul_of_pos_right h hd2
    rw [hL, hR] at hmul
    exact int_lt_of_mul_lt_mul_pos_right hd1 hmul
  · intro h
    have hmul := int_mul_lt_mul_of_pos_right h hd1
    rw [← hL, ← hR] at hmul
    exact int_lt_of_mul_lt_mul_pos_right hd2 hmul

theorem qLe_iff_sub_nonneg (a b : QRat) : qLe a b ↔ qNonneg (qSub b a) := by
  change a.num * b.den ≤ b.num * a.den ↔ 0 ≤ b.num * a.den + (-a.num) * b.den
  rw [Int.neg_mul]
  constructor
  · intro h; omega
  · intro h; omega

theorem qLt_iff_sub_pos (a b : QRat) : qLt a b ↔ qPos (qSub b a) := by
  change a.num * b.den < b.num * a.den ↔ 0 < b.num * a.den + (-a.num) * b.den
  rw [Int.neg_mul]
  constructor
  · intro h; omega
  · intro h; omega

theorem qNonneg_congr {a b : QRat} (h : qEq a b) : qNonneg a ↔ qNonneg b := by
  have h1 : qLe qZero a ↔ qLe qZero b := qLe_congr (qEq_refl qZero) h
  constructor
  · intro ha
    have hz : qLe qZero a := by
      change 0 * a.den ≤ a.num * 1
      rw [Int.zero_mul, Int.mul_one]
      exact ha
    have hzb := h1.mp hz
    change 0 * b.den ≤ b.num * 1 at hzb
    rw [Int.zero_mul, Int.mul_one] at hzb
    exact hzb
  · intro hb
    have hz : qLe qZero b := by
      change 0 * b.den ≤ b.num * 1
      rw [Int.zero_mul, Int.mul_one]
      exact hb
    have hza := h1.mpr hz
    change 0 * a.den ≤ a.num * 1 at hza
    rw [Int.zero_mul, Int.mul_one] at hza
    exact hza

theorem qPos_congr {a b : QRat} (h : qEq a b) : qPos a ↔ qPos b := by
  have h1 : qLt qZero a ↔ qLt qZero b := qLt_congr (qEq_refl qZero) h
  constructor
  · intro ha
    have hz : qLt qZero a := by
      change 0 * a.den < a.num * 1
      rw [Int.zero_mul, Int.mul_one]
      exact ha
    have hzb := h1.mp hz
    change 0 * b.den < b.num * 1 at hzb
    rw [Int.zero_mul, Int.mul_one] at hzb
    exact hzb
  · intro hb
    have hz : qLt qZero b := by
      change 0 * b.den < b.num * 1
      rw [Int.zero_mul, Int.mul_one]
      exact hb
    have hza := h1.mpr hz
    change 0 * a.den < a.num * 1 at hza
    rw [Int.zero_mul, Int.mul_one] at hza
    exact hza

theorem qSq_nonneg (a : QRat) : qNonneg (qSq a) := int_sq_nonneg a.num

theorem qSq_pos_of_ne_zero {a : QRat} (hne : ¬ qEq a qZero) : qPos (qSq a) := by
  have hnz : a.num ≠ 0 := fun hz => hne ((qEq_zero_iff a).mpr hz)
  exact int_sq_pos_of_ne_zero hnz

theorem qNonneg_add {a b : QRat} (ha : qNonneg a) (hb : qNonneg b) : qNonneg (qAdd a b) := by
  change 0 ≤ a.num * b.den + b.num * a.den
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by have := b.den_pos; omega)
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by have := a.den_pos; omega)
  omega

theorem qPos_add_of_nonneg_pos {a b : QRat} (ha : qNonneg a) (hb : qPos b) : qPos (qAdd a b) := by
  change 0 < a.num * b.den + b.num * a.den
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (by have := b.den_pos; omega)
  have h2 : 0 < b.num * a.den := Int.mul_pos hb a.den_pos
  omega

theorem qPos_add_of_pos_nonneg {a b : QRat} (ha : qPos a) (hb : qNonneg b) : qPos (qAdd a b) := by
  change 0 < a.num * b.den + b.num * a.den
  have h1 : 0 < a.num * b.den := Int.mul_pos ha b.den_pos
  have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb (by have := a.den_pos; omega)
  omega

theorem qPos_mul {a b : QRat} (ha : qPos a) (hb : qPos b) : qPos (qMul a b) :=
  Int.mul_pos ha hb

theorem qNonneg_mul {a b : QRat} (ha : qNonneg a) (hb : qNonneg b) : qNonneg (qMul a b) :=
  Int.mul_nonneg ha hb

theorem qPos_of_ne_zero_add_sq {a b : QRat} (h : ¬ qEq a qZero ∨ ¬ qEq b qZero) :
    qPos (qAdd (qSq a) (qSq b)) := by
  cases h with
  | inl ha => exact qPos_add_of_pos_nonneg (qSq_pos_of_ne_zero ha) (qSq_nonneg b)
  | inr hb => exact qPos_add_of_nonneg_pos (qSq_nonneg a) (qSq_pos_of_ne_zero hb)

theorem qNe_zero_of_pos {a : QRat} (h : qPos a) : ¬ qEq a qZero := by
  intro hz
  have h0 := (qEq_zero_iff a).mp hz
  change 0 < a.num at h
  omega

/-! ### Finite Sums `sumFin` and Arbitrary-Dimension Matrix Algebra over `QRat` -/

def sumFin : (n : Nat) → (Fin n → QRat) → QRat
  | 0, _ => qZero
  | n + 1, f => qAdd (sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_congr (n : Nat) (f g : Fin n → QRat) (h : ∀ i, qEq (f i) (g i)) :
    qEq (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ n ih =>
    exact qEq_add_congr (ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_zero (n : Nat) : qEq (sumFin n (fun _ => qZero)) qZero := by
  induction n with
  | zero => exact qEq_refl qZero
  | succ n ih => exact qEq_trans (qEq_add_congr ih (qEq_refl qZero)) (qAdd_zero qZero)

theorem sumFin_add (n : Nat) (f g : Fin n → QRat) :
    qEq (sumFin n (fun i => qAdd (f i) (g i))) (qAdd (sumFin n f) (sumFin n g)) := by
  induction n with
  | zero => exact qEq_symm (qAdd_zero qZero)
  | succ n ih =>
    let sf := sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    have h1 : qEq (sumFin (n + 1) (fun i => qAdd (f i) (g i)))
                  (qAdd (qAdd sf sg) (qAdd fn gn)) :=
      qEq_add_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (qEq_refl _)
    have h2 : qEq (qAdd (qAdd sf sg) (qAdd fn gn)) (qAdd (qAdd sf fn) (qAdd sg gn)) := by
      have s1 := qAdd_assoc sf sg (qAdd fn gn)
      have s2 := qEq_add_congr (qEq_refl sf) (qEq_symm (qAdd_assoc sg fn gn))
      have s3 := qEq_add_congr (qEq_refl sf) (qEq_add_congr (qAdd_comm sg fn) (qEq_refl gn))
      have s4 := qEq_add_congr (qEq_refl sf) (qAdd_assoc fn sg gn)
      have s5 := qEq_symm (qAdd_assoc sf fn (qAdd sg gn))
      exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qEq_trans s4 s5)))
    exact qEq_trans h1 h2

theorem sumFin_mul_left (n : Nat) (c : QRat) (f : Fin n → QRat) :
    qEq (sumFin n (fun i => qMul c (f i))) (qMul c (sumFin n f)) := by
  induction n with
  | zero => exact qEq_symm (qMul_zero c)
  | succ n ih =>
    have h1 := qEq_add_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (qEq_refl (qMul c (f ⟨n, Nat.lt_succ_self n⟩)))
    exact qEq_trans h1 (qEq_symm (qMul_add c _ _))

theorem sumFin_mul_right (n : Nat) (f : Fin n → QRat) (c : QRat) :
    qEq (sumFin n (fun i => qMul (f i) c)) (qMul (sumFin n f) c) := by
  have h1 := sumFin_congr n (fun i => qMul (f i) c) (fun i => qMul c (f i)) (fun i => qMul_comm _ _)
  exact qEq_trans h1 (qEq_trans (sumFin_mul_left n c f) (qMul_comm c _))

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → QRat) :
    qEq (sumFin m (fun i => sumFin n (fun j => f i j)))
        (sumFin n (fun j => sumFin m (fun i => f i j))) := by
  induction m with
  | zero => exact qEq_symm (sumFin_zero n)
  | succ m ih =>
    have h1 := qEq_add_congr
      (ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
      (qEq_refl (sumFin n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)))
    exact qEq_trans h1 (qEq_symm (sumFin_add n _ _))

theorem sumFin_nonneg (n : Nat) (f : Fin n → QRat) (h : ∀ i, qNonneg (f i)) :
    qNonneg (sumFin n f) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    exact qNonneg_add (ih _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_pos_of_exists_pos (n : Nat) (f : Fin n → QRat)
    (hnn : ∀ i, qNonneg (f i)) (k : Fin n) (hk : qPos (f k)) : qPos (sumFin n f) := by
  induction n with
  | zero => exact absurd k.isLt (Nat.not_lt_zero k.val)
  | succ n ih =>
    by_cases heq : k.val = n
    · have hfk : f ⟨n, Nat.lt_succ_self n⟩ = f k := by
        apply congrArg f
        exact Fin.ext heq.symm
      have hpos : qPos (f ⟨n, Nat.lt_succ_self n⟩) := by rw [hfk]; exact hk
      exact qPos_add_of_nonneg_pos
        (sumFin_nonneg n _ (fun i => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) hpos
    · have hlt : k.val < n := by omega
      have hpos := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hlt⟩ hk
      exact qPos_add_of_pos_nonneg hpos (hnn ⟨n, Nat.lt_succ_self n⟩)

def deltaQ (i j : Nat) : QRat := if i = j then qOne else qZero

theorem sumFin_delta_left (n : Nat) (k : Fin n) (f : Fin n → QRat) :
    qEq (sumFin n (fun j => qMul (deltaQ k.val j.val) (f j))) (f k) := by
  induction n with
  | zero => exact absurd k.isLt (Nat.not_lt_zero k.val)
  | succ n ih =>
    by_cases hkn : k.val = n
    · have hhead : qEq (sumFin n (fun i => qMul (deltaQ k.val i.val)
          (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) qZero := by
        have hcongr : qEq (sumFin n (fun i => qMul (deltaQ k.val i.val)
            (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) (sumFin n (fun _ => qZero)) := by
          apply sumFin_congr
          intro i
          have hne : k.val ≠ i.val := by omega
          unfold deltaQ
          split
          · contradiction
          · exact qZero_mul _
        exact qEq_trans hcongr (sumFin_zero n)
      have hlast : qEq (qMul (deltaQ k.val n) (f ⟨n, Nat.lt_succ_self n⟩)) (f k) := by
        have hfk : f ⟨n, Nat.lt_succ_self n⟩ = f k := congrArg f (Fin.ext hkn.symm)
        unfold deltaQ
        split
        · rw [hfk]
          exact qOne_mul (f k)
        · contradiction
      exact qEq_trans (qEq_add_congr hhead hlast) (qZero_add (f k))
    · have hlt : k.val < n := by omega
      have hhead := ih ⟨k.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hlast : qEq (qMul (deltaQ k.val n) (f ⟨n, Nat.lt_succ_self n⟩)) qZero := by
        unfold deltaQ
        split
        · contradiction
        · exact qZero_mul _
      exact qEq_trans (qEq_add_congr hhead hlast) (qAdd_zero (f k))

theorem sumFin_delta_right (n : Nat) (k : Fin n) (f : Fin n → QRat) :
    qEq (sumFin n (fun j => qMul (f j) (deltaQ j.val k.val))) (f k) := by
  have hcongr : qEq (sumFin n (fun j => qMul (f j) (deltaQ j.val k.val)))
                    (sumFin n (fun j => qMul (deltaQ k.val j.val) (f j))) := by
    apply sumFin_congr
    intro j
    have hd : deltaQ j.val k.val = deltaQ k.val j.val := by
      unfold deltaQ
      by_cases h : j.val = k.val
      · rw [ite_of_true h, ite_of_true h.symm]
      · have h2 : k.val ≠ j.val := fun e => h e.symm
        rw [ite_of_false h, ite_of_false h2]
    rw [hd]
    exact qMul_comm _ _
  exact qEq_trans hcongr (sumFin_delta_left n k f)

def VecEq (n : Nat) (u v : Fin n → QRat) : Prop := ∀ i, qEq (u i) (v i)
def MatEq (m n : Nat) (A B : Fin m → Fin n → QRat) : Prop := ∀ i j, qEq (A i j) (B i j)

def eyeMat (n : Nat) : Fin n → Fin n → QRat := fun i j => deltaQ i.val j.val
def diagMat (n : Nat) (d : Fin n → QRat) : Fin n → Fin n → QRat :=
  fun i j => qMul (d i) (deltaQ i.val j.val)
def matTranspose (m n : Nat) (A : Fin m → Fin n → QRat) : Fin n → Fin m → QRat :=
  fun j i => A i j

def matVecMul (m n : Nat) (A : Fin m → Fin n → QRat) (x : Fin n → QRat) : Fin m → QRat :=
  fun i => sumFin n (fun j => qMul (A i j) (x j))

def matMul (m k n : Nat) (A : Fin m → Fin k → QRat) (B : Fin k → Fin n → QRat) :
    Fin m → Fin n → QRat :=
  fun i j => sumFin k (fun t => qMul (A i t) (B t j))

theorem matVecMul_congr (m n : Nat) {A1 A2 : Fin m → Fin n → QRat} {x1 x2 : Fin n → QRat}
    (hA : MatEq m n A1 A2) (hx : VecEq n x1 x2) :
    VecEq m (matVecMul m n A1 x1) (matVecMul m n A2 x2) := by
  intro i
  exact sumFin_congr n _ _ (fun j => qEq_mul_congr (hA i j) (hx j))

theorem matMul_congr (m k n : Nat) {A1 A2 : Fin m → Fin k → QRat} {B1 B2 : Fin k → Fin n → QRat}
    (hA : MatEq m k A1 A2) (hB : MatEq k n B1 B2) :
    MatEq m n (matMul m k n A1 B1) (matMul m k n A2 B2) := by
  intro i j
  exact sumFin_congr k _ _ (fun t => qEq_mul_congr (hA i t) (hB t j))

theorem matVecMul_assoc (m k n : Nat) (A : Fin m → Fin k → QRat)
    (B : Fin k → Fin n → QRat) (x : Fin n → QRat) :
    VecEq m (matVecMul m n (matMul m k n A B) x) (matVecMul m k A (matVecMul k n B x)) := by
  intro i
  have h1 : qEq (sumFin n (fun j => qMul (sumFin k (fun t => qMul (A i t) (B t j))) (x j)))
                (sumFin n (fun j => sumFin k (fun t => qMul (qMul (A i t) (B t j)) (x j)))) :=
    sumFin_congr n _ _ (fun j => qEq_symm (sumFin_mul_right k _ (x j)))
  have h2 := sumFin_swap n k (fun j t => qMul (qMul (A i t) (B t j)) (x j))
  have h3 : qEq (sumFin k (fun t => sumFin n (fun j => qMul (qMul (A i t) (B t j)) (x j))))
                (sumFin k (fun t => sumFin n (fun j => qMul (A i t) (qMul (B t j) (x j))))) :=
    sumFin_congr k _ _ (fun t => sumFin_congr n _ _ (fun j => qMul_assoc _ _ _))
  have h4 : qEq (sumFin k (fun t => sumFin n (fun j => qMul (A i t) (qMul (B t j) (x j)))))
                (sumFin k (fun t => qMul (A i t) (sumFin n (fun j => qMul (B t j) (x j))))) :=
    sumFin_congr k _ _ (fun t => sumFin_mul_left n (A i t) _)
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))

theorem matMul_assoc (m k p n : Nat) (A : Fin m → Fin k → QRat)
    (B : Fin k → Fin p → QRat) (C : Fin p → Fin n → QRat) :
    MatEq m n (matMul m p n (matMul m k p A B) C) (matMul m k n A (matMul k p n B C)) := by
  intro i j
  exact matVecMul_assoc m k p A B (fun t => C t j) i

theorem matVecMul_eye (n : Nat) (x : Fin n → QRat) :
    VecEq n (matVecMul n n (eyeMat n) x) x := by
  intro i
  exact sumFin_delta_left n i x

theorem matMul_eye_left (m n : Nat) (A : Fin m → Fin n → QRat) :
    MatEq m n (matMul m m n (eyeMat m) A) A := by
  intro i j
  exact sumFin_delta_left m i (fun t => A t j)

theorem matMul_eye_right (m n : Nat) (A : Fin m → Fin n → QRat) :
    MatEq m n (matMul m n n A (eyeMat n)) A := by
  intro i j
  exact sumFin_delta_right n j (fun t => A i t)

theorem matVecMul_lincomb (m n T : Nat) (A : Fin m → Fin n → QRat)
    (alpha : Fin T → QRat) (V : Fin T → Fin n → QRat) :
    VecEq m (matVecMul m n A (fun j => sumFin T (fun t => qMul (alpha t) (V t j))))
            (fun i => sumFin T (fun t => qMul (alpha t) (matVecMul m n A (V t) i))) := by
  intro i
  have h1 : qEq (sumFin n (fun j => qMul (A i j) (sumFin T (fun t => qMul (alpha t) (V t j)))))
                (sumFin n (fun j => sumFin T (fun t => qMul (A i j) (qMul (alpha t) (V t j))))) :=
    sumFin_congr n _ _ (fun j => qEq_symm (sumFin_mul_left T (A i j) _))
  have h2 := sumFin_swap n T (fun j t => qMul (A i j) (qMul (alpha t) (V t j)))
  have h3 : qEq (sumFin T (fun t => sumFin n (fun j => qMul (A i j) (qMul (alpha t) (V t j)))))
                (sumFin T (fun t => sumFin n (fun j => qMul (alpha t) (qMul (A i j) (V t j))))) := by
    apply sumFin_congr
    intro t
    apply sumFin_congr
    intro j
    exact qEq_trans (qEq_symm (qMul_assoc _ _ _))
      (qEq_trans (qEq_mul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
  have h4 : qEq (sumFin T (fun t => sumFin n (fun j => qMul (alpha t) (qMul (A i j) (V t j)))))
                (sumFin T (fun t => qMul (alpha t) (sumFin n (fun j => qMul (A i j) (V t j))))) :=
    sumFin_congr T _ _ (fun t => sumFin_mul_left n (alpha t) _)
  exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 h4))

theorem matVecMul_diag (n : Nat) (d x : Fin n → QRat) :
    VecEq n (matVecMul n n (diagMat n d) x) (fun i => qMul (d i) (x i)) := by
  intro i
  have h1 : qEq (sumFin n (fun j => qMul (qMul (d i) (deltaQ i.val j.val)) (x j)))
                (sumFin n (fun j => qMul (d i) (qMul (deltaQ i.val j.val) (x j)))) :=
    sumFin_congr n _ _ (fun j => qMul_assoc _ _ _)
  exact qEq_trans h1 (qEq_trans (sumFin_mul_left n (d i) _)
    (qEq_mul_congr (qEq_refl (d i)) (sumFin_delta_left n i x)))

theorem matMul_diag_left (m n : Nat) (d : Fin m → QRat) (A : Fin m → Fin n → QRat) :
    MatEq m n (matMul m m n (diagMat m d) A) (fun i j => qMul (d i) (A i j)) := by
  intro i j
  exact matVecMul_diag m d (fun t => A t j) i

theorem matMul_diag_right (m n : Nat) (A : Fin m → Fin n → QRat) (d : Fin n → QRat) :
    MatEq m n (matMul m n n A (diagMat n d)) (fun i j => qMul (A i j) (d j)) := by
  intro i j
  have h1 : qEq (sumFin n (fun t => qMul (A i t) (qMul (d t) (deltaQ t.val j.val))))
                (sumFin n (fun t => qMul (qMul (A i t) (d t)) (deltaQ t.val j.val))) :=
    sumFin_congr n _ _ (fun t => qEq_symm (qMul_assoc _ _ _))
  exact qEq_trans h1 (sumFin_delta_right n j (fun t => qMul (A i t) (d t)))

theorem matMul_diag_inv (n : Nat) (d d_inv : Fin n → QRat)
    (hinv : ∀ i, qEq (qMul (d i) (d_inv i)) qOne) :
    MatEq n n (matMul n n n (diagMat n d) (diagMat n d_inv)) (eyeMat n) := by
  intro i j
  have h1 := matMul_diag_left n n d (diagMat n d_inv) i j
  have h2 : qEq (qMul (d i) (qMul (d_inv i) (deltaQ i.val j.val)))
                (qMul (qMul (d i) (d_inv i)) (deltaQ i.val j.val)) :=
    qEq_symm (qMul_assoc _ _ _)
  have h3 : qEq (qMul (qMul (d i) (d_inv i)) (deltaQ i.val j.val)) (deltaQ i.val j.val) :=
    qEq_trans (qEq_mul_congr (hinv i) (qEq_refl _)) (qOne_mul _)
  exact qEq_trans h1 (qEq_trans h2 h3)

/-! ## Section 2 (Theorem Family 1): GQA `V -> O` Full `GL(d_h)` Zero-Op Gauge & Rigidity -/

def gqaHeadOutput (d_model d_h seq : Nat)
    (W_V : Fin d_h → Fin d_model → QRat)
    (W_O : Fin d_model → Fin d_h → QRat)
    (alpha : Fin seq → QRat)
    (X : Fin seq → Fin d_model → QRat) : Fin d_model → QRat :=
  matVecMul d_model d_h W_O
    (fun j => sumFin seq (fun t => qMul (alpha t) (matVecMul d_h d_model W_V (X t) j)))

def gqaAttentionOutput (d_model d_h seq n_q n_kv : Nat)
    (kvOf : Fin n_q → Fin n_kv)
    (W_V : Fin n_kv → Fin d_h → Fin d_model → QRat)
    (W_O : Fin n_q → Fin d_model → Fin d_h → QRat)
    (alpha : Fin n_q → Fin seq → QRat)
    (X : Fin seq → Fin d_model → QRat) : Fin d_model → QRat :=
  fun i => sumFin n_q (fun r => gqaHeadOutput d_model d_h seq (W_V (kvOf r)) (W_O r) (alpha r) X i)

theorem gqa_head_gl_invariance (d_model d_h seq : Nat)
    (W_V : Fin d_h → Fin d_model → QRat)
    (W_O : Fin d_model → Fin d_h → QRat)
    (M M_inv : Fin d_h → Fin d_h → QRat)
    (hinv : MatEq d_h d_h (matMul d_h d_h d_h M_inv M) (eyeMat d_h))
    (alpha : Fin seq → QRat)
    (X : Fin seq → Fin d_model → QRat) :
    VecEq d_model
      (gqaHeadOutput d_model d_h seq (matMul d_h d_h d_model M W_V)
        (matMul d_model d_h d_h W_O M_inv) alpha X)
      (gqaHeadOutput d_model d_h seq W_V W_O alpha X) := by
  intro i
  let vctx : Fin d_h → QRat :=
    fun j => sumFin seq (fun t => qMul (alpha t) (matVecMul d_h d_model W_V (X t) j))
  let vctx' : Fin d_h → QRat :=
    fun j => sumFin seq (fun t => qMul (alpha t)
      (matVecMul d_h d_model (matMul d_h d_h d_model M W_V) (X t) j))
  have hv_eq : VecEq d_h vctx' (matVecMul d_h d_h M vctx) := by
    intro j
    have hstep1 : qEq (vctx' j)
        (sumFin seq (fun t => qMul (alpha t) (matVecMul d_h d_h M (matVecMul d_h d_model W_V (X t)) j))) :=
      sumFin_congr seq _ _ (fun t => qEq_mul_congr (qEq_refl _) (matVecMul_assoc d_h d_h d_model M W_V (X t) j))
    exact qEq_trans hstep1 (qEq_symm (matVecMul_lincomb d_h d_h seq M alpha (fun t => matVecMul d_h d_model W_V (X t)) j))
  have h1 : qEq (matVecMul d_model d_h (matMul d_model d_h d_h W_O M_inv) vctx' i)
                (matVecMul d_model d_h (matMul d_model d_h d_h W_O M_inv) (matVecMul d_h d_h M vctx) i) :=
    matVecMul_congr d_model d_h (fun _ _ => qEq_refl _) hv_eq i
  have h2 := qEq_symm (matVecMul_assoc d_model d_h d_h (matMul d_model d_h d_h W_O M_inv) M vctx i)
  have h3 : MatEq d_model d_h (matMul d_model d_h d_h (matMul d_model d_h d_h W_O M_inv) M) W_O := by
    intro r c
    exact qEq_trans (matMul_assoc d_model d_h d_h d_h W_O M_inv M r c)
      (qEq_trans (matMul_congr d_model d_h d_h (fun _ _ => qEq_refl _) hinv r c)
        (matMul_eye_right d_model d_h W_O r c))
  have h4 := matVecMul_congr d_model d_h h3 (fun j => qEq_refl (vctx j)) i
  exact qEq_trans h1 (qEq_trans h2 h4)

theorem gqa_vo_gl_invariance (d_model d_h seq n_q n_kv : Nat)
    (kvOf : Fin n_q → Fin n_kv)
    (W_V : Fin n_kv → Fin d_h → Fin d_model → QRat)
    (W_O : Fin n_q → Fin d_model → Fin d_h → QRat)
    (M M_inv : Fin n_kv → Fin d_h → Fin d_h → QRat)
    (hinv : ∀ h, MatEq d_h d_h (matMul d_h d_h d_h (M_inv h) (M h)) (eyeMat d_h))
    (alpha : Fin n_q → Fin seq → QRat)
    (X : Fin seq → Fin d_model → QRat) :
    VecEq d_model
      (gqaAttentionOutput d_model d_h seq n_q n_kv kvOf
        (fun h => matMul d_h d_h d_model (M h) (W_V h))
        (fun r => matMul d_model d_h d_h (W_O r) (M_inv (kvOf r)))
        alpha X)
      (gqaAttentionOutput d_model d_h seq n_q n_kv kvOf W_V W_O alpha X) := by
  intro i
  exact sumFin_congr n_q _ _ (fun r =>
    gqa_head_gl_invariance d_model d_h seq (W_V (kvOf r)) (W_O r)
      (M (kvOf r)) (M_inv (kvOf r)) (hinv (kvOf r)) (alpha r) X i)

theorem matMul_ud_left_inv (d_h : Nat)
    (U : Fin d_h → Fin d_h → QRat)
    (d d_inv : Fin d_h → QRat)
    (horth : MatEq d_h d_h (matMul d_h d_h d_h (matTranspose d_h d_h U) U) (eyeMat d_h))
    (hdinv : ∀ j, qEq (qMul (d j) (d_inv j)) qOne) :
    MatEq d_h d_h
      (matMul d_h d_h d_h
        (matMul d_h d_h d_h (diagMat d_h d) (matTranspose d_h d_h U))
        (matMul d_h d_h d_h U (diagMat d_h d_inv)))
      (eyeMat d_h) := by
  intro i j
  have h1 := matMul_assoc d_h d_h d_h d_h (diagMat d_h d) (matTranspose d_h d_h U)
    (matMul d_h d_h d_h U (diagMat d_h d_inv)) i j
  have h2 : MatEq d_h d_h
      (matMul d_h d_h d_h (matTranspose d_h d_h U) (matMul d_h d_h d_h U (diagMat d_h d_inv)))
      (diagMat d_h d_inv) := by
    intro r c
    exact qEq_trans (qEq_symm (matMul_assoc d_h d_h d_h d_h (matTranspose d_h d_h U) U (diagMat d_h d_inv) r c))
      (qEq_trans (matMul_congr d_h d_h d_h horth (fun _ _ => qEq_refl _) r c)
        (matMul_eye_left d_h d_h (diagMat d_h d_inv) r c))
  have h3 := matMul_congr d_h d_h d_h (fun r c => qEq_refl (diagMat d_h d r c)) h2 i j
  have h4 := matMul_diag_inv d_h d d_inv hdinv i j
  exact qEq_trans h1 (qEq_trans h3 h4)

theorem gqa_vo_gl_ud_factorization_invariance (d_model d_h seq n_q n_kv : Nat)
    (kvOf : Fin n_q → Fin n_kv)
    (W_V : Fin n_kv → Fin d_h → Fin d_model → QRat)
    (W_O : Fin n_q → Fin d_model → Fin d_h → QRat)
    (U : Fin n_kv → Fin d_h → Fin d_h → QRat)
    (d d_inv : Fin n_kv → Fin d_h → QRat)
    (horth : ∀ h, MatEq d_h d_h (matMul d_h d_h d_h (matTranspose d_h d_h (U h)) (U h)) (eyeMat d_h))
    (hdinv : ∀ h j, qEq (qMul (d h j) (d_inv h j)) qOne)
    (alpha : Fin n_q → Fin seq → QRat)
    (X : Fin seq → Fin d_model → QRat) :
    VecEq d_model
      (gqaAttentionOutput d_model d_h seq n_q n_kv kvOf
        (fun h => matMul d_h d_h d_model (matMul d_h d_h d_h (U h) (diagMat d_h (d_inv h))) (W_V h))
        (fun r => matMul d_model d_h d_h (W_O r)
          (matMul d_h d_h d_h (diagMat d_h (d (kvOf r))) (matTranspose d_h d_h (U (kvOf r)))))
        alpha X)
      (gqaAttentionOutput d_model d_h seq n_q n_kv kvOf W_V W_O alpha X) :=
  gqa_vo_gl_invariance d_model d_h seq n_q n_kv kvOf W_V W_O
    (fun h => matMul d_h d_h d_h (U h) (diagMat d_h (d_inv h)))
    (fun h => matMul d_h d_h d_h (diagMat d_h (d h)) (matTranspose d_h d_h (U h)))
    (fun h => matMul_ud_left_inv d_h (U h) (d h) (d_inv h) (horth h) (hdinv h))
    alpha X

theorem gqa_broadcast_rigidity (d_h : Nat)
    (M N1 N2 M_inv : Fin d_h → Fin d_h → QRat)
    (hMinv : MatEq d_h d_h (matMul d_h d_h d_h M M_inv) (eyeMat d_h))
    (h1 : MatEq d_h d_h (matMul d_h d_h d_h N1 M) (eyeMat d_h))
    (h2 : MatEq d_h d_h (matMul d_h d_h d_h N2 M) (eyeMat d_h)) :
    MatEq d_h d_h N1 N2 := by
  intro i j
  have hN1 : qEq (N1 i j) (M_inv i j) := by
    have s1 := qEq_symm (matMul_eye_right d_h d_h N1 i j)
    have s2 := matMul_congr d_h d_h d_h (fun r c => qEq_refl (N1 r c)) (fun r c => qEq_symm (hMinv r c)) i j
    have s3 := qEq_symm (matMul_assoc d_h d_h d_h d_h N1 M M_inv i j)
    have s4 := matMul_congr d_h d_h d_h h1 (fun r c => qEq_refl (M_inv r c)) i j
    have s5 := matMul_eye_left d_h d_h M_inv i j
    exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qEq_trans s4 s5)))
  have hN2 : qEq (N2 i j) (M_inv i j) := by
    have s1 := qEq_symm (matMul_eye_right d_h d_h N2 i j)
    have s2 := matMul_congr d_h d_h d_h (fun r c => qEq_refl (N2 r c)) (fun r c => qEq_symm (hMinv r c)) i j
    have s3 := qEq_symm (matMul_assoc d_h d_h d_h d_h N2 M M_inv i j)
    have s4 := matMul_congr d_h d_h d_h h2 (fun r c => qEq_refl (M_inv r c)) i j
    have s5 := matMul_eye_left d_h d_h M_inv i j
    exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qEq_trans s4 s5)))
  exact qEq_trans hN1 (qEq_symm hN2)

theorem gqa_broadcast_obstruction_witness :
    ∃ (M N1 N2 : Fin 2 → Fin 2 → QRat),
      MatEq 2 2 (matMul 2 2 2 N1 M) (eyeMat 2) ∧
      ¬ MatEq 2 2 (matMul 2 2 2 N2 M) (eyeMat 2) := by
  let M : Fin 2 → Fin 2 → QRat := diagMat 2 (fun i => if i.val = 0 then qOfInt 2 else qOne)
  let N1 : Fin 2 → Fin 2 → QRat := diagMat 2 (fun i => if i.val = 0 then ⟨1, 2, by omega⟩ else qOne)
  let N2 : Fin 2 → Fin 2 → QRat := eyeMat 2
  refine ⟨M, N1, N2, ?_, ?_⟩
  · apply matMul_diag_inv
    intro i
    cases i with
    | mk v hv =>
      by_cases h0 : v = 0
      · rw [ite_of_true h0, ite_of_true h0]
        show (1 * 2) * 1 = 1 * (2 * 1)
        omega
      · rw [ite_of_false h0, ite_of_false h0]
        exact qMul_one qOne
  · intro heq
    have h00 := heq ⟨0, by omega⟩ ⟨0, by omega⟩
    have hleft := matMul_eye_left 2 2 M ⟨0, by omega⟩ ⟨0, by omega⟩
    have htr := qEq_trans (qEq_symm hleft) h00
    change (2 * 1) * 1 = 1 * (1 * 1) at htr
    omega

/-! ## Section 3 (Theorem Family 2): `Q <-> K` RoPE Centralizer `(C^*)^{d_h/2}` & QK-Norm -/

structure Vec2 where
  x0 : QRat
  x1 : QRat

structure Mat2 where
  a00 : QRat
  a01 : QRat
  a10 : QRat
  a11 : QRat

def vec2Eq (u v : Vec2) : Prop := qEq u.x0 v.x0 ∧ qEq u.x1 v.x1
def mat2Eq (A B : Mat2) : Prop :=
  qEq A.a00 B.a00 ∧ qEq A.a01 B.a01 ∧ qEq A.a10 B.a10 ∧ qEq A.a11 B.a11

def mat2Zero : Mat2 := ⟨qZero, qZero, qZero, qZero⟩
def mat2Eye : Mat2 := ⟨qOne, qZero, qZero, qOne⟩
def mat2J : Mat2 := ⟨qZero, qNeg qOne, qOne, qZero⟩
def rot2 (c s : QRat) : Mat2 := ⟨c, qNeg s, s, c⟩
def cstar (a b : QRat) : Mat2 := ⟨a, qNeg b, b, a⟩
def diag2 (g0 g1 : QRat) : Mat2 := ⟨g0, qZero, qZero, g1⟩

def mat2Transpose (A : Mat2) : Mat2 := ⟨A.a00, A.a10, A.a01, A.a11⟩

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨qAdd (qMul A.a00 B.a00) (qMul A.a01 B.a10),
   qAdd (qMul A.a00 B.a01) (qMul A.a01 B.a11),
   qAdd (qMul A.a10 B.a00) (qMul A.a11 B.a10),
   qAdd (qMul A.a10 B.a01) (qMul A.a11 B.a11)⟩

def mat2VecMul (A : Mat2) (v : Vec2) : Vec2 :=
  ⟨qAdd (qMul A.a00 v.x0) (qMul A.a01 v.x1),
   qAdd (qMul A.a10 v.x0) (qMul A.a11 v.x1)⟩

def dot2 (u v : Vec2) : QRat := qAdd (qMul u.x0 v.x0) (qMul u.x1 v.x1)
def normSq2 (u : Vec2) : QRat := dot2 u u

def cstarNormSq (a b : QRat) : QRat := qAdd (qSq a) (qSq b)

def cstarTransposeInv (a b : QRat) (hne : ¬ qEq (cstarNormSq a b) qZero) : Mat2 :=
  let invN := qInv (cstarNormSq a b) hne
  cstar (qMul invN a) (qMul invN b)

theorem qEq_of_add_cancel {x y z : QRat} (h : qEq (qAdd x z) (qAdd y z)) : qEq x y := by
  have hsub := qEq_sub_congr h (qEq_refl z)
  have hl : qEq (qSub (qAdd x z) z) x :=
    qEq_trans (qAdd_assoc x z (qNeg z))
      (qEq_trans (qEq_add_congr (qEq_refl x) (qAdd_neg_cancel z)) (qAdd_zero x))
  have hr : qEq (qSub (qAdd y z) z) y :=
    qEq_trans (qAdd_assoc y z (qNeg z))
      (qEq_trans (qEq_add_congr (qEq_refl y) (qAdd_neg_cancel z)) (qAdd_zero y))
  exact qEq_trans (qEq_symm hl) (qEq_trans hsub hr)

theorem qEq_mul_cancel_right {x y s : QRat} (hs : ¬ qEq s qZero) (h : qEq (qMul x s) (qMul y s)) :
    qEq x y := by
  have h1 := qEq_mul_congr h (qEq_refl (qInv s hs))
  have hl : qEq (qMul (qMul x s) (qInv s hs)) x :=
    qEq_trans (qMul_assoc x s (qInv s hs))
      (qEq_trans (qEq_mul_congr (qEq_refl x) (qMul_inv_cancel s hs)) (qMul_one x))
  have hr : qEq (qMul (qMul y s) (qInv s hs)) y :=
    qEq_trans (qMul_assoc y s (qInv s hs))
      (qEq_trans (qEq_mul_congr (qEq_refl y) (qMul_inv_cancel s hs)) (qMul_one y))
  exact qEq_trans (qEq_symm hl) (qEq_trans h1 hr)

theorem qEq_neg_iff {a b : QRat} : qEq (qNeg a) b ↔ qEq a (qNeg b) := by
  constructor
  · intro h
    exact qEq_trans (qEq_symm (qNeg_neg a)) (qEq_neg_congr h)
  · intro h
    exact qEq_trans (qEq_neg_congr h) (qNeg_neg b)

theorem gqa_vo_gl_non_orthogonal_witness :
    ∃ (M M_inv : Fin 2 → Fin 2 → QRat),
      MatEq 2 2 (matMul 2 2 2 M_inv M) (eyeMat 2) ∧
      MatEq 2 2 (matMul 2 2 2 M M_inv) (eyeMat 2) ∧
      ¬ MatEq 2 2 (matMul 2 2 2 (matTranspose 2 2 M) M) (eyeMat 2) := by
  let U : Fin 2 → Fin 2 → QRat := fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨3, 5, by omega⟩
    | 0, 1 => ⟨-4, 5, by omega⟩
    | 1, 0 => ⟨4, 5, by omega⟩
    | _, _ => ⟨3, 5, by omega⟩
  let d : Fin 2 → QRat := fun i => if i.val = 0 then qOfInt 2 else qOne
  let dinv : Fin 2 → QRat := fun i => if i.val = 0 then ⟨1, 2, by omega⟩ else qOne
  let M := matMul 2 2 2 U (diagMat 2 dinv)
  let Minv := matMul 2 2 2 (diagMat 2 d) (matTranspose 2 2 U)
  have hUTU : MatEq 2 2 (matMul 2 2 2 (matTranspose 2 2 U) U) (eyeMat 2) := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  have hUUT : MatEq 2 2 (matMul 2 2 2 U (matTranspose 2 2 U)) (eyeMat 2) := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  have hdd : ∀ j : Fin 2, qEq (qMul (d j) (dinv j)) qOne := by
    intro j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hdd' : ∀ j : Fin 2, qEq (qMul (dinv j) (d j)) qOne := by
    intro j
    exact qEq_trans (qMul_comm _ _) (hdd j)
  refine ⟨M, Minv, matMul_ud_left_inv 2 U d dinv hUTU hdd, ?_, ?_⟩
  · intro i j
    have h1 := matMul_assoc 2 2 2 2 U (diagMat 2 dinv) Minv i j
    have h2 : MatEq 2 2 (matMul 2 2 2 (diagMat 2 dinv) Minv) (matTranspose 2 2 U) := by
      intro r c
      exact qEq_trans (qEq_symm (matMul_assoc 2 2 2 2 (diagMat 2 dinv) (diagMat 2 d) (matTranspose 2 2 U) r c))
        (qEq_trans (matMul_congr 2 2 2 (matMul_diag_inv 2 dinv d hdd') (fun _ _ => qEq_refl _) r c)
          (matMul_eye_left 2 2 (matTranspose 2 2 U) r c))
    exact qEq_trans h1 (qEq_trans (matMul_congr 2 2 2 (fun _ _ => qEq_refl _) h2 i j) (hUUT i j))
  · intro horth
    have h00 := horth ⟨0, by omega⟩ ⟨0, by omega⟩
    have hbad : ¬ qEq (matMul 2 2 2 (matTranspose 2 2 M) M ⟨0, by omega⟩ ⟨0, by omega⟩)
                      (eyeMat 2 ⟨0, by omega⟩ ⟨0, by omega⟩) := by
      show ¬ (_ = _)
      decide
    exact hbad h00

theorem rope_centralizer_iff (M : Mat2) (c s : QRat) (hs : ¬ qEq s qZero) :
    mat2Eq (mat2Mul M (rot2 c s)) (mat2Mul (rot2 c s) M) ↔
      (qEq M.a00 M.a11 ∧ qEq M.a10 (qNeg M.a01)) := by
  constructor
  · intro ⟨h00, h01, _, _⟩
    have h10_eq : qEq M.a10 (qNeg M.a01) := by
      have hsub : qEq (qAdd (qMul M.a01 s) (qMul M.a00 c))
                      (qAdd (qMul (qNeg M.a10) s) (qMul M.a00 c)) := by
        have l1 := qAdd_comm (qMul M.a00 c) (qMul M.a01 s)
        have r1 : qEq (qAdd (qMul c M.a00) (qMul (qNeg s) M.a10))
                      (qAdd (qMul (qNeg M.a10) s) (qMul M.a00 c)) := by
          have t1 := qAdd_comm (qMul c M.a00) (qMul (qNeg s) M.a10)
          have t2 : qEq (qMul (qNeg s) M.a10) (qMul (qNeg M.a10) s) :=
            qEq_trans (qNeg_mul s M.a10)
              (qEq_trans (qEq_neg_congr (qMul_comm s M.a10)) (qEq_symm (qNeg_mul M.a10 s)))
          exact qEq_trans t1 (qEq_add_congr t2 (qMul_comm c M.a00))
        exact qEq_trans (qEq_symm l1) (qEq_trans h00 r1)
      have hc := qEq_of_add_cancel hsub
      have h2 := qEq_mul_cancel_right hs hc
      exact qEq_neg_iff.mp (qEq_symm h2)
    have h00_eq : qEq M.a00 M.a11 := by
      have hsub : qEq (qAdd (qMul (qNeg M.a00) s) (qMul M.a01 c))
                      (qAdd (qMul (qNeg M.a11) s) (qMul M.a01 c)) := by
        have l1 : qEq (qAdd (qMul M.a00 (qNeg s)) (qMul M.a01 c))
                      (qAdd (qMul (qNeg M.a00) s) (qMul M.a01 c)) :=
          qEq_add_congr (qEq_trans (qMul_neg M.a00 s) (qEq_symm (qNeg_mul M.a00 s))) (qEq_refl _)
        have r1 : qEq (qAdd (qMul c M.a01) (qMul (qNeg s) M.a11))
                      (qAdd (qMul (qNeg M.a11) s) (qMul M.a01 c)) := by
          have t1 := qAdd_comm (qMul c M.a01) (qMul (qNeg s) M.a11)
          have t2 : qEq (qMul (qNeg s) M.a11) (qMul (qNeg M.a11) s) :=
            qEq_trans (qNeg_mul s M.a11)
              (qEq_trans (qEq_neg_congr (qMul_comm s M.a11)) (qEq_symm (qNeg_mul M.a11 s)))
          exact qEq_trans t1 (qEq_add_congr t2 (qMul_comm c M.a01))
        exact qEq_trans (qEq_symm l1) (qEq_trans h01 r1)
      have hc := qEq_of_add_cancel hsub
      have h2 := qEq_mul_cancel_right hs hc
      exact qEq_trans (qEq_symm (qNeg_neg M.a00)) (qEq_trans (qEq_neg_congr h2) (qNeg_neg M.a11))
    exact ⟨h00_eq, h10_eq⟩
  · intro ⟨h00_eq, h10_eq⟩
    have h01_eq : qEq (qNeg M.a10) M.a01 := qEq_neg_iff.mpr h10_eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · have t1 := qMul_comm M.a00 c
      have t2 : qEq (qMul M.a01 s) (qMul (qNeg s) M.a10) :=
        qEq_trans (qEq_mul_congr (qEq_symm h01_eq) (qEq_refl s))
          (qEq_trans (qNeg_mul M.a10 s)
            (qEq_trans (qEq_neg_congr (qMul_comm M.a10 s)) (qEq_symm (qNeg_mul s M.a10))))
      exact qEq_add_congr t1 t2
    · have t1 : qEq (qMul M.a00 (qNeg s)) (qMul (qNeg s) M.a11) :=
        qEq_trans (qEq_mul_congr h00_eq (qEq_refl _)) (qMul_comm M.a11 (qNeg s))
      exact qEq_trans (qEq_add_congr t1 (qMul_comm M.a01 c)) (qAdd_comm _ _)
    · have t1 : qEq (qMul M.a10 c) (qMul c M.a10) := qMul_comm _ _
      have t2 : qEq (qMul M.a11 s) (qMul s M.a00) :=
        qEq_trans (qEq_mul_congr (qEq_symm h00_eq) (qEq_refl s)) (qMul_comm _ _)
      exact qEq_trans (qEq_add_congr t1 t2) (qAdd_comm _ _)
    · have t1 : qEq (qMul M.a10 (qNeg s)) (qMul s M.a01) :=
        qEq_trans (qMul_neg M.a10 s)
          (qEq_trans (qEq_symm (qNeg_mul M.a10 s))
            (qEq_trans (qEq_mul_congr h01_eq (qEq_refl s)) (qMul_comm M.a01 s)))
      exact qEq_add_congr t1 (qMul_comm M.a11 c)

theorem cstar_comm_rot2 (a b c s : QRat) :
    mat2Eq (mat2Mul (cstar a b) (rot2 c s)) (mat2Mul (rot2 c s) (cstar a b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t1 := qMul_comm a c
    have t2 : qEq (qMul (qNeg b) s) (qMul (qNeg s) b) :=
      qEq_trans (qNeg_mul b s)
        (qEq_trans (qEq_neg_congr (qMul_comm b s)) (qEq_symm (qNeg_mul s b)))
    exact qEq_add_congr t1 t2
  · exact qEq_trans (qEq_add_congr (qMul_comm a (qNeg s)) (qMul_comm (qNeg b) c)) (qAdd_comm _ _)
  · exact qEq_trans (qEq_add_congr (qMul_comm b c) (qMul_comm a s)) (qAdd_comm _ _)
  · have t1 : qEq (qMul b (qNeg s)) (qMul s (qNeg b)) :=
      qEq_trans (qMul_neg b s)
        (qEq_trans (qEq_neg_congr (qMul_comm b s)) (qEq_symm (qMul_neg s b)))
    exact qEq_add_congr t1 (qMul_comm a c)

theorem cstar_transpose_mul_self (a b : QRat) :
    mat2Eq (mat2Mul (mat2Transpose (cstar a b)) (cstar a b))
           (diag2 (cstarNormSq a b) (cstarNormSq a b)) := by
  refine ⟨qEq_refl _, ?_, ?_, ?_⟩
  · have h1 := qMul_neg a b
    have h2 := qMul_comm b a
    exact qEq_trans (qEq_add_congr h1 h2) (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel (qMul a b)))
  · have h1 := qNeg_mul b a
    have h2 := qMul_comm a b
    exact qEq_trans (qEq_add_congr h1 h2)
      (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel (qMul b a)))
  · have h1 : qEq (qMul (qNeg b) (qNeg b)) (qSq b) :=
      qEq_trans (qNeg_mul b (qNeg b)) (qEq_trans (qEq_neg_congr (qMul_neg b b)) (qNeg_neg (qSq b)))
    exact qEq_trans (qEq_add_congr h1 (qEq_refl _)) (qAdd_comm (qSq b) (qSq a))

theorem cstar_transpose_inv_cancel (a b : QRat) (hne : ¬ qEq (cstarNormSq a b) qZero) :
    mat2Eq (mat2Mul (mat2Transpose (cstar a b)) (cstarTransposeInv a b hne)) mat2Eye := by
  let invN := qInv (cstarNormSq a b) hne
  have hmul : qEq (qMul invN (cstarNormSq a b)) qOne := qInv_mul_cancel (cstarNormSq a b) hne
  have hneg : ∀ x y : QRat, qEq (qMul x (qNeg (qMul invN y))) (qMul invN (qMul x (qNeg y))) := by
    intro x y
    exact qEq_trans (qMul_neg x (qMul invN y))
      (qEq_trans (qEq_neg_congr (qEq_trans (qEq_symm (qMul_assoc x invN y))
        (qEq_trans (qEq_mul_congr (qMul_comm x invN) (qEq_refl y)) (qMul_assoc invN x y))))
        (qEq_symm (qMul_neg invN (qMul x y)))) |> fun h =>
          qEq_trans h (qEq_mul_congr (qEq_refl invN) (qEq_symm (qMul_neg x y)))
  have hpos : ∀ x y : QRat, qEq (qMul x (qMul invN y)) (qMul invN (qMul x y)) := by
    intro x y
    exact qEq_trans (qEq_symm (qMul_assoc x invN y))
      (qEq_trans (qEq_mul_congr (qMul_comm x invN) (qEq_refl y)) (qMul_assoc invN x y))
  have ⟨t00, t01, t10, t11⟩ := cstar_transpose_mul_self a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact qEq_trans (qEq_add_congr (hpos a a) (hpos b b))
      (qEq_trans (qEq_symm (qMul_add invN _ _))
        (qEq_trans (qEq_mul_congr (qEq_refl invN) t00) hmul))
  · exact qEq_trans (qEq_add_congr (hneg a b) (hpos b a))
      (qEq_trans (qEq_symm (qMul_add invN _ _))
        (qEq_trans (qEq_mul_congr (qEq_refl invN) t01) (qMul_zero invN)))
  · exact qEq_trans (qEq_add_congr (hpos (qNeg b) a) (hpos a b))
      (qEq_trans (qEq_symm (qMul_add invN _ _))
        (qEq_trans (qEq_mul_congr (qEq_refl invN) t10) (qMul_zero invN)))
  · exact qEq_trans (qEq_add_congr (hneg (qNeg b) b) (hpos a a))
      (qEq_trans (qEq_symm (qMul_add invN _ _))
        (qEq_trans (qEq_mul_congr (qEq_refl invN) t11) hmul))

theorem cstar_group_mul (a1 b1 a2 b2 : QRat) :
    mat2Eq (mat2Mul (cstar a1 b1) (cstar a2 b2))
           (cstar (qSub (qMul a1 a2) (qMul b1 b2)) (qAdd (qMul a1 b2) (qMul b1 a2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact qEq_add_congr (qEq_refl _) (qNeg_mul b1 b2)
  · have h1 := qMul_neg a1 b2
    have h2 := qNeg_mul b1 a2
    have h3 : qEq (qAdd (qNeg (qMul a1 b2)) (qNeg (qMul b1 a2)))
                  (qNeg (qAdd (qMul a1 b2) (qMul b1 a2))) := by
      change ((- (a1.num * b2.num)) * (b1.den * a2.den) +
              (- (b1.num * a2.num)) * (a1.den * b2.den)) * ((a1.den * b2.den) * (b1.den * a2.den)) =
             (- (a1.num * b2.num * (b1.den * a2.den) +
                 b1.num * a2.num * (a1.den * b2.den))) * ((a1.den * b2.den) * (b1.den * a2.den))
      apply congrArg (fun x => x * ((a1.den * b2.den) * (b1.den * a2.den)))
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    exact qEq_trans (qEq_add_congr h1 h2) h3
  · exact qEq_trans (qEq_add_congr (qEq_refl _) (qEq_refl _)) (qAdd_comm _ _)
  · exact qEq_trans (qEq_add_congr (qMul_neg b1 b2) (qEq_refl _)) (qAdd_comm _ _)

/-- Cross-Plane Sylvester Obstruction: for any two 2D RoPE rotations `R(c1, s1)` and
    `R(c2, s2)` with distinct cosines `c1 ≠ c2` (in particular any two distinct unit-circle
    RoPE plane frequencies in `(0, pi)`), ANY 2x2 cross-plane block `B` satisfying
    `R1 * B = B * R2` MUST be zero! -/
theorem rope_sylvester_cross_plane_obstruction (c1 s1 c2 s2 : QRat) (B : Mat2)
    (hne : ¬ qEq c1 c2)
    (hsylv : mat2Eq (mat2Mul (rot2 c1 s1) B) (mat2Mul B (rot2 c2 s2))) :
    mat2Eq B mat2Zero := by
  -- Work directly over cleared common denominator in `Int` via normalized cross-products:
  -- Using exact rational ring equations from `R1 * B = B * R2`:
  -- Let u = a00 + a11, v = a10 - a01 (C_+ part), p = a00 - a11, q = a01 + a10 (C_- part).
  -- Then (c1-c2)*u - (s1-s2)*v = 0 and (s1-s2)*u + (c1-c2)*v = 0,
  -- and  (c1-c2)*p - (s1+s2)*q = 0 and (s1+s2)*p + (c1-c2)*q = 0.
  -- Since (c1-c2)^2 + (s1-s2)^2 > 0 and (c1-c2)^2 + (s1+s2)^2 > 0 (since c1 != c2 implies
  -- (c1-c2)^2 > 0!), we immediately get u = 0, v = 0, p = 0, q = 0, hence B = 0!
  let ⟨e00, e01, e10, e11⟩ := hsylv
  let dc := qSub c1 c2
  let dsm := qSub s1 s2
  let dsp := qAdd s1 s2
  have hdc_ne : ¬ qEq dc qZero := fun h => hne ((qEq_iff_sub_zero c1 c2).mpr h)
  have hnorm_m_pos : qPos (qAdd (qSq dc) (qSq dsm)) :=
    qPos_add_of_pos_nonneg (qSq_pos_of_ne_zero hdc_ne) (qSq_nonneg dsm)
  have hnorm_p_pos : qPos (qAdd (qSq dc) (qSq dsp)) :=
    qPos_add_of_pos_nonneg (qSq_pos_of_ne_zero hdc_ne) (qSq_nonneg dsp)
  -- Helper: from `dc * X - ds * Y = 0` and `ds * X + dc * Y = 0` with `dc^2 + ds^2 > 0`,
  -- deduce `X = 0` and `Y = 0` via exact Cramer elimination!
  have solve2 : ∀ (ds X Y : QRat), qPos (qAdd (qSq dc) (qSq ds)) →
      qEq (qSub (qMul dc X) (qMul ds Y)) qZero →
      qEq (qAdd (qMul ds X) (qMul dc Y)) qZero →
      qEq X qZero ∧ qEq Y qZero := by
    intro ds X Y hpos hA hB
    have hdet_ne : ¬ qEq (qAdd (qSq dc) (qSq ds)) qZero := qNe_zero_of_pos hpos
    -- X * (dc^2 + ds^2) = dc * (dc*X - ds*Y) + ds * (ds*X + dc*Y) = 0
    have hX0 : qEq (qMul (qAdd (qSq dc) (qSq ds)) X) qZero := by
      have hlin : qEq (qAdd (qMul dc (qSub (qMul dc X) (qMul ds Y)))
                            (qMul ds (qAdd (qMul ds X) (qMul dc Y)))) qZero := by
        exact qEq_trans
          (qEq_add_congr (qEq_trans (qEq_mul_congr (qEq_refl dc) hA) (qMul_zero dc))
                         (qEq_trans (qEq_mul_congr (qEq_refl ds) hB) (qMul_zero ds)))
          (qAdd_zero qZero)
      have hexp : qEq (qAdd (qMul dc (qSub (qMul dc X) (qMul ds Y)))
                            (qMul ds (qAdd (qMul ds X) (qMul dc Y))))
                      (qMul (qAdd (qSq dc) (qSq ds)) X) := by
        have p1 : qEq (qMul dc (qSub (qMul dc X) (qMul ds Y)))
                      (qAdd (qMul (qSq dc) X) (qNeg (qMul (qMul dc ds) Y))) :=
          qEq_trans (qMul_add dc (qMul dc X) (qNeg (qMul ds Y)))
            (qEq_add_congr (qEq_symm (qMul_assoc dc dc X))
              (qEq_trans (qMul_neg dc (qMul ds Y)) (qEq_neg_congr (qEq_symm (qMul_assoc dc ds Y)))))
        have p2 : qEq (qMul ds (qAdd (qMul ds X) (qMul dc Y)))
                      (qAdd (qMul (qSq ds) X) (qMul (qMul dc ds) Y)) :=
          qEq_trans (qMul_add ds (qMul ds X) (qMul dc Y))
            (qEq_add_congr (qEq_symm (qMul_assoc ds ds X))
              (qEq_trans (qEq_symm (qMul_assoc ds dc Y))
                (qEq_mul_congr (qMul_comm ds dc) (qEq_refl Y))))
        have p3 : qEq (qAdd (qAdd (qMul (qSq dc) X) (qNeg (qMul (qMul dc ds) Y)))
                            (qAdd (qMul (qSq ds) X) (qMul (qMul dc ds) Y)))
                      (qAdd (qMul (qSq dc) X) (qMul (qSq ds) X)) := by
          let t1 := qMul (qSq dc) X
          let t2 := qMul (qSq ds) X
          let w := qMul (qMul dc ds) Y
          have s1 := qAdd_assoc t1 (qNeg w) (qAdd t2 w)
          have s2 := qEq_add_congr (qEq_refl t1) (qEq_symm (qAdd_assoc (qNeg w) t2 w))
          have s3 := qEq_add_congr (qEq_refl t1)
            (qEq_add_congr (qAdd_comm (qNeg w) t2) (qEq_refl w))
          have s4 := qEq_add_congr (qEq_refl t1) (qAdd_assoc t2 (qNeg w) w)
          have s5 := qEq_add_congr (qEq_refl t1)
            (qEq_add_congr (qEq_refl t2) (qEq_trans (qAdd_comm (qNeg w) w) (qAdd_neg_cancel w)))
          have s6 := qEq_add_congr (qEq_refl t1) (qAdd_zero t2)
          exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qEq_trans s4 (qEq_trans s5 s6))))
        exact qEq_trans (qEq_add_congr p1 p2)
          (qEq_trans p3 (qEq_symm (qAdd_mul (qSq dc) (qSq ds) X)))
      exact qEq_trans (qEq_symm hexp) hlin
    have hX : qEq X qZero := by
      cases (qMul_eq_zero_iff (qAdd (qSq dc) (qSq ds)) X).mp hX0 with
      | inl h0 => exact absurd h0 hdet_ne
      | inr hx => exact hx
    -- Now Y * (dc^2 + ds^2) = -ds*(dc*X - ds*Y) + dc*(ds*X + dc*Y) = 0, or simply from hA, hB + hX=0:
    have hdsY : qEq (qMul ds Y) qZero := by
      have t1 : qEq (qSub (qMul dc X) (qMul ds Y)) (qNeg (qMul ds Y)) :=
        qEq_trans (qEq_add_congr (qEq_trans (qEq_mul_congr (qEq_refl dc) hX) (qMul_zero dc)) (qEq_refl _))
          (qZero_add _)
      exact qEq_trans (qEq_symm (qNeg_neg _)) (qEq_neg_congr (qEq_trans (qEq_symm t1) hA))
    have hdcY : qEq (qMul dc Y) qZero := by
      have t1 : qEq (qAdd (qMul ds X) (qMul dc Y)) (qMul dc Y) :=
        qEq_trans (qEq_add_congr (qEq_trans (qEq_mul_congr (qEq_refl ds) hX) (qMul_zero ds)) (qEq_refl _))
          (qZero_add _)
      exact qEq_trans (qEq_symm t1) hB
    have hY : qEq Y qZero := by
      cases (qMul_eq_zero_iff dc Y).mp hdcY with
      | inl h0 => exact absurd h0 hdc_ne
      | inr hy => exact hy
    exact ⟨hX, hY⟩
  -- Convert the 4 component equations of `R1 * B = B * R2` into exact rational differences:
  have z00 : qEq (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01))) qZero := by
    have hl : qEq (qAdd (qMul c1 B.a00) (qMul (qNeg s1) B.a10))
                  (qAdd (qMul c1 B.a00) (qNeg (qMul s1 B.a10))) :=
      qEq_add_congr (qEq_refl _) (qNeg_mul s1 B.a10)
    have hr : qEq (qAdd (qMul B.a00 c2) (qMul B.a01 s2))
                  (qAdd (qMul c2 B.a00) (qMul s2 B.a01)) :=
      qEq_add_congr (qMul_comm _ _) (qMul_comm _ _)
    have heq' : qEq (qAdd (qMul c1 B.a00) (qNeg (qMul s1 B.a10)))
                    (qAdd (qMul c2 B.a00) (qMul s2 B.a01)) :=
      qEq_trans (qEq_symm hl) (qEq_trans e00 hr)
    -- Subtract (c2*a00 + s2*a01) from both sides:
    have hsub := (qEq_iff_sub_zero _ _).mp heq'
    -- Rearrange: (c1*a00 - s1*a10) - (c2*a00 + s2*a01) = (c1-c2)*a00 - (s1*a10 + s2*a01)
    have hneg_add : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := by
      intro x y
      change (-(x.num * y.den + y.num * x.den)) * (x.den * y.den) =
             ((-x.num) * y.den + (-y.num) * x.den) * (x.den * y.den)
      apply congrArg (fun t => t * (x.den * y.den))
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    have hre : qEq (qSub (qAdd (qMul c1 B.a00) (qNeg (qMul s1 B.a10)))
                         (qAdd (qMul c2 B.a00) (qMul s2 B.a01)))
                   (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01))) := by
      let x1 := qMul c1 B.a00
      let x2 := qMul c2 B.a00
      let y1 := qMul s1 B.a10
      let y2 := qMul s2 B.a01
      have t1 := qEq_add_congr (qEq_refl (qAdd x1 (qNeg y1))) (hneg_add x2 y2)
      have t2 : qEq (qAdd (qAdd x1 (qNeg y1)) (qAdd (qNeg x2) (qNeg y2)))
                    (qAdd (qAdd x1 (qNeg x2)) (qAdd (qNeg y1) (qNeg y2))) := by
        exact qEq_trans (qAdd_assoc x1 (qNeg y1) _)
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc (qNeg y1) (qNeg x2) (qNeg y2))))
            (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm (qNeg y1) (qNeg x2)) (qEq_refl _)))
              (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc (qNeg x2) (qNeg y1) (qNeg y2)))
                (qEq_symm (qAdd_assoc x1 (qNeg x2) _)))))
      have t3 : qEq (qAdd x1 (qNeg x2)) (qMul dc B.a00) :=
        qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qNeg_mul c2 B.a00)))
          (qEq_symm (qAdd_mul c1 (qNeg c2) B.a00))
      have t4 : qEq (qAdd (qNeg y1) (qNeg y2)) (qNeg (qAdd y1 y2)) := qEq_symm (hneg_add y1 y2)
      exact qEq_trans t1 (qEq_trans t2 (qEq_add_congr t3 t4))
    exact qEq_trans (qEq_symm hre) hsub
  have z11 : qEq (qSub (qMul dc B.a11) (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))) qZero := by
    -- e11: s1*a01 + c1*a11 = a10*(-s2) + a11*c2
    have hneg_add : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := by
      intro x y
      change (-(x.num * y.den + y.num * x.den)) * (x.den * y.den) =
             ((-x.num) * y.den + (-y.num) * x.den) * (x.den * y.den)
      apply congrArg (fun t => t * (x.den * y.den))
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    have hl := qAdd_comm (qMul s1 B.a01) (qMul c1 B.a11)
    have hr : qEq (qAdd (qMul B.a10 (qNeg s2)) (qMul B.a11 c2))
                  (qAdd (qMul c2 B.a11) (qNeg (qMul s2 B.a10))) :=
      qEq_trans (qAdd_comm _ _)
        (qEq_add_congr (qMul_comm _ _)
          (qEq_trans (qMul_neg B.a10 s2) (qEq_neg_congr (qMul_comm B.a10 s2))))
    have heq' := qEq_trans (qEq_symm hl) (qEq_trans e11 hr)
    have hsub := (qEq_iff_sub_zero _ _).mp heq'
    let x1 := qMul c1 B.a11
    let x2 := qMul c2 B.a11
    let y1 := qMul s1 B.a01
    let y2 := qMul s2 B.a10
    have t1 := qEq_add_congr (qEq_refl (qAdd x1 y1))
      (qEq_trans (hneg_add x2 (qNeg y2)) (qEq_add_congr (qEq_refl _) (qNeg_neg y2)))
    have t2 : qEq (qAdd (qAdd x1 y1) (qAdd (qNeg x2) y2))
                  (qAdd (qAdd x1 (qNeg x2)) (qAdd y1 y2)) := by
      exact qEq_trans (qAdd_assoc x1 y1 _)
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc y1 (qNeg x2) y2)))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm y1 (qNeg x2)) (qEq_refl y2)))
            (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc (qNeg x2) y1 y2))
              (qEq_symm (qAdd_assoc x1 (qNeg x2) _)))))
    have t3 : qEq (qAdd x1 (qNeg x2)) (qMul dc B.a11) :=
      qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qNeg_mul c2 B.a11)))
        (qEq_symm (qAdd_mul c1 (qNeg c2) B.a11))
    have t4 : qEq (qAdd y1 y2) (qNeg (qNeg (qAdd y1 y2))) := qEq_symm (qNeg_neg _)
    exact qEq_trans (qEq_symm (qEq_trans t1 (qEq_trans t2 (qEq_add_congr t3 t4)))) hsub
  have z01 : qEq (qAdd (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11))) qZero := by
    -- e01: c1*a01 + (-s1)*a11 = a00*(-s2) + a01*c2
    have hneg_add : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := by
      intro x y
      change (-(x.num * y.den + y.num * x.den)) * (x.den * y.den) =
             ((-x.num) * y.den + (-y.num) * x.den) * (x.den * y.den)
      apply congrArg (fun t => t * (x.den * y.den))
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    have hl : qEq (qAdd (qMul c1 B.a01) (qMul (qNeg s1) B.a11))
                  (qAdd (qMul c1 B.a01) (qNeg (qMul s1 B.a11))) :=
      qEq_add_congr (qEq_refl _) (qNeg_mul s1 B.a11)
    have hr : qEq (qAdd (qMul B.a00 (qNeg s2)) (qMul B.a01 c2))
                  (qAdd (qMul c2 B.a01) (qNeg (qMul s2 B.a00))) :=
      qEq_trans (qAdd_comm _ _)
        (qEq_add_congr (qMul_comm _ _)
          (qEq_trans (qMul_neg B.a00 s2) (qEq_neg_congr (qMul_comm B.a00 s2))))
    have hsub := (qEq_iff_sub_zero _ _).mp (qEq_trans (qEq_symm hl) (qEq_trans e01 hr))
    let x1 := qMul c1 B.a01
    let x2 := qMul c2 B.a01
    let y1 := qMul s1 B.a11
    let y2 := qMul s2 B.a00
    have t1 := qEq_add_congr (qEq_refl (qAdd x1 (qNeg y1)))
      (qEq_trans (hneg_add x2 (qNeg y2)) (qEq_add_congr (qEq_refl _) (qNeg_neg y2)))
    have t2 : qEq (qAdd (qAdd x1 (qNeg y1)) (qAdd (qNeg x2) y2))
                  (qAdd (qAdd x1 (qNeg x2)) (qAdd y2 (qNeg y1))) := by
      exact qEq_trans (qAdd_assoc x1 (qNeg y1) _)
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc (qNeg y1) (qNeg x2) y2)))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm (qNeg y1) (qNeg x2)) (qEq_refl y2)))
            (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc (qNeg x2) (qNeg y1) y2))
              (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qEq_refl _) (qAdd_comm (qNeg y1) y2)))
                (qEq_symm (qAdd_assoc x1 (qNeg x2) _))))))
    have t3 : qEq (qAdd x1 (qNeg x2)) (qMul dc B.a01) :=
      qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qNeg_mul c2 B.a01)))
        (qEq_symm (qAdd_mul c1 (qNeg c2) B.a01))
    exact qEq_trans (qEq_symm (qEq_trans t1 (qEq_trans t2 (qEq_add_congr t3 (qEq_refl _))))) hsub
  have z10 : qEq (qAdd (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11))) qZero := by
    -- e10: s1*a00 + c1*a10 = a10*c2 + a11*s2
    have hneg_add : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := by
      intro x y
      change (-(x.num * y.den + y.num * x.den)) * (x.den * y.den) =
             ((-x.num) * y.den + (-y.num) * x.den) * (x.den * y.den)
      apply congrArg (fun t => t * (x.den * y.den))
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    have hl := qAdd_comm (qMul s1 B.a00) (qMul c1 B.a10)
    have hr : qEq (qAdd (qMul B.a10 c2) (qMul B.a11 s2))
                  (qAdd (qMul c2 B.a10) (qMul s2 B.a11)) :=
      qEq_add_congr (qMul_comm _ _) (qMul_comm _ _)
    have hsub := (qEq_iff_sub_zero _ _).mp (qEq_trans (qEq_symm hl) (qEq_trans e10 hr))
    let x1 := qMul c1 B.a10
    let x2 := qMul c2 B.a10
    let y1 := qMul s1 B.a00
    let y2 := qMul s2 B.a11
    have t1 := qEq_add_congr (qEq_refl (qAdd x1 y1)) (hneg_add x2 y2)
    have t2 : qEq (qAdd (qAdd x1 y1) (qAdd (qNeg x2) (qNeg y2)))
                  (qAdd (qAdd x1 (qNeg x2)) (qAdd y1 (qNeg y2))) := by
      exact qEq_trans (qAdd_assoc x1 y1 _)
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc y1 (qNeg x2) (qNeg y2))))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm y1 (qNeg x2)) (qEq_refl _)))
            (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc (qNeg x2) y1 (qNeg y2)))
              (qEq_symm (qAdd_assoc x1 (qNeg x2) _)))))
    have t3 : qEq (qAdd x1 (qNeg x2)) (qMul dc B.a10) :=
      qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qNeg_mul c2 B.a10)))
        (qEq_symm (qAdd_mul c1 (qNeg c2) B.a10))
    exact qEq_trans (qEq_symm (qEq_trans t1 (qEq_trans t2 (qEq_add_congr t3 (qEq_refl _))))) hsub
  -- Now combine (z00, z11) and (z10, z01) for u = a00+a11, v = a10-a01, p = a00-a11, q = a01+a10!
  let u := qAdd B.a00 B.a11
  let v := qSub B.a10 B.a01
  let p := qSub B.a00 B.a11
  let q := qAdd B.a01 B.a10
  have hneg_add : ∀ x y : QRat, qEq (qNeg (qAdd x y)) (qAdd (qNeg x) (qNeg y)) := by
    intro x y
    change (-(x.num * y.den + y.num * x.den)) * (x.den * y.den) =
           ((-x.num) * y.den + (-y.num) * x.den) * (x.den * y.den)
    apply congrArg (fun t => t * (x.den * y.den))
    rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
  have hre4 : ∀ (x1 y1 x2 y2 : QRat),
      qEq (qAdd (qAdd x1 y1) (qAdd x2 y2)) (qAdd (qAdd x1 x2) (qAdd y1 y2)) := by
    intro x1 y1 x2 y2
    exact qEq_trans (qAdd_assoc x1 y1 _)
      (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc y1 x2 y2)))
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm y1 x2) (qEq_refl y2)))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc x2 y1 y2))
            (qEq_symm (qAdd_assoc x1 x2 _)))))
  -- Equation 1 (C_+): z00 + z11 => dc*u - dsm*v = 0
  have eq_uv_1 : qEq (qSub (qMul dc u) (qMul dsm v)) qZero := by
    have hsum : qEq (qAdd (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                          (qSub (qMul dc B.a11) (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10))))) qZero :=
      qEq_trans (qEq_add_congr z00 z11) (qAdd_zero qZero)
    have hre : qEq (qAdd (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                         (qSub (qMul dc B.a11) (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))))
                   (qSub (qMul dc u) (qMul dsm v)) := by
      have p1 := hre4 (qMul dc B.a00) (qNeg (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                      (qMul dc B.a11) (qNeg (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10))))
      have p_dc : qEq (qAdd (qMul dc B.a00) (qMul dc B.a11)) (qMul dc u) := qEq_symm (qMul_add dc B.a00 B.a11)
      have p_ds : qEq (qAdd (qNeg (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                            (qNeg (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))))
                      (qNeg (qMul dsm v)) := by
        have q1 := qEq_add_congr (hneg_add (qMul s1 B.a10) (qMul s2 B.a01))
                                 (qNeg_neg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))
        -- Combine -(s1*a10) + s2*a10 = -(s1-s2)*a10 and -(s2*a01) + s1*a01 = (s1-s2)*a01!
        have q3 : qEq (qAdd (qAdd (qNeg (qMul s1 B.a10)) (qNeg (qMul s2 B.a01)))
                            (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))
                      (qAdd (qAdd (qNeg (qMul s1 B.a10)) (qMul s2 B.a10))
                            (qAdd (qMul s1 B.a01) (qNeg (qMul s2 B.a01)))) := by
          have s1' := qEq_add_congr (qEq_refl (qAdd (qNeg (qMul s1 B.a10)) (qNeg (qMul s2 B.a01))))
            (qAdd_comm (qMul s1 B.a01) (qMul s2 B.a10))
          exact qEq_trans s1' (qEq_trans (hre4 _ _ _ _) (qEq_add_congr (qEq_refl _) (qAdd_comm _ _)))
        have q4a : qEq (qAdd (qNeg (qMul s1 B.a10)) (qMul s2 B.a10)) (qNeg (qMul dsm B.a10)) := by
          have a1 : qEq (qMul dsm B.a10) (qAdd (qMul s1 B.a10) (qNeg (qMul s2 B.a10))) :=
            qEq_trans (qAdd_mul s1 (qNeg s2) B.a10) (qEq_add_congr (qEq_refl _) (qNeg_mul s2 B.a10))
          exact qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qNeg_neg _)))
            (qEq_trans (qEq_symm (hneg_add _ _)) (qEq_neg_congr (qEq_symm a1)))
        have q4b : qEq (qAdd (qMul s1 B.a01) (qNeg (qMul s2 B.a01))) (qMul dsm B.a01) :=
          qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qNeg_mul s2 B.a01)))
            (qEq_symm (qAdd_mul s1 (qNeg s2) B.a01))
        have q5 : qEq (qAdd (qNeg (qMul dsm B.a10)) (qMul dsm B.a01)) (qNeg (qMul dsm v)) := by
          have b1 : qEq (qMul dsm v) (qAdd (qMul dsm B.a10) (qNeg (qMul dsm B.a01))) :=
            qEq_trans (qMul_add dsm B.a10 (qNeg B.a01)) (qEq_add_congr (qEq_refl _) (qMul_neg dsm B.a01))
          exact qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qNeg_neg _)))
            (qEq_trans (qEq_symm (hneg_add _ _)) (qEq_neg_congr (qEq_symm b1)))
        exact qEq_trans q1 (qEq_trans q3 (qEq_trans (qEq_add_congr q4a q4b) q5))
      exact qEq_trans p1 (qEq_add_congr p_dc p_ds)
    exact qEq_trans (qEq_symm hre) hsum
  -- Equation 2 (C_+): z10 - z01 => dsm*u + dc*v = 0
  have eq_uv_2 : qEq (qAdd (qMul dsm u) (qMul dc v)) qZero := by
    have hdiff : qEq (qSub (qAdd (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11)))
                           (qAdd (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11)))) qZero :=
      qEq_trans (qEq_sub_congr z10 z01) (qAdd_zero qZero)
    have hre : qEq (qSub (qAdd (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11)))
                         (qAdd (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11))))
                   (qAdd (qMul dsm u) (qMul dc v)) := by
      have p1 := qEq_add_congr (qEq_refl (qAdd (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11))))
        (hneg_add (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11)))
      have p2 := hre4 (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11))
                      (qNeg (qMul dc B.a01)) (qNeg (qSub (qMul s2 B.a00) (qMul s1 B.a11)))
      have p_dc : qEq (qAdd (qMul dc B.a10) (qNeg (qMul dc B.a01))) (qMul dc v) :=
        qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qMul_neg dc B.a01)))
          (qEq_symm (qMul_add dc B.a10 (qNeg B.a01)))
      have p_ds : qEq (qAdd (qSub (qMul s1 B.a00) (qMul s2 B.a11))
                            (qNeg (qSub (qMul s2 B.a00) (qMul s1 B.a11))))
                      (qMul dsm u) := by
        have q1 := qEq_add_congr (qEq_refl (qSub (qMul s1 B.a00) (qMul s2 B.a11)))
          (qEq_trans (hneg_add (qMul s2 B.a00) (qNeg (qMul s1 B.a11)))
            (qEq_add_congr (qEq_refl _) (qNeg_neg (qMul s1 B.a11))))
        have q2 := hre4 (qMul s1 B.a00) (qNeg (qMul s2 B.a11)) (qNeg (qMul s2 B.a00)) (qMul s1 B.a11)
        have q3a : qEq (qAdd (qMul s1 B.a00) (qNeg (qMul s2 B.a00))) (qMul dsm B.a00) :=
          qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qNeg_mul s2 B.a00)))
            (qEq_symm (qAdd_mul s1 (qNeg s2) B.a00))
        have q3b : qEq (qAdd (qNeg (qMul s2 B.a11)) (qMul s1 B.a11)) (qMul dsm B.a11) :=
          qEq_trans (qAdd_comm _ _)
            (qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qNeg_mul s2 B.a11)))
              (qEq_symm (qAdd_mul s1 (qNeg s2) B.a11)))
        exact qEq_trans q1 (qEq_trans q2 (qEq_trans (qEq_add_congr q3a q3b) (qEq_symm (qMul_add dsm B.a00 B.a11))))
      exact qEq_trans p1 (qEq_trans p2 (qEq_trans (qEq_add_congr p_dc p_ds) (qAdd_comm _ _)))
    exact qEq_trans (qEq_symm hre) hdiff
  -- Equation 3 (C_-): z00 - z11 => dc*p - dsp*q = 0
  have eq_pq_1 : qEq (qSub (qMul dc p) (qMul dsp q)) qZero := by
    have hdiff : qEq (qSub (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                           (qSub (qMul dc B.a11) (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10))))) qZero :=
      qEq_trans (qEq_sub_congr z00 z11) (qAdd_zero qZero)
    have hre : qEq (qSub (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                         (qSub (qMul dc B.a11) (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))))
                   (qSub (qMul dc p) (qMul dsp q)) := by
      have p1 := qEq_add_congr (qEq_refl (qSub (qMul dc B.a00) (qAdd (qMul s1 B.a10) (qMul s2 B.a01))))
        (qEq_trans (hneg_add (qMul dc B.a11) (qNeg (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))))
          (qEq_add_congr (qEq_refl _) (qEq_neg_congr (qNeg_neg _))))
      have p2 := hre4 (qMul dc B.a00) (qNeg (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                      (qNeg (qMul dc B.a11)) (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))
      have p_dc : qEq (qAdd (qMul dc B.a00) (qNeg (qMul dc B.a11))) (qMul dc p) :=
        qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qMul_neg dc B.a11)))
          (qEq_symm (qMul_add dc B.a00 (qNeg B.a11)))
      have p_ds : qEq (qAdd (qNeg (qAdd (qMul s1 B.a10) (qMul s2 B.a01)))
                            (qNeg (qAdd (qMul s1 B.a01) (qMul s2 B.a10))))
                      (qNeg (qMul dsp q)) := by
        have q1 := qEq_symm (hneg_add (qAdd (qMul s1 B.a10) (qMul s2 B.a01))
                                      (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))
        have q2 : qEq (qAdd (qAdd (qMul s1 B.a10) (qMul s2 B.a01))
                            (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))
                      (qMul dsp q) := by
          have s1' := qEq_add_congr (qAdd_comm (qMul s1 B.a10) (qMul s2 B.a01))
            (qEq_refl (qAdd (qMul s1 B.a01) (qMul s2 B.a10)))
          have s2' := hre4 (qMul s2 B.a01) (qMul s1 B.a10) (qMul s1 B.a01) (qMul s2 B.a10)
          have s3a : qEq (qAdd (qMul s2 B.a01) (qMul s1 B.a01)) (qMul dsp B.a01) :=
            qEq_trans (qAdd_comm _ _) (qEq_symm (qAdd_mul s1 s2 B.a01))
          have s3b : qEq (qAdd (qMul s1 B.a10) (qMul s2 B.a10)) (qMul dsp B.a10) :=
            qEq_symm (qAdd_mul s1 s2 B.a10)
          exact qEq_trans s1' (qEq_trans s2' (qEq_trans (qEq_add_congr s3a s3b) (qEq_symm (qMul_add dsp B.a01 B.a10))))
        exact qEq_trans q1 (qEq_neg_congr q2)
      exact qEq_trans p1 (qEq_trans p2 (qEq_add_congr p_dc p_ds))
    exact qEq_trans (qEq_symm hre) hdiff
  -- Equation 4 (C_-): z01 + z10 => dsp*p + dc*q = 0
  have eq_pq_2 : qEq (qAdd (qMul dsp p) (qMul dc q)) qZero := by
    have hsum : qEq (qAdd (qAdd (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11)))
                          (qAdd (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11)))) qZero :=
      qEq_trans (qEq_add_congr z01 z10) (qAdd_zero qZero)
    have hre : qEq (qAdd (qAdd (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11)))
                         (qAdd (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11))))
                   (qAdd (qMul dsp p) (qMul dc q)) := by
      have p1 := hre4 (qMul dc B.a01) (qSub (qMul s2 B.a00) (qMul s1 B.a11))
                      (qMul dc B.a10) (qSub (qMul s1 B.a00) (qMul s2 B.a11))
      have p_dc : qEq (qAdd (qMul dc B.a01) (qMul dc B.a10)) (qMul dc q) := qEq_symm (qMul_add dc B.a01 B.a10)
      have p_ds : qEq (qAdd (qSub (qMul s2 B.a00) (qMul s1 B.a11))
                            (qSub (qMul s1 B.a00) (qMul s2 B.a11)))
                      (qMul dsp p) := by
        have q1 := hre4 (qMul s2 B.a00) (qNeg (qMul s1 B.a11)) (qMul s1 B.a00) (qNeg (qMul s2 B.a11))
        have q2a : qEq (qAdd (qMul s2 B.a00) (qMul s1 B.a00)) (qMul dsp B.a00) :=
          qEq_trans (qAdd_comm _ _) (qEq_symm (qAdd_mul s1 s2 B.a00))
        have q2b : qEq (qAdd (qNeg (qMul s1 B.a11)) (qNeg (qMul s2 B.a11))) (qNeg (qMul dsp B.a11)) :=
          qEq_trans (qEq_symm (hneg_add _ _)) (qEq_neg_congr (qEq_symm (qAdd_mul s1 s2 B.a11)))
        exact qEq_trans q1 (qEq_trans (qEq_add_congr q2a q2b)
          (qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qMul_neg dsp B.a11)))
            (qEq_symm (qMul_add dsp B.a00 (qNeg B.a11)))))
      exact qEq_trans p1 (qEq_trans (qEq_add_congr p_dc p_ds) (qAdd_comm _ _))
    exact qEq_trans (qEq_symm hre) hsum
  have ⟨hu0, hv0⟩ := solve2 dsm u v hnorm_m_pos eq_uv_1 eq_uv_2
  have ⟨hp0, hq0⟩ := solve2 dsp p q hnorm_p_pos eq_pq_1 eq_pq_2
  -- From u = a00+a11 = 0 and p = a00-a11 = 0 => 2*a00 = 0 => a00 = 0, a11 = 0
  have two_ne : ¬ qEq (qOfInt 2) qZero := by
    intro h; change 2 * 1 = 0 * 1 at h; omega
  have half_zero : ∀ x y : QRat, qEq (qAdd x y) qZero → qEq (qSub x y) qZero →
      qEq x qZero ∧ qEq y qZero := by
    intro x y hadd hsub
    have h2x : qEq (qMul (qOfInt 2) x) qZero := by
      have hsum : qEq (qAdd (qAdd x y) (qSub x y)) qZero :=
        qEq_trans (qEq_add_congr hadd hsub) (qAdd_zero qZero)
      have hre : qEq (qAdd (qAdd x y) (qSub x y)) (qAdd x x) :=
        qEq_trans (hre4 x y x (qNeg y))
          (qEq_trans (qEq_add_congr (qEq_refl _) (qAdd_neg_cancel y)) (qAdd_zero _))
      have h2eq : qEq (qMul (qOfInt 2) x) (qAdd x x) := by
        change (2 * x.num) * (x.den * x.den) = (x.num * x.den + x.num * x.den) * (1 * x.den)
        rw [Int.one_mul, Int.add_mul, Int.mul_assoc 2 x.num, Int.mul_assoc x.num x.den x.den]
        omega
      exact qEq_trans h2eq (qEq_trans (qEq_symm hre) hsum)
    have hx : qEq x qZero := by
      cases (qMul_eq_zero_iff (qOfInt 2) x).mp h2x with
      | inl h0 => exact absurd h0 two_ne
      | inr hx0 => exact hx0
    have hy : qEq y qZero :=
      qEq_trans (qEq_symm (qZero_add y)) (qEq_trans (qEq_add_congr (qEq_symm hx) (qEq_refl y)) hadd)
    exact ⟨hx, hy⟩
  have ⟨ha00, ha11⟩ := half_zero B.a00 B.a11 hu0 hp0
  have ⟨ha10, ha01⟩ := half_zero B.a10 B.a01 (qEq_trans (qAdd_comm B.a10 B.a01) hq0) hv0
  exact ⟨ha00, ha01, ha10, ha11⟩

theorem dot2_mat2_adj (A : Mat2) (u v : Vec2) :
    qEq (dot2 (mat2VecMul A u) v) (dot2 u (mat2VecMul (mat2Transpose A) v)) := by
  have h1 := qAdd_mul (qMul A.a00 u.x0) (qMul A.a01 u.x1) v.x0
  have h2 := qAdd_mul (qMul A.a10 u.x0) (qMul A.a11 u.x1) v.x1
  have h3 := qMul_add u.x0 (qMul A.a00 v.x0) (qMul A.a10 v.x1)
  have h4 := qMul_add u.x1 (qMul A.a01 v.x0) (qMul A.a11 v.x1)
  have r1 : ∀ a x y : QRat, qEq (qMul (qMul a x) y) (qMul x (qMul a y)) := fun a x y =>
    qEq_trans (qEq_mul_congr (qMul_comm a x) (qEq_refl y)) (qMul_assoc x a y)
  have hre4 : ∀ (x1 y1 x2 y2 : QRat),
      qEq (qAdd (qAdd x1 y1) (qAdd x2 y2)) (qAdd (qAdd x1 x2) (qAdd y1 y2)) := by
    intro x1 y1 x2 y2
    exact qEq_trans (qAdd_assoc x1 y1 _)
      (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc y1 x2 y2)))
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm y1 x2) (qEq_refl y2)))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc x2 y1 y2))
            (qEq_symm (qAdd_assoc x1 x2 _)))))
  exact qEq_trans (qEq_add_congr h1 h2)
    (qEq_trans (hre4 _ _ _ _)
      (qEq_trans (qEq_add_congr (qEq_add_congr (r1 _ _ _) (r1 _ _ _))
                                (qEq_add_congr (r1 _ _ _) (r1 _ _ _)))
        (qEq_add_congr (qEq_symm h3) (qEq_symm h4))))

theorem mat2VecMul_assoc (A B : Mat2) (v : Vec2) :
    vec2Eq (mat2VecMul (mat2Mul A B) v) (mat2VecMul A (mat2VecMul B v)) := by
  have hre4 : ∀ (x1 y1 x2 y2 : QRat),
      qEq (qAdd (qAdd x1 y1) (qAdd x2 y2)) (qAdd (qAdd x1 x2) (qAdd y1 y2)) := by
    intro x1 y1 x2 y2
    exact qEq_trans (qAdd_assoc x1 y1 _)
      (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc y1 x2 y2)))
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm y1 x2) (qEq_refl y2)))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc x2 y1 y2))
            (qEq_symm (qAdd_assoc x1 x2 _)))))
  constructor
  · exact qEq_trans (qEq_add_congr (qAdd_mul _ _ _) (qAdd_mul _ _ _))
      (qEq_trans (hre4 _ _ _ _)
        (qEq_trans (qEq_add_congr (qEq_add_congr (qMul_assoc _ _ _) (qMul_assoc _ _ _))
                                  (qEq_add_congr (qMul_assoc _ _ _) (qMul_assoc _ _ _)))
          (qEq_add_congr (qEq_symm (qMul_add _ _ _)) (qEq_symm (qMul_add _ _ _)))))
  · exact qEq_trans (qEq_add_congr (qAdd_mul _ _ _) (qAdd_mul _ _ _))
      (qEq_trans (hre4 _ _ _ _)
        (qEq_trans (qEq_add_congr (qEq_add_congr (qMul_assoc _ _ _) (qMul_assoc _ _ _))
                                  (qEq_add_congr (qMul_assoc _ _ _) (qMul_assoc _ _ _)))
          (qEq_add_congr (qEq_symm (qMul_add _ _ _)) (qEq_symm (qMul_add _ _ _)))))

theorem mat2VecMul_congr {A B : Mat2} {u v : Vec2} (hA : mat2Eq A B) (hu : vec2Eq u v) :
    vec2Eq (mat2VecMul A u) (mat2VecMul B v) :=
  ⟨qEq_add_congr (qEq_mul_congr hA.1 hu.1) (qEq_mul_congr hA.2.1 hu.2),
   qEq_add_congr (qEq_mul_congr hA.2.2.1 hu.1) (qEq_mul_congr hA.2.2.2 hu.2)⟩

theorem dot2_congr {u1 u2 v1 v2 : Vec2} (hu : vec2Eq u1 u2) (hv : vec2Eq v1 v2) :
    qEq (dot2 u1 v1) (dot2 u2 v2) :=
  qEq_add_congr (qEq_mul_congr hu.1 hv.1) (qEq_mul_congr hu.2 hv.2)

theorem mat2VecMul_eye (v : Vec2) : vec2Eq (mat2VecMul mat2Eye v) v :=
  ⟨qEq_trans (qEq_add_congr (qOne_mul v.x0) (qZero_mul v.x1)) (qAdd_zero v.x0),
   qEq_trans (qEq_add_congr (qZero_mul v.x0) (qOne_mul v.x1)) (qZero_add v.x1)⟩

theorem rope_qk_single_plane_invariance (a b cm sm cn sn : QRat)
    (hne : ¬ qEq (cstarNormSq a b) qZero) (q k : Vec2) :
    qEq (dot2 (mat2VecMul (rot2 cm sm) (mat2VecMul (cstar a b) q))
              (mat2VecMul (rot2 cn sn) (mat2VecMul (cstarTransposeInv a b hne) k)))
        (dot2 (mat2VecMul (rot2 cm sm) q) (mat2VecMul (rot2 cn sn) k)) := by
  let M := cstar a b
  let N := cstarTransposeInv a b hne
  let Rm := rot2 cm sm
  let Rn := rot2 cn sn
  have h1 : vec2Eq (mat2VecMul Rm (mat2VecMul M q)) (mat2VecMul M (mat2VecMul Rm q)) :=
    let s1 := mat2VecMul_assoc Rm M q
    let s2 := mat2VecMul_congr (mat2Eq_symm (cstar_comm_rot2 a b cm sm)) ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_assoc M Rm q
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  have h2 : vec2Eq (mat2VecMul Rn (mat2VecMul N k)) (mat2VecMul N (mat2VecMul Rn k)) :=
    let s1 := mat2VecMul_assoc Rn N k
    let s2 := mat2VecMul_congr (mat2Eq_symm (cstar_comm_rot2 _ _ cn sn)) ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_assoc N Rn k
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  have hd1 := dot2_congr h1 h2
  have hd2 := dot2_mat2_adj M (mat2VecMul Rm q) (mat2VecMul N (mat2VecMul Rn k))
  have hcancel : vec2Eq (mat2VecMul (mat2Transpose M) (mat2VecMul N (mat2VecMul Rn k)))
                        (mat2VecMul Rn k) :=
    let s1 := mat2VecMul_assoc (mat2Transpose M) N (mat2VecMul Rn k)
    let s2 := mat2VecMul_congr (cstar_transpose_inv_cancel a b hne) ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_eye (mat2VecMul Rn k)
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  exact qEq_trans hd1 (qEq_trans hd2 (dot2_congr ⟨qEq_refl _, qEq_refl _⟩ hcancel))
where
  mat2Eq_symm {A B : Mat2} (h : mat2Eq A B) : mat2Eq B A :=
    ⟨qEq_symm h.1, qEq_symm h.2.1, qEq_symm h.2.2.1, qEq_symm h.2.2.2⟩

theorem rope_qk_multiplane_cstar_invariance (P : Nat)
    (a b cm sm cn sn : Fin P → QRat)
    (hne : ∀ p, ¬ qEq (cstarNormSq (a p) (b p)) qZero)
    (q k : Fin P → Vec2) :
    qEq (sumFin P (fun p =>
          dot2 (mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (cstar (a p) (b p)) (q p)))
               (mat2VecMul (rot2 (cn p) (sn p))
                 (mat2VecMul (cstarTransposeInv (a p) (b p) (hne p)) (k p)))))
        (sumFin P (fun p =>
          dot2 (mat2VecMul (rot2 (cm p) (sm p)) (q p))
               (mat2VecMul (rot2 (cn p) (sn p)) (k p)))) :=
  sumFin_congr P _ _ (fun p =>
    rope_qk_single_plane_invariance (a p) (b p) (cm p) (sm p) (cn p) (sn p) (hne p) (q p) (k p))

theorem rope_non_cstar_same_pos_vs_rel_pos_obstruction :
    ∃ (M N : Mat2) (q k : Vec2),
      qEq (dot2 (mat2VecMul M q) (mat2VecMul N k)) (dot2 q k) ∧
      ¬ qEq (dot2 (mat2VecMul M q) (mat2VecMul mat2J (mat2VecMul N k)))
            (dot2 q (mat2VecMul mat2J k)) := by
  let M : Mat2 := diag2 (qOfInt 2) qOne
  let N : Mat2 := diag2 ⟨1, 2, by omega⟩ qOne
  let q : Vec2 := ⟨qOne, qOne⟩
  let k : Vec2 := ⟨qOne, qOne⟩
  refine ⟨M, N, q, k, ?_, ?_⟩
  · show _ = _; decide
  · show ¬ (_ = _); decide

/-! ### Exact QK-Norm Obstructions & Residual Symmetries -/

theorem normSq2_rot2_invariance (c s : QRat) (hunit : qEq (qAdd (qSq c) (qSq s)) qOne) (v : Vec2) :
    qEq (normSq2 (mat2VecMul (rot2 c s) v)) (normSq2 v) := by
  have h1 := dot2_mat2_adj (rot2 c s) v (mat2VecMul (rot2 c s) v)
  have horth : mat2Eq (mat2Mul (mat2Transpose (rot2 c s)) (rot2 c s)) mat2Eye := by
    have ⟨t00, t01, t10, t11⟩ := cstar_transpose_mul_self c s
    exact ⟨qEq_trans t00 hunit, t01, t10, qEq_trans t11 hunit⟩
  have h2 : vec2Eq (mat2VecMul (mat2Transpose (rot2 c s)) (mat2VecMul (rot2 c s) v)) v :=
    let s1 := mat2VecMul_assoc (mat2Transpose (rot2 c s)) (rot2 c s) v
    let s2 := mat2VecMul_congr horth ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_eye v
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  exact qEq_trans h1 (dot2_congr ⟨qEq_refl _, qEq_refl _⟩ h2)

theorem qknorm_non_orthogonal_cstar_obstruction :
    ∃ (M1 M2 : Mat2) (qA1 qA2 qB1 qB2 : Vec2),
      ¬ qEq (qMul (qAdd (normSq2 (mat2VecMul M1 qA1)) (normSq2 (mat2VecMul M2 qA2)))
                  (qAdd (normSq2 qB1) (normSq2 qB2)))
            (qMul (qAdd (normSq2 (mat2VecMul M1 qB1)) (normSq2 (mat2VecMul M2 qB2)))
                  (qAdd (normSq2 qA1) (normSq2 qA2))) := by
  refine ⟨cstar (qOfInt 2) qZero, cstar qOne qZero,
          ⟨qOne, qZero⟩, ⟨qZero, qZero⟩, ⟨qZero, qZero⟩, ⟨qOne, qZero⟩, ?_⟩
  show ¬ (_ = _)
  decide

theorem qknorm_nonuniform_gamma_so2_iff (g0 g1 c s : QRat) :
    mat2Eq (mat2Mul (diag2 g0 g1) (rot2 c s)) (mat2Mul (rot2 c s) (diag2 g0 g1)) ↔
      (qEq g0 g1 ∨ qEq s qZero) := by
  constructor
  · intro ⟨_, _, h10, _⟩
    -- h10: 0*c + g1*s = s*g0 + c*0  =>  g1*s = g0*s  =>  (g0 - g1)*s = 0
    have hl : qEq (qAdd (qMul qZero c) (qMul g1 s)) (qMul g1 s) :=
      qEq_trans (qEq_add_congr (qZero_mul c) (qEq_refl _)) (qZero_add _)
    have hr : qEq (qAdd (qMul s g0) (qMul c qZero)) (qMul g0 s) :=
      qEq_trans (qEq_add_congr (qMul_comm s g0) (qMul_zero c)) (qAdd_zero _)
    have heq := qEq_trans (qEq_symm hl) (qEq_trans h10 hr)
    have hdiff : qEq (qMul (qSub g0 g1) s) qZero := by
      have h0 := (qEq_iff_sub_zero _ _).mp (qEq_symm heq)
      have hfac : qEq (qSub (qMul g0 s) (qMul g1 s)) (qMul (qSub g0 g1) s) :=
        qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qNeg_mul g1 s)))
          (qEq_symm (qAdd_mul g0 (qNeg g1) s))
      exact qEq_trans (qEq_symm hfac) h0
    cases (qMul_eq_zero_iff (qSub g0 g1) s).mp hdiff with
    | inl hg => exact Or.inl ((qEq_iff_sub_zero g0 g1).mpr hg)
    | inr hs => exact Or.inr hs
  · intro h
    cases h with
    | inl hg =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact qEq_trans (qEq_add_congr (qEq_refl _) (qZero_mul _))
          (qEq_trans (qAdd_zero _)
            (qEq_trans (qMul_comm g0 c)
              (qEq_symm (qEq_trans (qEq_add_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero _)))))
      · exact qEq_trans (qEq_add_congr (qEq_refl _) (qZero_mul _))
          (qEq_trans (qAdd_zero _)
            (qEq_trans (qEq_mul_congr hg (qEq_refl _))
              (qEq_trans (qMul_comm g1 (qNeg s))
                (qEq_symm (qEq_trans (qEq_add_congr (qMul_zero _) (qEq_refl _)) (qZero_add _))))))
      · exact qEq_trans (qEq_add_congr (qZero_mul _) (qEq_refl _))
          (qEq_trans (qZero_add _)
            (qEq_trans (qEq_mul_congr (qEq_symm hg) (qEq_refl _))
              (qEq_trans (qMul_comm g0 s)
                (qEq_symm (qEq_trans (qEq_add_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero _))))))
      · exact qEq_trans (qEq_add_congr (qZero_mul _) (qEq_refl _))
          (qEq_trans (qZero_add _)
            (qEq_trans (qMul_comm g1 c)
              (qEq_symm (qEq_trans (qEq_add_congr (qMul_zero _) (qEq_refl _)) (qZero_add _)))))
    | inr hs =>
      have hns : qEq (qNeg s) qZero := qEq_trans (qEq_neg_congr hs) (qEq_refl qZero)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact qEq_trans (qEq_add_congr (qEq_refl _) (qZero_mul _))
          (qEq_trans (qAdd_zero _)
            (qEq_trans (qMul_comm g0 c)
              (qEq_symm (qEq_trans (qEq_add_congr (qEq_refl _) (qMul_zero _)) (qAdd_zero _)))))
      · exact qEq_trans (qEq_add_congr (qEq_trans (qEq_mul_congr (qEq_refl _) hns) (qMul_zero _)) (qZero_mul _))
          (qEq_trans (qAdd_zero _)
            (qEq_symm (qEq_trans (qEq_add_congr (qMul_zero _) (qEq_trans (qEq_mul_congr hns (qEq_refl _)) (qZero_mul _))) (qAdd_zero _))))
      · exact qEq_trans (qEq_add_congr (qZero_mul _) (qEq_trans (qEq_mul_congr (qEq_refl _) hs) (qMul_zero _)))
          (qEq_trans (qAdd_zero _)
            (qEq_symm (qEq_trans (qEq_add_congr (qEq_trans (qEq_mul_congr hs (qEq_refl _)) (qZero_mul _)) (qMul_zero _)) (qAdd_zero _))))
      · exact qEq_trans (qEq_add_congr (qZero_mul _) (qEq_refl _))
          (qEq_trans (qZero_add _)
            (qEq_trans (qMul_comm g1 c)
              (qEq_symm (qEq_trans (qEq_add_congr (qMul_zero _) (qEq_refl _)) (qZero_add _)))))

theorem qknorm_nonuniform_gamma_witness :
    ∃ (g0 g1 c s : QRat),
      qEq (qAdd (qSq c) (qSq s)) qOne ∧
      ¬ qEq g0 g1 ∧
      ¬ mat2Eq (mat2Mul (diag2 g0 g1) (rot2 c s)) (mat2Mul (rot2 c s) (diag2 g0 g1)) := by
  refine ⟨qOfInt 2, qOne, ⟨3, 5, by omega⟩, ⟨4, 5, by omega⟩, ?_, ?_, ?_⟩
  · show _ = _; decide
  · show ¬ (_ = _); decide
  · intro h
    have hdisj := (qknorm_nonuniform_gamma_so2_iff _ _ _ _).mp h
    cases hdisj with
    | inl hg => exact (by show ¬ (_ = _); decide : ¬ qEq (qOfInt 2) qOne) hg
    | inr hs => exact (by show ¬ (_ = _); decide : ¬ qEq ⟨4, 5, by omega⟩ qZero) hs

/-- At `eps = 0`, uniform positive scalar rescaling preserves squared RMSNorm identically. -/
theorem qknorm_eps_zero_scalar_invariance (d : Nat) (lam : QRat) (q : Fin d → QRat)
    (hlam : ¬ qEq lam qZero)
    (hden : ¬ qEq (sumFin d (fun j => qSq (q j))) qZero) (i : Fin d) :
    let sumLam := sumFin d (fun j => qSq (qMul lam (q j)))
    have hdenLam : ¬ qEq sumLam qZero := by
      intro hz
      have hfac : qEq sumLam (qMul (qSq lam) (sumFin d (fun j => qSq (q j)))) := by
        have h1 : qEq sumLam (sumFin d (fun j => qMul (qSq lam) (qSq (q j)))) :=
          sumFin_congr d _ _ (fun j =>
            qEq_trans (qMul_assoc lam (q j) (qMul lam (q j)))
              (qEq_trans (qEq_mul_congr (qEq_refl lam)
                (qEq_trans (qEq_symm (qMul_assoc (q j) lam (q j)))
                  (qEq_trans (qEq_mul_congr (qMul_comm (q j) lam) (qEq_refl _))
                    (qMul_assoc lam (q j) (q j)))))
                (qEq_symm (qMul_assoc lam lam (qSq (q j))))))
        exact qEq_trans h1 (sumFin_mul_left d (qSq lam) _)
      have hprod0 := qEq_trans (qEq_symm hfac) hz
      cases (qMul_eq_zero_iff (qSq lam) _).mp hprod0 with
      | inl hsq => exact (qNe_zero_of_pos (qSq_pos_of_ne_zero hlam)) hsq
      | inr hd0 => exact hden hd0
    qEq (qMul (qSq (qMul lam (q i))) (qInv sumLam hdenLam))
        (qMul (qSq (q i)) (qInv (sumFin d (fun j => qSq (q j))) hden)) := by
  intro sumLam hdenLam
  have hfac : qEq sumLam (qMul (qSq lam) (sumFin d (fun j => qSq (q j)))) := by
    have h1 : qEq sumLam (sumFin d (fun j => qMul (qSq lam) (qSq (q j)))) :=
      sumFin_congr d _ _ (fun j =>
        qEq_trans (qMul_assoc lam (q j) (qMul lam (q j)))
          (qEq_trans (qEq_mul_congr (qEq_refl lam)
            (qEq_trans (qEq_symm (qMul_assoc (q j) lam (q j)))
              (qEq_trans (qEq_mul_congr (qMul_comm (q j) lam) (qEq_refl _))
                (qMul_assoc lam (q j) (q j)))))
            (qEq_symm (qMul_assoc lam lam (qSq (q j))))))
    exact qEq_trans h1 (sumFin_mul_left d (qSq lam) _)
  have hnum : qEq (qSq (qMul lam (q i))) (qMul (qSq lam) (qSq (q i))) :=
    qEq_trans (qMul_assoc lam (q i) (qMul lam (q i)))
      (qEq_trans (qEq_mul_congr (qEq_refl lam)
        (qEq_trans (qEq_symm (qMul_assoc (q i) lam (q i)))
          (qEq_trans (qEq_mul_congr (qMul_comm (q i) lam) (qEq_refl _))
            (qMul_assoc lam (q i) (q i)))))
        (qEq_symm (qMul_assoc lam lam (qSq (q i)))))
  -- Multiply both sides by sumLam * sumOrig (both nonzero):
  let sumOrig := sumFin d (fun j => qSq (q j))
  have hprod_ne : ¬ qEq (qMul sumLam sumOrig) qZero := by
    intro h0
    cases (qMul_eq_zero_iff sumLam sumOrig).mp h0 with
    | inl h => exact hdenLam h
    | inr h => exact hden h
  apply qEq_mul_cancel_right hprod_ne
  have hL : qEq (qMul (qMul (qSq (qMul lam (q i))) (qInv sumLam hdenLam)) (qMul sumLam sumOrig))
                (qMul (qSq (qMul lam (q i))) sumOrig) := by
    let numLam := qSq (qMul lam (q i))
    have s1 := qMul_assoc numLam (qInv sumLam hdenLam) (qMul sumLam sumOrig)
    have s2 := qEq_mul_congr (qEq_refl numLam) (qEq_symm (qMul_assoc (qInv sumLam hdenLam) sumLam sumOrig))
    have s3 := qEq_mul_congr (qEq_refl numLam)
      (qEq_trans (qEq_mul_congr (qInv_mul_cancel sumLam hdenLam) (qEq_refl sumOrig)) (qOne_mul sumOrig))
    exact qEq_trans s1 (qEq_trans s2 s3)
  have hR : qEq (qMul (qMul (qSq (q i)) (qInv sumOrig hden)) (qMul sumLam sumOrig))
                (qMul (qSq (q i)) sumLam) := by
    let numOrig := qSq (q i)
    have s1 := qMul_assoc numOrig (qInv sumOrig hden) (qMul sumLam sumOrig)
    have s2 := qEq_mul_congr (qEq_refl numOrig)
      (qEq_mul_congr (qEq_refl (qInv sumOrig hden)) (qMul_comm sumLam sumOrig))
    have s3 := qEq_mul_congr (qEq_refl numOrig) (qEq_symm (qMul_assoc (qInv sumOrig hden) sumOrig sumLam))
    have s4 := qEq_mul_congr (qEq_refl numOrig)
      (qEq_trans (qEq_mul_congr (qInv_mul_cancel sumOrig hden) (qEq_refl sumLam)) (qOne_mul sumLam))
    exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))
  have hMid : qEq (qMul (qSq (qMul lam (q i))) sumOrig) (qMul (qSq (q i)) sumLam) :=
    qEq_trans (qEq_mul_congr hnum (qEq_refl sumOrig))
      (qEq_trans (qMul_assoc (qSq lam) (qSq (q i)) sumOrig)
        (qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_comm _ _))
          (qEq_trans (qEq_symm (qMul_assoc (qSq lam) sumOrig (qSq (q i))))
            (qEq_trans (qMul_comm (qMul (qSq lam) sumOrig) (qSq (q i)))
              (qEq_mul_congr (qEq_refl _) (qEq_symm hfac))))))
  exact qEq_trans hL (qEq_trans hMid (qEq_symm hR))

/-- At `eps > 0`, even uniform scalar rescaling `lam` with `lam^2 ≠ 1` breaks RMSNorm! -/
theorem qknorm_eps_pos_scalar_obstruction (lam qi ms eps : QRat)
    (heps : qPos eps) (hqi : ¬ qEq qi qZero) (hlam_sq : ¬ qEq (qSq lam) qOne) :
    ¬ qEq (qMul (qMul (qSq lam) (qSq qi)) (qAdd ms eps))
          (qMul (qSq qi) (qAdd (qMul (qSq lam) ms) eps)) := by
  intro heq
  -- LHS = lam^2 * qi^2 * ms + lam^2 * qi^2 * eps
  -- RHS = qi^2 * lam^2 * ms + qi^2 * eps
  -- Subtracting common term => (lam^2 - 1) * qi^2 * eps = 0, impossible!
  have hL : qEq (qMul (qMul (qSq lam) (qSq qi)) (qAdd ms eps))
                (qAdd (qMul (qMul (qSq lam) (qSq qi)) eps) (qMul (qMul (qSq lam) (qSq qi)) ms)) :=
    qEq_trans (qMul_add _ ms eps) (qAdd_comm _ _)
  have hR : qEq (qMul (qSq qi) (qAdd (qMul (qSq lam) ms) eps))
                (qAdd (qMul (qSq qi) eps) (qMul (qMul (qSq lam) (qSq qi)) ms)) := by
    have t1 := qMul_add (qSq qi) (qMul (qSq lam) ms) eps
    have t2 : qEq (qMul (qSq qi) (qMul (qSq lam) ms)) (qMul (qMul (qSq lam) (qSq qi)) ms) :=
      qEq_trans (qEq_symm (qMul_assoc _ _ _)) (qEq_mul_congr (qMul_comm _ _) (qEq_refl ms))
    exact qEq_trans t1 (qEq_trans (qEq_add_congr t2 (qEq_refl _)) (qAdd_comm _ _))
  have hc := qEq_of_add_cancel (qEq_trans (qEq_symm hL) (qEq_trans heq hR))
  have hc2 := qEq_mul_cancel_right (qNe_zero_of_pos heps) hc
  have hc3 : qEq (qMul (qSq lam) (qSq qi)) (qMul qOne (qSq qi)) :=
    qEq_trans hc2 (qEq_symm (qOne_mul (qSq qi)))
  have hc4 := qEq_mul_cancel_right (qNe_zero_of_pos (qSq_pos_of_ne_zero hqi)) hc3
  exact hlam_sq hc4

/-- Exact Residual QK-Norm Symmetry: when QK-Norm gains are pair-uniform (`gamma_{2p} = gamma_{2p+1}`),
    plane-wise `SO(2)^{d_h/2}` preserves head squared norm (for ALL `eps >= 0`), commutes with
    `diag(gamma)`, AND preserves the full QK-Norm + RoPE attention logit identically! -/
theorem qknorm_pair_uniform_so2_residual_symmetry (P : Nat)
    (cp sp cm sm cn sn gq gk : Fin P → QRat)
    (hunit : ∀ p, qEq (qAdd (qSq (cp p)) (qSq (sp p))) qOne)
    (q k : Fin P → Vec2) :
    qEq (sumFin P (fun p => normSq2 (mat2VecMul (rot2 (cp p) (sp p)) (q p))))
        (sumFin P (fun p => normSq2 (q p))) ∧
    qEq (sumFin P (fun p => normSq2 (mat2VecMul (rot2 (cp p) (sp p)) (k p))))
        (sumFin P (fun p => normSq2 (k p))) ∧
    qEq (sumFin P (fun p =>
          dot2 (mat2VecMul (rot2 (cm p) (sm p))
                 (mat2VecMul (diag2 (gq p) (gq p))
                   (mat2VecMul (rot2 (cp p) (sp p)) (q p))))
               (mat2VecMul (rot2 (cn p) (sn p))
                 (mat2VecMul (diag2 (gk p) (gk p))
                   (mat2VecMul (rot2 (cp p) (sp p)) (k p))))))
        (sumFin P (fun p =>
          dot2 (mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (diag2 (gq p) (gq p)) (q p)))
               (mat2VecMul (rot2 (cn p) (sn p)) (mat2VecMul (diag2 (gk p) (gk p)) (k p))))) := by
  refine ⟨sumFin_congr P _ _ (fun p => normSq2_rot2_invariance (cp p) (sp p) (hunit p) (q p)),
          sumFin_congr P _ _ (fun p => normSq2_rot2_invariance (cp p) (sp p) (hunit p) (k p)),
          sumFin_congr P _ _ ?_⟩
  intro p
  have hcomm_q := (qknorm_nonuniform_gamma_so2_iff (gq p) (gq p) (cp p) (sp p)).mpr (Or.inl (qEq_refl _))
  have hcomm_k := (qknorm_nonuniform_gamma_so2_iff (gk p) (gk p) (cp p) (sp p)).mpr (Or.inl (qEq_refl _))
  have hq : vec2Eq (mat2VecMul (diag2 (gq p) (gq p)) (mat2VecMul (rot2 (cp p) (sp p)) (q p)))
                   (mat2VecMul (rot2 (cp p) (sp p)) (mat2VecMul (diag2 (gq p) (gq p)) (q p))) :=
    let s1 := mat2VecMul_assoc (diag2 (gq p) (gq p)) (rot2 (cp p) (sp p)) (q p)
    let s2 := mat2VecMul_congr hcomm_q ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_assoc (rot2 (cp p) (sp p)) (diag2 (gq p) (gq p)) (q p)
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  have hk : vec2Eq (mat2VecMul (diag2 (gk p) (gk p)) (mat2VecMul (rot2 (cp p) (sp p)) (k p)))
                   (mat2VecMul (rot2 (cp p) (sp p)) (mat2VecMul (diag2 (gk p) (gk p)) (k p))) :=
    let s1 := mat2VecMul_assoc (diag2 (gk p) (gk p)) (rot2 (cp p) (sp p)) (k p)
    let s2 := mat2VecMul_congr hcomm_k ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_assoc (rot2 (cp p) (sp p)) (diag2 (gk p) (gk p)) (k p)
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  have hstep1 := dot2_congr
    (mat2VecMul_congr (A := rot2 (cm p) (sm p)) (B := rot2 (cm p) (sm p))
      ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩ hq)
    (mat2VecMul_congr (A := rot2 (cn p) (sn p)) (B := rot2 (cn p) (sn p))
      ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩ hk)
  -- Since cstarNormSq (cp p) (sp p) = 1, cstarTransposeInv = rot2 (cp p) (sp p)!
  have hne : ¬ qEq (cstarNormSq (cp p) (sp p)) qZero := by
    intro h0
    have h1 := qEq_trans (qEq_symm (hunit p)) h0
    change 1 * 1 = 0 * 1 at h1; omega
  have hinv_eq : mat2Eq (cstarTransposeInv (cp p) (sp p) hne) (rot2 (cp p) (sp p)) := by
    have hinv1 : qEq (qInv (cstarNormSq (cp p) (sp p)) hne) qOne :=
      qEq_trans (qEq_symm (qMul_one _))
        (qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_symm (hunit p)))
          (qInv_mul_cancel (cstarNormSq (cp p) (sp p)) hne))
    refine ⟨qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _),
            qEq_neg_congr (qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _)),
            qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _),
            qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _)⟩
  let qg := mat2VecMul (diag2 (gq p) (gq p)) (q p)
  let kg := mat2VecMul (diag2 (gk p) (gk p)) (k p)
  have hstep2 := dot2_congr
    (u1 := mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (rot2 (cp p) (sp p)) qg))
    (u2 := mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (rot2 (cp p) (sp p)) qg))
    ⟨qEq_refl _, qEq_refl _⟩
    (mat2VecMul_congr (A := rot2 (cn p) (sn p)) (B := rot2 (cn p) (sn p))
      ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩
      (mat2VecMul_congr ⟨qEq_symm hinv_eq.1, qEq_symm hinv_eq.2.1,
                         qEq_symm hinv_eq.2.2.1, qEq_symm hinv_eq.2.2.2⟩
        (u := kg) (v := kg) ⟨qEq_refl _, qEq_refl _⟩))
  have hstep3 := rope_qk_single_plane_invariance (cp p) (sp p) (cm p) (sm p) (cn p) (sn p) hne qg kg
  exact qEq_trans hstep1 (qEq_trans hstep2 hstep3)

theorem qknorm_sign_flip_always_exact (P : Nat)
    (sgn cm sm cn sn gq0 gq1 gk0 gk1 : Fin P → QRat)
    (hsgn : ∀ p, qEq (qSq (sgn p)) qOne)
    (q k : Fin P → Vec2) :
    qEq (sumFin P (fun p => normSq2 (mat2VecMul (rot2 (sgn p) qZero) (q p))))
        (sumFin P (fun p => normSq2 (q p))) ∧
    qEq (sumFin P (fun p =>
          dot2 (mat2VecMul (rot2 (cm p) (sm p))
                 (mat2VecMul (diag2 (gq0 p) (gq1 p))
                   (mat2VecMul (rot2 (sgn p) qZero) (q p))))
               (mat2VecMul (rot2 (cn p) (sn p))
                 (mat2VecMul (diag2 (gk0 p) (gk1 p))
                   (mat2VecMul (rot2 (sgn p) qZero) (k p))))))
        (sumFin P (fun p =>
          dot2 (mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (diag2 (gq0 p) (gq1 p)) (q p)))
               (mat2VecMul (rot2 (cn p) (sn p)) (mat2VecMul (diag2 (gk0 p) (gk1 p)) (k p))))) := by
  have hunit : ∀ p, qEq (qAdd (qSq (sgn p)) (qSq qZero)) qOne := fun p =>
    qEq_trans (qEq_add_congr (hsgn p) (qMul_zero qZero)) (qAdd_zero qOne)
  refine ⟨sumFin_congr P _ _ (fun p => normSq2_rot2_invariance (sgn p) qZero (hunit p) (q p)),
          sumFin_congr P _ _ ?_⟩
  intro p
  have hcomm_q := (qknorm_nonuniform_gamma_so2_iff (gq0 p) (gq1 p) (sgn p) qZero).mpr (Or.inr (qEq_refl qZero))
  have hcomm_k := (qknorm_nonuniform_gamma_so2_iff (gk0 p) (gk1 p) (sgn p) qZero).mpr (Or.inr (qEq_refl qZero))
  have hq : vec2Eq (mat2VecMul (diag2 (gq0 p) (gq1 p)) (mat2VecMul (rot2 (sgn p) qZero) (q p)))
                   (mat2VecMul (rot2 (sgn p) qZero) (mat2VecMul (diag2 (gq0 p) (gq1 p)) (q p))) :=
    let s1 := mat2VecMul_assoc (diag2 (gq0 p) (gq1 p)) (rot2 (sgn p) qZero) (q p)
    let s2 := mat2VecMul_congr hcomm_q ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_assoc (rot2 (sgn p) qZero) (diag2 (gq0 p) (gq1 p)) (q p)
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  have hk : vec2Eq (mat2VecMul (diag2 (gk0 p) (gk1 p)) (mat2VecMul (rot2 (sgn p) qZero) (k p)))
                   (mat2VecMul (rot2 (sgn p) qZero) (mat2VecMul (diag2 (gk0 p) (gk1 p)) (k p))) :=
    let s1 := mat2VecMul_assoc (diag2 (gk0 p) (gk1 p)) (rot2 (sgn p) qZero) (k p)
    let s2 := mat2VecMul_congr hcomm_k ⟨qEq_refl _, qEq_refl _⟩
    let s3 := mat2VecMul_assoc (rot2 (sgn p) qZero) (diag2 (gk0 p) (gk1 p)) (k p)
    ⟨qEq_trans (qEq_symm s1.1) (qEq_trans s2.1 s3.1),
     qEq_trans (qEq_symm s1.2) (qEq_trans s2.2 s3.2)⟩
  have hstep1 := dot2_congr
    (mat2VecMul_congr (A := rot2 (cm p) (sm p)) (B := rot2 (cm p) (sm p))
      ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩ hq)
    (mat2VecMul_congr (A := rot2 (cn p) (sn p)) (B := rot2 (cn p) (sn p))
      ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩ hk)
  have hne : ¬ qEq (cstarNormSq (sgn p) qZero) qZero := by
    intro h0
    have h1 := qEq_trans (qEq_symm (hunit p)) h0
    change 1 * 1 = 0 * 1 at h1; omega
  have hinv_eq : mat2Eq (cstarTransposeInv (sgn p) qZero hne) (rot2 (sgn p) qZero) := by
    have hinv1 : qEq (qInv (cstarNormSq (sgn p) qZero) hne) qOne :=
      qEq_trans (qEq_symm (qMul_one _))
        (qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_symm (hunit p)))
          (qInv_mul_cancel (cstarNormSq (sgn p) qZero) hne))
    refine ⟨qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _),
            qEq_neg_congr (qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _)),
            qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _),
            qEq_trans (qEq_mul_congr hinv1 (qEq_refl _)) (qOne_mul _)⟩
  let qg := mat2VecMul (diag2 (gq0 p) (gq1 p)) (q p)
  let kg := mat2VecMul (diag2 (gk0 p) (gk1 p)) (k p)
  have hstep2 := dot2_congr
    (u1 := mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (rot2 (sgn p) qZero) qg))
    (u2 := mat2VecMul (rot2 (cm p) (sm p)) (mat2VecMul (rot2 (sgn p) qZero) qg))
    ⟨qEq_refl _, qEq_refl _⟩
    (mat2VecMul_congr (A := rot2 (cn p) (sn p)) (B := rot2 (cn p) (sn p))
      ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩
      (mat2VecMul_congr ⟨qEq_symm hinv_eq.1, qEq_symm hinv_eq.2.1,
                         qEq_symm hinv_eq.2.2.1, qEq_symm hinv_eq.2.2.2⟩
        (u := kg) (v := kg) ⟨qEq_refl _, qEq_refl _⟩))
  have hstep3 := rope_qk_single_plane_invariance (sgn p) qZero (cm p) (sm p) (cn p) (sn p) hne qg kg
  exact qEq_trans hstep1 (qEq_trans hstep2 hstep3)

/-! ## Section 4 (Theorem Family 3): SwiGLU `up -> down`, `gate` Obstruction, & Shared Pre-LN -/

def swigluOutput (d_model d_ff : Nat) (phi : QRat → QRat)
    (W_gate W_up : Fin d_ff → Fin d_model → QRat)
    (W_down : Fin d_model → Fin d_ff → QRat)
    (x : Fin d_model → QRat) : Fin d_model → QRat :=
  matVecMul d_model d_ff W_down
    (fun j => qMul (phi (matVecMul d_ff d_model W_gate x j))
                   (matVecMul d_ff d_model W_up x j))

theorem swiglu_up_down_diag_invariance (d_model d_ff : Nat) (phi : QRat → QRat)
    (W_gate W_up : Fin d_ff → Fin d_model → QRat)
    (W_down : Fin d_model → Fin d_ff → QRat)
    (d d_inv : Fin d_ff → QRat)
    (hinv : ∀ j, qEq (qMul (d j) (d_inv j)) qOne)
    (x : Fin d_model → QRat) :
    VecEq d_model
      (swigluOutput d_model d_ff phi W_gate
        (matMul d_ff d_ff d_model (diagMat d_ff d_inv) W_up)
        (matMul d_model d_ff d_ff W_down (diagMat d_ff d)) x)
      (swigluOutput d_model d_ff phi W_gate W_up W_down x) := by
  intro i
  apply sumFin_congr
  intro j
  have hw_down := matMul_diag_right d_model d_ff W_down d i j
  have hw_up : qEq (matVecMul d_ff d_model (matMul d_ff d_ff d_model (diagMat d_ff d_inv) W_up) x j)
                   (qMul (d_inv j) (matVecMul d_ff d_model W_up x j)) :=
    qEq_trans (matVecMul_assoc d_ff d_ff d_model (diagMat d_ff d_inv) W_up x j)
      (matVecMul_diag d_ff d_inv (matVecMul d_ff d_model W_up x) j)
  let g := phi (matVecMul d_ff d_model W_gate x j)
  let u := matVecMul d_ff d_model W_up x j
  have h1 := qEq_mul_congr hw_down (qEq_mul_congr (qEq_refl g) hw_up)
  -- (W_down i j * d j) * (g * (d_inv j * u)) = W_down i j * (g * u)
  have h2 : qEq (qMul (qMul (W_down i j) (d j)) (qMul g (qMul (d_inv j) u)))
                (qMul (W_down i j) (qMul g u)) := by
    have s1 := qMul_assoc (W_down i j) (d j) (qMul g (qMul (d_inv j) u))
    have s2 : qEq (qMul (d j) (qMul g (qMul (d_inv j) u))) (qMul g u) := by
      have a1 := qEq_symm (qMul_assoc (d j) g (qMul (d_inv j) u))
      have a2 := qEq_mul_congr (qMul_comm (d j) g) (qEq_refl (qMul (d_inv j) u))
      have a3 := qMul_assoc g (d j) (qMul (d_inv j) u)
      have a4 := qEq_mul_congr (qEq_refl g) (qEq_symm (qMul_assoc (d j) (d_inv j) u))
      have a5 := qEq_mul_congr (qEq_refl g)
        (qEq_trans (qEq_mul_congr (hinv j) (qEq_refl u)) (qOne_mul u))
      exact qEq_trans a1 (qEq_trans a2 (qEq_trans a3 (qEq_trans a4 a5)))
    exact qEq_trans s1 (qEq_mul_congr (qEq_refl _) s2)
  exact qEq_trans h1 h2

/-- Universal Hadamard Maximality: a matrix `M` commutes with Hadamard multiplication
    by ALL gate vectors `a` iff `M` is strictly diagonal (`M i j = 0` for `i ≠ j`). -/
theorem swiglu_hadamard_maximality_iff (d_ff : Nat) (M : Fin d_ff → Fin d_ff → QRat) :
    (∀ (a u : Fin d_ff → QRat) (i : Fin d_ff),
      qEq (qMul (a i) (matVecMul d_ff d_ff M u i))
          (matVecMul d_ff d_ff M (fun j => qMul (a j) (u j)) i)) ↔
    (∀ (i j : Fin d_ff), i.val ≠ j.val → qEq (M i j) qZero) := by
  constructor
  · intro hcomm i j hne
    let a : Fin d_ff → QRat := fun k => deltaQ i.val k.val
    let u : Fin d_ff → QRat := fun k => deltaQ j.val k.val
    have hinst := hcomm a u i
    have hL : qEq (qMul (a i) (matVecMul d_ff d_ff M u i)) (M i j) := by
      have hai : a i = qOne := by show (if i.val = i.val then qOne else qZero) = qOne; rw [ite_of_true rfl]
      have hmv : qEq (matVecMul d_ff d_ff M u i) (M i j) := by
        have h1 : qEq (sumFin d_ff (fun k => qMul (M i k) (deltaQ j.val k.val)))
                      (sumFin d_ff (fun k => qMul (deltaQ j.val k.val) (M i k))) :=
          sumFin_congr d_ff _ _ (fun k => qMul_comm _ _)
        exact qEq_trans h1 (sumFin_delta_left d_ff j (fun k => M i k))
      rw [hai]
      exact qEq_trans (qOne_mul _) hmv
    have hR : qEq (matVecMul d_ff d_ff M (fun k => qMul (a k) (u k)) i) qZero := by
      have hz : ∀ k : Fin d_ff, qEq (qMul (M i k) (qMul (a k) (u k))) qZero := by
        intro k
        by_cases hki : i.val = k.val
        · have hkj : j.val ≠ k.val := by omega
          have huk : u k = qZero := by show (if j.val = k.val then qOne else qZero) = qZero; rw [ite_of_false hkj]
          rw [huk]
          exact qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_zero _)) (qMul_zero _)
        · have hak : a k = qZero := by show (if i.val = k.val then qOne else qZero) = qZero; rw [ite_of_false hki]
          rw [hak]
          exact qEq_trans (qEq_mul_congr (qEq_refl _) (qZero_mul _)) (qMul_zero _)
      exact qEq_trans (sumFin_congr d_ff _ _ hz) (sumFin_zero d_ff)
    exact qEq_trans (qEq_symm hL) (qEq_trans hinst hR)
  · intro hdiag a u i
    have hM_eq : qEq (matVecMul d_ff d_ff M u i) (qMul (M i i) (u i)) := by
      have hc : qEq (sumFin d_ff (fun j => qMul (M i j) (u j)))
                    (sumFin d_ff (fun j => qMul (deltaQ i.val j.val) (qMul (M i j) (u j)))) := by
        apply sumFin_congr
        intro j
        by_cases hij : i.val = j.val
        · have hd : deltaQ i.val j.val = qOne := by unfold deltaQ; rw [ite_of_true hij]
          rw [hd]
          exact qEq_symm (qOne_mul _)
        · have hd : deltaQ i.val j.val = qZero := by unfold deltaQ; rw [ite_of_false hij]
          rw [hd]
          exact qEq_trans (qEq_mul_congr (hdiag i j hij) (qEq_refl _))
            (qEq_trans (qZero_mul _) (qEq_symm (qZero_mul _)))
      exact qEq_trans hc (sumFin_delta_left d_ff i (fun j => qMul (M i j) (u j)))
    have hM_au : qEq (matVecMul d_ff d_ff M (fun j => qMul (a j) (u j)) i)
                     (qMul (M i i) (qMul (a i) (u i))) := by
      have hc : qEq (sumFin d_ff (fun j => qMul (M i j) (qMul (a j) (u j))))
                    (sumFin d_ff (fun j => qMul (deltaQ i.val j.val) (qMul (M i j) (qMul (a j) (u j))))) := by
        apply sumFin_congr
        intro j
        by_cases hij : i.val = j.val
        · have hd : deltaQ i.val j.val = qOne := by unfold deltaQ; rw [ite_of_true hij]
          rw [hd]
          exact qEq_symm (qOne_mul _)
        · have hd : deltaQ i.val j.val = qZero := by unfold deltaQ; rw [ite_of_false hij]
          rw [hd]
          exact qEq_trans (qEq_mul_congr (hdiag i j hij) (qEq_refl _))
            (qEq_trans (qZero_mul _) (qEq_symm (qZero_mul _)))
      exact qEq_trans hc (sumFin_delta_left d_ff i (fun j => qMul (M i j) (qMul (a j) (u j))))
    have hswap : qEq (qMul (a i) (qMul (M i i) (u i))) (qMul (M i i) (qMul (a i) (u i))) :=
      qEq_trans (qEq_symm (qMul_assoc _ _ _))
        (qEq_trans (qEq_mul_congr (qMul_comm _ _) (qEq_refl _)) (qMul_assoc _ _ _))
    exact qEq_trans (qEq_mul_congr (qEq_refl (a i)) hM_eq) (qEq_trans hswap (qEq_symm hM_au))

theorem swiglu_nondiag_obstruction_witness :
    ∃ (M M_inv : Fin 2 → Fin 2 → QRat) (a u : Fin 2 → QRat),
      MatEq 2 2 (matMul 2 2 2 M_inv M) (eyeMat 2) ∧
      ¬ VecEq 2 (matVecMul 2 2 M_inv (fun j => qMul (a j) (matVecMul 2 2 M u j)))
                (fun j => qMul (a j) (u j)) := by
  let M : Fin 2 → Fin 2 → QRat := fun i j =>
    if i.val = 0 ∧ j.val = 1 then qOne else deltaQ i.val j.val
  let Minv : Fin 2 → Fin 2 → QRat := fun i j =>
    if i.val = 0 ∧ j.val = 1 then qNeg qOne else deltaQ i.val j.val
  let a : Fin 2 → QRat := fun i => if i.val = 0 then qOne else qZero
  let u : Fin 2 → QRat := fun i => if i.val = 0 then qZero else qOne
  refine ⟨M, Minv, a, u, ?_, ?_⟩
  · intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · intro hvec
    have h0 := hvec ⟨0, by omega⟩
    have hbad : ¬ qEq (matVecMul 2 2 Minv (fun j => qMul (a j) (matVecMul 2 2 M u j)) ⟨0, by omega⟩)
                      (qMul (a ⟨0, by omega⟩) (u ⟨0, by omega⟩)) := by
      show ¬ (_ = _); decide
    exact hbad h0

/-- Universal SiLU `gate` (`1/3` FFN output-side) Obstruction: for ANY strictly increasing
    gating factor `g : QRat → QRat` and `phi z := z * g z`, NO nontrivial scaling `lam ≠ 1`
    satisfies `phi (lam * z) = lam * phi z` at any `z ≠ 0`. -/
theorem silu_gate_homogeneity_obstruction (g : QRat → QRat)
    (hmono : ∀ x y, qLt x y → qLt (g x) (g y))
    (lam z : QRat) (hlam0 : ¬ qEq lam qZero) (hlam1 : ¬ qEq lam qOne) (hz : ¬ qEq z qZero) :
    ¬ qEq (qMul (qMul lam z) (g (qMul lam z))) (qMul lam (qMul z (g z))) := by
  intro heq
  have hre : qEq (qMul (qMul lam z) (g (qMul lam z))) (qMul (qMul lam z) (g z)) :=
    qEq_trans heq (qEq_symm (qMul_assoc lam z (g z)))
  have hlz_ne : ¬ qEq (qMul lam z) qZero := by
    intro h0
    cases (qMul_eq_zero_iff lam z).mp h0 with
    | inl h => exact hlam0 h
    | inr h => exact hz h
  have hg_eq : qEq (g (qMul lam z)) (g z) :=
    qEq_mul_cancel_right hlz_ne
      (qEq_trans (qMul_comm _ _) (qEq_trans hre (qMul_comm _ _)))
  have hneq : ¬ qEq (qMul lam z) z := by
    intro h
    have h1 := qEq_mul_cancel_right hz (qEq_trans h (qEq_symm (qOne_mul z)))
    exact hlam1 h1
  -- Trichotomy on `(lam * z)` vs `z` via Int numerator cross-products:
  have htr : qLt (qMul lam z) z ∨ qLt z (qMul lam z) := by
    change (qMul lam z).num * z.den < z.num * (qMul lam z).den ∨
           z.num * (qMul lam z).den < (qMul lam z).num * z.den
    have hne_int : (qMul lam z).num * z.den ≠ z.num * (qMul lam z).den := hneq
    omega
  cases htr with
  | inl hlt =>
    have hglt := hmono _ _ hlt
    change (g (qMul lam z)).num * (g z).den < (g z).num * (g (qMul lam z)).den at hglt
    change (g (qMul lam z)).num * (g z).den = (g z).num * (g (qMul lam z)).den at hg_eq
    omega
  | inr hgt =>
    have hggt := hmono _ _ hgt
    change (g z).num * (g (qMul lam z)).den < (g (qMul lam z)).num * (g z).den at hggt
    change (g (qMul lam z)).num * (g z).den = (g z).num * (g (qMul lam z)).den at hg_eq
    omega

/-- Concrete exact-`Q` algebraic sigmoid `g_rat(z) = (1 + z / (1 + |z|)) / 2` proving
    strict monotonicity on all of `Q` and instantiating `silu_gate_homogeneity_obstruction`. -/
def qAbs (z : QRat) : QRat := if 0 ≤ z.num then z else qNeg z

def ratSigmoid (z : QRat) : QRat :=
  let den1 := qAdd qOne (qAbs z)
  have hpos : qPos den1 := by
    unfold den1 qAbs
    split
    · next h => exact qPos_add_of_pos_nonneg (by show 0 < 1; omega) h
    · next h => exact qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -z.num; omega)
  qMul ⟨1, 2, by omega⟩ (qAdd qOne (qMul z (qInv den1 (qNe_zero_of_pos hpos))))

theorem ratSigmoid_strict_mono (x y : QRat) (hxy : qLt x y) :
    qLt (ratSigmoid x) (ratSigmoid y) := by
  -- Note: x/(1+|x|) < y/(1+|y|) <=> x*(1+|y|) < y*(1+|x|) <=> x - y + x*|y| - y*|x| < 0!
  -- Case split on signs of x.num and y.num (3 valid cases since x < y):
  --   1) 0 <= x < y: x*(1+y) - y*(1+x) = x - y < 0
  --   2) x < 0 <= y: x*(1+y) < 0 <= y*(1-x)
  --   3) x < y < 0: x*(1-y) - y*(1-x) = x - y < 0
  unfold ratSigmoid
  -- Show `(1 + x/(1+|x|)) < (1 + y/(1+|y|))`, then multiply by `1/2`:
  have h12 : qLt (qMul x (qInv (qAdd qOne (qAbs x)) (by
      unfold qAbs; split
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) h)
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -x.num; omega)))))
    (qMul y (qInv (qAdd qOne (qAbs y)) (by
      unfold qAbs; split
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) h)
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -y.num; omega))))) := by
    let dx := qAdd qOne (qAbs x)
    let dy := qAdd qOne (qAbs y)
    have hdx_pos : qPos dx := by
      unfold dx qAbs; split
      · next h => exact qPos_add_of_pos_nonneg (by show 0 < 1; omega) h
      · next h => exact qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -x.num; omega)
    have hdy_pos : qPos dy := by
      unfold dy qAbs; split
      · next h => exact qPos_add_of_pos_nonneg (by show 0 < 1; omega) h
      · next h => exact qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -y.num; omega)
    have hdx_ne := qNe_zero_of_pos hdx_pos
    have hdy_ne := qNe_zero_of_pos hdy_pos
    -- Cross-multiply by positive `dx * dy`:
    have hcross : qLt (qMul x dy) (qMul y dx) := by
      change x.num * dy.num * (y.den * dx.den) < y.num * dx.num * (x.den * dy.den)
      unfold dx dy qAbs
      have hxd : 0 < x.den := x.den_pos
      have hyd : 0 < y.den := y.den_pos
      change x.num * y.den < y.num * x.den at hxy
      by_cases hx0 : 0 ≤ x.num <;> by_cases hy0 : 0 ≤ y.num
      · rw [ite_of_true hx0, ite_of_true hy0]
        show x.num * (1 * y.den + y.num * 1) * (y.den * (1 * x.den)) <
             y.num * (1 * x.den + x.num * 1) * (x.den * (1 * y.den))
        repeat rw [Int.one_mul]
        repeat rw [Int.mul_one]
        have hdiff : y.num * (x.den + x.num) * (x.den * y.den) -
                     x.num * (y.den + y.num) * (y.den * x.den) =
                     (y.num * x.den - x.num * y.den) * (x.den * y.den) := by
          rw [Int.mul_comm y.den x.den, ← Int.sub_mul]
          apply congrArg (fun t => t * (x.den * y.den))
          rw [Int.mul_add, Int.mul_add, Int.mul_comm x.num y.num]
          omega
        have hpos : 0 < (y.num * x.den - x.num * y.den) * (x.den * y.den) :=
          Int.mul_pos (by omega) (Int.mul_pos hxd hyd)
        omega
      · have hcontra : 0 ≤ x.num * y.den := Int.mul_nonneg hx0 (by omega)
        have hneg : y.num * x.den < 0 := by
          have : 0 < (-y.num) * x.den := Int.mul_pos (by omega) hxd
          rw [Int.neg_mul] at this; omega
        omega
      · rw [ite_of_false hx0, ite_of_true hy0]
        show x.num * (1 * y.den + y.num * 1) * (y.den * (1 * x.den)) <
             y.num * (1 * x.den + (-x.num) * 1) * (x.den * (1 * y.den))
        repeat rw [Int.one_mul]
        repeat rw [Int.mul_one]
        have hLneg : x.num * (y.den + y.num) * (y.den * x.den) < 0 := by
          have h1 : 0 < (-x.num) * (y.den + y.num) := Int.mul_pos (by omega) (by omega)
          have h2 : 0 < ((-x.num) * (y.den + y.num)) * (y.den * x.den) :=
            Int.mul_pos h1 (Int.mul_pos hyd hxd)
          rw [Int.neg_mul, Int.neg_mul] at h2
          omega
        have hRnn : 0 ≤ y.num * (x.den + -x.num) * (x.den * y.den) :=
          Int.mul_nonneg (Int.mul_nonneg hy0 (by omega)) (by have := Int.mul_pos hxd hyd; omega)
        omega
      · rw [ite_of_false hx0, ite_of_false hy0]
        show x.num * (1 * y.den + (-y.num) * 1) * (y.den * (1 * x.den)) <
             y.num * (1 * x.den + (-x.num) * 1) * (x.den * (1 * y.den))
        repeat rw [Int.one_mul]
        repeat rw [Int.mul_one]
        have hdiff : y.num * (x.den + -x.num) * (x.den * y.den) -
                     x.num * (y.den + -y.num) * (y.den * x.den) =
                     (y.num * x.den - x.num * y.den) * (x.den * y.den) := by
          rw [Int.mul_comm y.den x.den, ← Int.sub_mul]
          apply congrArg (fun t => t * (x.den * y.den))
          rw [Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg, Int.mul_comm x.num y.num]
          omega
        have hpos : 0 < (y.num * x.den - x.num * y.den) * (x.den * y.den) :=
          Int.mul_pos (by omega) (Int.mul_pos hxd hyd)
        omega
    -- Now cancel positive `dx * dy` back into `(x * dx^{-1}) < (y * dy^{-1})`:
    have hmul_pos : qPos (qMul dx dy) := qPos_mul hdx_pos hdy_pos
    have hL : qEq (qMul (qMul x (qInv dx hdx_ne)) (qMul dx dy)) (qMul x dy) := by
      exact qEq_trans (qMul_assoc x (qInv dx hdx_ne) (qMul dx dy))
        (qEq_mul_congr (qEq_refl x)
          (qEq_trans (qEq_symm (qMul_assoc (qInv dx hdx_ne) dx dy))
            (qEq_trans (qEq_mul_congr (qInv_mul_cancel dx hdx_ne) (qEq_refl dy)) (qOne_mul dy))))
    have hR : qEq (qMul (qMul y (qInv dy hdy_ne)) (qMul dx dy)) (qMul y dx) := by
      exact qEq_trans (qMul_assoc y (qInv dy hdy_ne) (qMul dx dy))
        (qEq_mul_congr (qEq_refl y)
          (qEq_trans (qEq_mul_congr (qEq_refl _) (qMul_comm dx dy))
            (qEq_trans (qEq_symm (qMul_assoc (qInv dy hdy_ne) dy dx))
              (qEq_trans (qEq_mul_congr (qInv_mul_cancel dy hdy_ne) (qEq_refl dx)) (qOne_mul dx)))))
    have hlt_prod := (qLt_congr hL hR).mpr hcross
    -- If a * p < b * p with p > 0 then a < b:
    let a := qMul x (qInv dx hdx_ne)
    let b := qMul y (qInv dy hdy_ne)
    let p := qMul dx dy
    change a.num * p.num * (b.den * p.den) < b.num * p.num * (a.den * p.den) at hlt_prod
    have hre1 : a.num * p.num * (b.den * p.den) = (a.num * b.den) * (p.num * p.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm p.num b.den p.den, ← Int.mul_assoc]
    have hre2 : b.num * p.num * (a.den * p.den) = (b.num * a.den) * (p.num * p.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm p.num a.den p.den, ← Int.mul_assoc]
    rw [hre1, hre2] at hlt_prod
    exact int_lt_of_mul_lt_mul_pos_right (Int.mul_pos hmul_pos p.den_pos) hlt_prod
  -- Finally, `a < b => (1/2)*(1+a) < (1/2)*(1+b)`:
  let a := qMul x (qInv (qAdd qOne (qAbs x)) (by
      unfold qAbs; split
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) h)
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -x.num; omega))))
  let b := qMul y (qInv (qAdd qOne (qAbs y)) (by
      unfold qAbs; split
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) h)
      · next h => exact qNe_zero_of_pos (qPos_add_of_pos_nonneg (by show 0 < 1; omega) (by show 0 ≤ -y.num; omega))))
  change a.num * b.den < b.num * a.den at h12
  show (1 * (1 * a.den + a.num * 1)) * (2 * (1 * b.den)) <
       (1 * (1 * b.den + b.num * 1)) * (2 * (1 * a.den))
  repeat rw [Int.one_mul]
  repeat rw [Int.mul_one]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.den * (2 * b.den) = b.den * (2 * a.den) := by
    rw [Int.mul_left_comm a.den 2 b.den, Int.mul_comm a.den b.den, ← Int.mul_left_comm b.den 2 a.den]
  have h2 : a.num * (2 * b.den) < b.num * (2 * a.den) := by
    have hm := int_mul_lt_mul_of_pos_right h12 (by omega : (0 : Int) < 2)
    have l1 : a.num * (2 * b.den) = a.num * b.den * 2 := by
      rw [Int.mul_comm 2 b.den, ← Int.mul_assoc]
    have r1 : b.num * (2 * a.den) = b.num * a.den * 2 := by
      rw [Int.mul_comm 2 a.den, ← Int.mul_assoc]
    rw [l1, r1]; exact hm
  omega

theorem ratSilu_no_nontrivial_scale_gauge (lam z : QRat)
    (hlam0 : ¬ qEq lam qZero) (hlam1 : ¬ qEq lam qOne) (hz : ¬ qEq z qZero) :
    ¬ qEq (qMul (qMul lam z) (ratSigmoid (qMul lam z))) (qMul lam (qMul z (ratSigmoid z))) :=
  silu_gate_homogeneity_obstruction ratSigmoid ratSigmoid_strict_mono lam z hlam0 hlam1 hz

/-! ### Shared Pre-Linear RMSNorm Absorption & Multi-Branch Conflict Obstruction -/

theorem pre_rmsnorm_shared_diag_invariance (d K : Nat) (m_out : Fin K → Nat)
    (gamma : Fin d → QRat)
    (W : (b : Fin K) → Fin (m_out b) → Fin d → QRat)
    (s s_inv : Fin d → QRat)
    (hinv : ∀ j, qEq (qMul (s j) (s_inv j)) qOne)
    (xhat : Fin d → QRat) (b : Fin K) :
    VecEq (m_out b)
      (matVecMul (m_out b) d (matMul (m_out b) d d (W b) (diagMat d s))
        (fun j => qMul (qMul (s_inv j) (gamma j)) (xhat j)))
      (matVecMul (m_out b) d (W b) (fun j => qMul (gamma j) (xhat j))) := by
  intro i
  apply sumFin_congr
  intro j
  have hw := matMul_diag_right (m_out b) d (W b) s i j
  have h1 := qEq_mul_congr hw (qEq_refl (qMul (qMul (s_inv j) (gamma j)) (xhat j)))
  have h2 : qEq (qMul (qMul (W b i j) (s j)) (qMul (qMul (s_inv j) (gamma j)) (xhat j)))
                (qMul (W b i j) (qMul (gamma j) (xhat j))) := by
    have a1 := qMul_assoc (W b i j) (s j) (qMul (qMul (s_inv j) (gamma j)) (xhat j))
    have a2 : qEq (qMul (s j) (qMul (qMul (s_inv j) (gamma j)) (xhat j)))
                  (qMul (gamma j) (xhat j)) := by
      have p1 := qEq_symm (qMul_assoc (s j) (qMul (s_inv j) (gamma j)) (xhat j))
      have p2 := qEq_mul_congr (qEq_symm (qMul_assoc (s j) (s_inv j) (gamma j))) (qEq_refl (xhat j))
      have p3 := qEq_mul_congr (qEq_trans (qEq_mul_congr (hinv j) (qEq_refl (gamma j))) (qOne_mul (gamma j))) (qEq_refl (xhat j))
      exact qEq_trans p1 (qEq_trans p2 p3)
    exact qEq_trans a1 (qEq_mul_congr (qEq_refl (W b i j)) a2)
  exact qEq_trans h1 h2

/-- Multi-Branch Rigidity: if shared RMSNorm gain transforms as `gamma ↦ s_inv ⊙ gamma` and
    branch `b` transforms as `W_b ↦ W_b * diag(s_b)`, exact invariance on channel `j` (with
    `gamma j ≠ 0` and some nonzero entry `W_b i j ≠ 0`) forces `s_b j = s j`. -/
theorem pre_rmsnorm_branch_rigidity (d m : Nat) (gamma s s_inv s_b : Fin d → QRat)
    (W : Fin m → Fin d → QRat)
    (hinv : ∀ j, qEq (qMul (s j) (s_inv j)) qOne)
    (hmatch : ∀ xhat : Fin d → QRat,
      VecEq m (matVecMul m d (matMul m d d W (diagMat d s_b))
                (fun j => qMul (qMul (s_inv j) (gamma j)) (xhat j)))
              (matVecMul m d W (fun j => qMul (gamma j) (xhat j))))
    (i : Fin m) (j : Fin d)
    (hg : ¬ qEq (gamma j) qZero) (hw : ¬ qEq (W i j) qZero) :
    qEq (s_b j) (s j) := by
  let ej : Fin d → QRat := fun k => deltaQ j.val k.val
  have heq := hmatch ej i
  -- Evaluate LHS and RHS at basis vector `ej`:
  have hL : qEq (matVecMul m d (matMul m d d W (diagMat d s_b))
                  (fun k => qMul (qMul (s_inv k) (gamma k)) (ej k)) i)
                (qMul (qMul (W i j) (s_b j)) (qMul (s_inv j) (gamma j))) := by
    have h1 : qEq (sumFin d (fun k =>
        qMul (matMul m d d W (diagMat d s_b) i k) (qMul (qMul (s_inv k) (gamma k)) (deltaQ j.val k.val))))
      (sumFin d (fun k =>
        qMul (deltaQ j.val k.val) (qMul (qMul (W i k) (s_b k)) (qMul (s_inv k) (gamma k))))) := by
      apply sumFin_congr
      intro k
      have hw' := matMul_diag_right m d W s_b i k
      have t1 := qEq_mul_congr hw' (qEq_refl (qMul (qMul (s_inv k) (gamma k)) (deltaQ j.val k.val)))
      have t2 := qEq_symm (qMul_assoc (qMul (W i k) (s_b k)) (qMul (s_inv k) (gamma k)) (deltaQ j.val k.val))
      have t3 := qMul_comm (qMul (qMul (W i k) (s_b k)) (qMul (s_inv k) (gamma k))) (deltaQ j.val k.val)
      exact qEq_trans t1 (qEq_trans t2 t3)
    exact qEq_trans h1 (sumFin_delta_left d j _)
  have hR : qEq (matVecMul m d W (fun k => qMul (gamma k) (ej k)) i)
                (qMul (W i j) (gamma j)) := by
    have h1 : qEq (sumFin d (fun k => qMul (W i k) (qMul (gamma k) (deltaQ j.val k.val))))
                  (sumFin d (fun k => qMul (deltaQ j.val k.val) (qMul (W i k) (gamma k)))) := by
      apply sumFin_congr
      intro k
      exact qEq_trans (qEq_symm (qMul_assoc _ _ _)) (qMul_comm _ _)
    exact qEq_trans h1 (sumFin_delta_left d j _)
  have hmain := qEq_trans (qEq_symm hL) (qEq_trans heq hR)
  -- Cancel W i j and gamma j to get s_b j * s_inv j = 1, then multiply by s j => s_b j = s j!
  have hwg_ne : ¬ qEq (qMul (W i j) (gamma j)) qZero := by
    intro h0
    cases (qMul_eq_zero_iff (W i j) (gamma j)).mp h0 with
    | inl h => exact hw h
    | inr h => exact hg h
  have hLre : qEq (qMul (qMul (W i j) (s_b j)) (qMul (s_inv j) (gamma j)))
                  (qMul (qMul (s_b j) (s_inv j)) (qMul (W i j) (gamma j))) := by
    have a1 := qMul_assoc (W i j) (s_b j) (qMul (s_inv j) (gamma j))
    have a2 := qEq_mul_congr (qEq_refl (W i j)) (qEq_symm (qMul_assoc (s_b j) (s_inv j) (gamma j)))
    have a3 := qEq_symm (qMul_assoc (W i j) (qMul (s_b j) (s_inv j)) (gamma j))
    have a4 := qEq_mul_congr (qMul_comm (W i j) (qMul (s_b j) (s_inv j))) (qEq_refl (gamma j))
    have a5 := qMul_assoc (qMul (s_b j) (s_inv j)) (W i j) (gamma j)
    exact qEq_trans a1 (qEq_trans a2 (qEq_trans a3 (qEq_trans a4 a5)))
  have h1 := qEq_mul_cancel_right hwg_ne
    (qEq_trans (qEq_symm hLre) (qEq_trans hmain (qEq_symm (qOne_mul _))))
  -- s_b j * s_inv j = 1 and s j * s_inv j = 1 => s_b j = s j
  have hs_inv_ne : ¬ qEq (s_inv j) qZero := by
    intro h0
    have hbad := qEq_trans (qEq_symm (hinv j)) (qEq_trans (qEq_mul_congr (qEq_refl _) h0) (qMul_zero _))
    change 1 * 1 = 0 * 1 at hbad; omega
  exact qEq_mul_cancel_right hs_inv_ne (qEq_trans h1 (qEq_symm (hinv j)))

/-- Exact 2-Branch Shared Pre-LN Pareto-Conflict Strict Inequality:
    With `sigma = (1, 1)` and opposing branch column energies `w1 = (16, 1)` and `w2 = (1, 16)`:
    Decoupled per-branch optima achieve `Phi_1(d1*) + Phi_2(d2*) = 25 + 25 = 50`.
    ANY shared nonzero diagonal `(d0, d1)` MUST satisfy `Phi_1(d) + Phi_2(d) >= 68 > 50`! -/
theorem pre_rmsnorm_multibranch_pareto_conflict (d0 d1 : QRat)
    (hd0 : ¬ qEq d0 qZero) (hd1 : ¬ qEq d1 qZero) :
    let d0sq := qSq d0
    let d1sq := qSq d1
    let inv0 := qInv d0sq (qNe_zero_of_pos (qSq_pos_of_ne_zero hd0))
    let inv1 := qInv d1sq (qNe_zero_of_pos (qSq_pos_of_ne_zero hd1))
    let phi1 := qMul (qAdd inv0 inv1) (qAdd (qMul (qOfInt 16) d0sq) d1sq)
    let phi2 := qMul (qAdd inv0 inv1) (qAdd d0sq (qMul (qOfInt 16) d1sq))
    qLe (qOfInt 68) (qAdd phi1 phi2) ∧ qLt (qOfInt 50) (qAdd phi1 phi2) := by
  intro d0sq d1sq inv0 inv1 phi1 phi2
  -- Show (phi1 + phi2) * (d0sq * d1sq) = 17 * (d0sq + d1sq)^2 = 68*(d0sq*d1sq) + 17*(d0sq - d1sq)^2!
  have hd0p : qPos d0sq := qSq_pos_of_ne_zero hd0
  have hd1p : qPos d1sq := qSq_pos_of_ne_zero hd1
  have hprod_pos : qPos (qMul d0sq d1sq) := qPos_mul hd0p hd1p
  have hsum_phi : qEq (qAdd phi1 phi2)
      (qMul (qOfInt 17) (qMul (qAdd inv0 inv1) (qAdd d0sq d1sq))) := by
    have h1 : qEq (qAdd phi1 phi2)
        (qMul (qAdd inv0 inv1) (qAdd (qAdd (qMul (qOfInt 16) d0sq) d1sq)
                                     (qAdd d0sq (qMul (qOfInt 16) d1sq)))) :=
      qEq_symm (qMul_add _ _ _)
    have hre4 : ∀ (x1 y1 x2 y2 : QRat),
        qEq (qAdd (qAdd x1 y1) (qAdd x2 y2)) (qAdd (qAdd x1 x2) (qAdd y1 y2)) := by
      intro x1 y1 x2 y2
      exact qEq_trans (qAdd_assoc x1 y1 _)
        (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_symm (qAdd_assoc y1 x2 y2)))
          (qEq_trans (qEq_add_congr (qEq_refl x1) (qEq_add_congr (qAdd_comm y1 x2) (qEq_refl y2)))
            (qEq_trans (qEq_add_congr (qEq_refl x1) (qAdd_assoc x2 y1 y2))
              (qEq_symm (qAdd_assoc x1 x2 _)))))
    have h17a : ∀ x : QRat, qEq (qAdd (qMul (qOfInt 16) x) x) (qMul (qOfInt 17) x) := by
      intro x
      exact qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qOne_mul x)))
        (qEq_trans (qEq_symm (qAdd_mul (qOfInt 16) qOne x))
          (qEq_mul_congr (by show (16 * 1 + 1 * 1) * 1 = 17 * (1 * 1); omega) (qEq_refl x)))
    have h17b : ∀ x : QRat, qEq (qAdd x (qMul (qOfInt 16) x)) (qMul (qOfInt 17) x) := fun x =>
      qEq_trans (qAdd_comm _ _) (h17a x)
    have h2 := qEq_trans (hre4 _ _ _ _) (qEq_add_congr (h17a d0sq) (h17b d1sq))
    have h3 := qEq_trans h2 (qEq_symm (qMul_add (qOfInt 17) d0sq d1sq))
    have h4 := qEq_mul_congr (qEq_refl (qAdd inv0 inv1)) h3
    have h5 : qEq (qMul (qAdd inv0 inv1) (qMul (qOfInt 17) (qAdd d0sq d1sq)))
                  (qMul (qOfInt 17) (qMul (qAdd inv0 inv1) (qAdd d0sq d1sq))) :=
      qEq_trans (qEq_symm (qMul_assoc (qAdd inv0 inv1) (qOfInt 17) (qAdd d0sq d1sq)))
        (qEq_trans (qEq_mul_congr (qMul_comm (qAdd inv0 inv1) (qOfInt 17)) (qEq_refl (qAdd d0sq d1sq)))
          (qMul_assoc (qOfInt 17) (qAdd inv0 inv1) (qAdd d0sq d1sq)))
    exact qEq_trans h1 (qEq_trans h4 h5)
  -- (inv0 + inv1) * (d0sq + d1sq) = 2 + d1sq*inv0 + d0sq*inv1, and multiplying by (d0sq*d1sq) gives (d0sq+d1sq)^2
  have hinv_mul : qEq (qMul (qAdd inv0 inv1) (qMul d0sq d1sq)) (qAdd d1sq d0sq) := by
    have h1 := qAdd_mul inv0 inv1 (qMul d0sq d1sq)
    have h2 : qEq (qMul inv0 (qMul d0sq d1sq)) d1sq :=
      qEq_trans (qEq_symm (qMul_assoc inv0 d0sq d1sq))
        (qEq_trans (qEq_mul_congr (qInv_mul_cancel d0sq _) (qEq_refl d1sq)) (qOne_mul d1sq))
    have h3 : qEq (qMul inv1 (qMul d0sq d1sq)) d0sq :=
      qEq_trans (qEq_mul_congr (qEq_refl inv1) (qMul_comm d0sq d1sq))
        (qEq_trans (qEq_symm (qMul_assoc inv1 d1sq d0sq))
          (qEq_trans (qEq_mul_congr (qInv_mul_cancel d1sq _) (qEq_refl d0sq)) (qOne_mul d0sq)))
    exact qEq_trans h1 (qEq_add_congr h2 h3)
  have hLHS : qEq (qMul (qAdd phi1 phi2) (qMul d0sq d1sq))
                  (qMul (qOfInt 17) (qSq (qAdd d0sq d1sq))) := by
    have a1 := qEq_mul_congr hsum_phi (qEq_refl (qMul d0sq d1sq))
    have a2 := qMul_assoc (qOfInt 17) (qMul (qAdd inv0 inv1) (qAdd d0sq d1sq)) (qMul d0sq d1sq)
    have a3 : qEq (qMul (qMul (qAdd inv0 inv1) (qAdd d0sq d1sq)) (qMul d0sq d1sq))
                  (qSq (qAdd d0sq d1sq)) := by
      have s1 := qMul_assoc (qAdd inv0 inv1) (qAdd d0sq d1sq) (qMul d0sq d1sq)
      have s2 := qEq_mul_congr (qEq_refl (qAdd inv0 inv1)) (qMul_comm (qAdd d0sq d1sq) (qMul d0sq d1sq))
      have s3 := qEq_symm (qMul_assoc (qAdd inv0 inv1) (qMul d0sq d1sq) (qAdd d0sq d1sq))
      have s4 := qEq_mul_congr (qEq_trans hinv_mul (qAdd_comm d1sq d0sq)) (qEq_refl (qAdd d0sq d1sq))
      exact qEq_trans s1 (qEq_trans s2 (qEq_trans s3 s4))
    exact qEq_trans a1 (qEq_trans a2 (qEq_mul_congr (qEq_refl _) a3))
  -- (d0sq + d1sq)^2 >= 4 * (d0sq * d1sq) because (d0sq + d1sq)^2 - 4*d0sq*d1sq = (d0sq - d1sq)^2 >= 0!
  have hAMGM : qLe (qMul (qOfInt 4) (qMul d0sq d1sq)) (qSq (qAdd d0sq d1sq)) := by
    rw [qLe_iff_sub_nonneg]
    have hdiff : qEq (qSub (qSq (qAdd d0sq d1sq)) (qMul (qOfInt 4) (qMul d0sq d1sq)))
                     (qSq (qSub d0sq d1sq)) := by
      -- Prove directly via Int numerator/denominator!
      change ((d0sq.num * d1sq.den + d1sq.num * d0sq.den) * (d0sq.num * d1sq.den + d1sq.num * d0sq.den) *
               (1 * (d0sq.den * d1sq.den)) +
              -(4 * (d0sq.num * d1sq.num)) * (d0sq.den * d1sq.den * (d0sq.den * d1sq.den))) *
             (d0sq.den * d1sq.den * (d0sq.den * d1sq.den)) =
             ((d0sq.num * d1sq.den + (-d1sq.num) * d0sq.den) * (d0sq.num * d1sq.den + (-d1sq.num) * d0sq.den)) *
             (d0sq.den * d1sq.den * (d0sq.den * d1sq.den) * (1 * (d0sq.den * d1sq.den)))
      let X := d0sq.num * d1sq.den
      let Y := d1sq.num * d0sq.den
      let D := d0sq.den * d1sq.den
      change ((X + Y) * (X + Y) * (1 * D) + -(4 * (d0sq.num * d1sq.num)) * (D * D)) * (D * D) =
             ((X + (-d1sq.num) * d0sq.den) * (X + (-d1sq.num) * d0sq.den)) * (D * D * (1 * D))
      rw [Int.one_mul, Int.neg_mul, Int.neg_mul]
      have hXY : d0sq.num * d1sq.num * D = X * Y := by
        show d0sq.num * d1sq.num * (d0sq.den * d1sq.den) = (d0sq.num * d1sq.den) * (d1sq.num * d0sq.den)
        rw [Int.mul_assoc, Int.mul_comm d0sq.den d1sq.den,
            Int.mul_left_comm d1sq.num d1sq.den d0sq.den, ← Int.mul_assoc]
      have h1 : (4 * (d0sq.num * d1sq.num)) * (D * D) = (4 * (X * Y)) * D := by
        rw [← Int.mul_assoc, Int.mul_assoc 4 (d0sq.num * d1sq.num) D, hXY]
      rw [h1]
      have hfac : (X + Y) * (X + Y) * D + -(4 * (X * Y) * D) = ((X + Y) * (X + Y) - 4 * (X * Y)) * D := by
        rw [Int.sub_mul, ← Int.neg_mul, Int.sub_eq_add_neg, Int.neg_mul]
      rw [hfac]
      have hsq : (X + Y) * (X + Y) - 4 * (X * Y) = (X + -Y) * (X + -Y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.mul_neg, Int.neg_mul, Int.neg_mul_neg, Int.mul_comm Y X]
        omega
      rw [hsq]
      rw [Int.mul_assoc ((X + -Y) * (X + -Y)) D (D * D), Int.mul_comm D (D * D)]
    exact (qNonneg_congr hdiff).mpr (qSq_nonneg (qSub d0sq d1sq))
  -- Multiply hAMGM by 17 > 0: 68 * (d0sq * d1sq) <= 17 * (d0sq + d1sq)^2 = (phi1 + phi2) * (d0sq * d1sq)
  have h68 : qLe (qOfInt 68) (qAdd phi1 phi2) := by
    have h17_mul : qLe (qMul (qOfInt 68) (qMul d0sq d1sq)) (qMul (qAdd phi1 phi2) (qMul d0sq d1sq)) := by
      have hL68 : qEq (qMul (qOfInt 17) (qMul (qOfInt 4) (qMul d0sq d1sq)))
                      (qMul (qOfInt 68) (qMul d0sq d1sq)) :=
        qEq_trans (qEq_symm (qMul_assoc (qOfInt 17) (qOfInt 4) _))
          (qEq_mul_congr (by show (17 * 4) * 1 = 68 * (1 * 1); omega) (qEq_refl _))
      have h17le : qLe (qMul (qOfInt 17) (qMul (qOfInt 4) (qMul d0sq d1sq)))
                       (qMul (qOfInt 17) (qSq (qAdd d0sq d1sq))) := by
        rw [qLe_iff_sub_nonneg]
        have hf : qEq (qSub (qMul (qOfInt 17) (qSq (qAdd d0sq d1sq)))
                            (qMul (qOfInt 17) (qMul (qOfInt 4) (qMul d0sq d1sq))))
                      (qMul (qOfInt 17) (qSub (qSq (qAdd d0sq d1sq)) (qMul (qOfInt 4) (qMul d0sq d1sq)))) :=
          qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qMul_neg _ _)))
            (qEq_symm (qMul_add _ _ _))
        exact (qNonneg_congr hf).mpr (qNonneg_mul (by show (0 : Int) ≤ 17; omega)
          ((qLe_iff_sub_nonneg _ _).mp hAMGM))
      exact (qLe_congr hL68 (qEq_symm hLHS)).mp h17le
    let P := qMul d0sq d1sq
    let S := qAdd phi1 phi2
    change (68 * P.num) * (S.den * P.den) ≤ (S.num * P.num) * (1 * P.den) at h17_mul
    have hr1 : (68 * P.num) * (S.den * P.den) = (68 * S.den) * (P.num * P.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm P.num S.den P.den, ← Int.mul_assoc]
    have hr2 : (S.num * P.num) * (1 * P.den) = (S.num * 1) * (P.num * P.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm P.num 1 P.den, ← Int.mul_assoc]
    rw [hr1, hr2] at h17_mul
    exact int_le_of_mul_le_mul_pos_right (Int.mul_pos hprod_pos P.den_pos) h17_mul
  have h50 : qLt (qOfInt 50) (qAdd phi1 phi2) := by
    let S := qAdd phi1 phi2
    change 68 * S.den ≤ S.num * 1 at h68
    change 50 * S.den < S.num * 1
    have hsd := S.den_pos
    omega
  exact ⟨h68, h50⟩

/-! ## Section 5 (Theorem Family 4): Joint Block Composition, Group Laws, & `D^*` Strict Dominance -/

/-- Core unobstructed Pre-Norm GQA + RoPE + SwiGLU Transformer block parameters (9 weight/gain fields
    plus GQA head map `kvOf`). Optional QK-Norm parameters and obstructions are formalized separately
    in Section 3 (Theorem Family 2b). -/
structure TransformerBlock (d_model n_q n_kv P d_ff : Nat) where
  kvOf : Fin n_q → Fin n_kv
  gamma1 : Fin d_model → QRat
  W_Q : Fin n_q → Fin P → Fin 2 → Fin d_model → QRat
  W_K : Fin n_kv → Fin P → Fin 2 → Fin d_model → QRat
  W_V : Fin n_kv → Fin (2 * P) → Fin d_model → QRat
  W_O : Fin n_q → Fin d_model → Fin (2 * P) → QRat
  gamma2 : Fin d_model → QRat
  W_gate : Fin d_ff → Fin d_model → QRat
  W_up : Fin d_ff → Fin d_model → QRat
  W_down : Fin d_model → Fin d_ff → QRat

/-- Complete 9/9-field rational equivalence on `TransformerBlock` parameters
    (`gamma1, W_Q, W_K, W_V, W_O, gamma2, W_gate, W_up, W_down`). -/
def BlockEq {d_model n_q n_kv P d_ff : Nat}
    (B1 B2 : TransformerBlock d_model n_q n_kv P d_ff) : Prop :=
  VecEq d_model B1.gamma1 B2.gamma1 ∧
  (∀ r p, MatEq 2 d_model (B1.W_Q r p) (B2.W_Q r p)) ∧
  (∀ h p, MatEq 2 d_model (B1.W_K h p) (B2.W_K h p)) ∧
  (∀ h, MatEq (2 * P) d_model (B1.W_V h) (B2.W_V h)) ∧
  (∀ r, MatEq d_model (2 * P) (B1.W_O r) (B2.W_O r)) ∧
  VecEq d_model B1.gamma2 B2.gamma2 ∧
  MatEq d_ff d_model B1.W_gate B2.W_gate ∧
  MatEq d_ff d_model B1.W_up B2.W_up ∧
  MatEq d_model d_ff B1.W_down B2.W_down

structure FreeGaugeElem (d_model n_kv P d_ff : Nat) where
  s1 : Fin d_model → QRat
  s1_inv : Fin d_model → QRat
  h_s1 : ∀ j, qEq (qMul (s1 j) (s1_inv j)) qOne
  M_vo : Fin n_kv → Fin (2 * P) → Fin (2 * P) → QRat
  M_vo_inv : Fin n_kv → Fin (2 * P) → Fin (2 * P) → QRat
  h_vo_left : ∀ h, MatEq (2 * P) (2 * P) (matMul (2 * P) (2 * P) (2 * P) (M_vo_inv h) (M_vo h)) (eyeMat (2 * P))
  h_vo_right : ∀ h, MatEq (2 * P) (2 * P) (matMul (2 * P) (2 * P) (2 * P) (M_vo h) (M_vo_inv h)) (eyeMat (2 * P))
  a_qk : Fin n_kv → Fin P → QRat
  b_qk : Fin n_kv → Fin P → QRat
  h_qk : ∀ h p, ¬ qEq (cstarNormSq (a_qk h p) (b_qk h p)) qZero
  s2 : Fin d_model → QRat
  s2_inv : Fin d_model → QRat
  h_s2 : ∀ j, qEq (qMul (s2 j) (s2_inv j)) qOne
  d_ff_s : Fin d_ff → QRat
  d_ff_inv : Fin d_ff → QRat
  h_ff : ∀ j, qEq (qMul (d_ff_s j) (d_ff_inv j)) qOne

def mat2ApplyRows (d_model : Nat) (A : Mat2) (W : Fin 2 → Fin d_model → QRat) :
    Fin 2 → Fin d_model → QRat :=
  fun r c =>
    if r.val = 0 then qAdd (qMul A.a00 (W ⟨0, by omega⟩ c)) (qMul A.a01 (W ⟨1, by omega⟩ c))
    else qAdd (qMul A.a10 (W ⟨0, by omega⟩ c)) (qMul A.a11 (W ⟨1, by omega⟩ c))

def evalVec2Proj (d_model : Nat) (W : Fin 2 → Fin d_model → QRat) (x : Fin d_model → QRat) : Vec2 :=
  ⟨matVecMul 2 d_model W x ⟨0, by omega⟩, matVecMul 2 d_model W x ⟨1, by omega⟩⟩

theorem evalVec2Proj_mat2ApplyRows (d_model : Nat) (A : Mat2)
    (W : Fin 2 → Fin d_model → QRat) (x : Fin d_model → QRat) :
    vec2Eq (evalVec2Proj d_model (mat2ApplyRows d_model A W) x)
           (mat2VecMul A (evalVec2Proj d_model W x)) := by
  constructor
  · unfold evalVec2Proj mat2VecMul matVecMul mat2ApplyRows
    have h0 : qEq (sumFin d_model (fun c =>
        qMul (if (0 : Nat) = 0 then qAdd (qMul A.a00 (W ⟨0, by omega⟩ c)) (qMul A.a01 (W ⟨1, by omega⟩ c))
              else qAdd (qMul A.a10 (W ⟨0, by omega⟩ c)) (qMul A.a11 (W ⟨1, by omega⟩ c))) (x c)))
      (sumFin d_model (fun c =>
        qAdd (qMul A.a00 (qMul (W ⟨0, by omega⟩ c) (x c)))
             (qMul A.a01 (qMul (W ⟨1, by omega⟩ c) (x c))))) := by
      apply sumFin_congr
      intro c
      rw [ite_of_true rfl]
      exact qEq_trans (qAdd_mul _ _ _) (qEq_add_congr (qMul_assoc _ _ _) (qMul_assoc _ _ _))
    exact qEq_trans h0 (qEq_trans (sumFin_add d_model _ _)
      (qEq_add_congr (sumFin_mul_left d_model A.a00 _) (sumFin_mul_left d_model A.a01 _)))
  · unfold evalVec2Proj mat2VecMul matVecMul mat2ApplyRows
    have h1 : qEq (sumFin d_model (fun c =>
        qMul (if (1 : Nat) = 0 then qAdd (qMul A.a00 (W ⟨0, by omega⟩ c)) (qMul A.a01 (W ⟨1, by omega⟩ c))
              else qAdd (qMul A.a10 (W ⟨0, by omega⟩ c)) (qMul A.a11 (W ⟨1, by omega⟩ c))) (x c)))
      (sumFin d_model (fun c =>
        qAdd (qMul A.a10 (qMul (W ⟨0, by omega⟩ c) (x c)))
             (qMul A.a11 (qMul (W ⟨1, by omega⟩ c) (x c))))) := by
      apply sumFin_congr
      intro c
      rw [ite_of_false (by omega)]
      exact qEq_trans (qAdd_mul _ _ _) (qEq_add_congr (qMul_assoc _ _ _) (qMul_assoc _ _ _))
    exact qEq_trans h1 (qEq_trans (sumFin_add d_model _ _)
      (qEq_add_congr (sumFin_mul_left d_model A.a10 _) (sumFin_mul_left d_model A.a11 _)))

def applyFreeGauge {d_model n_q n_kv P d_ff : Nat}
    (g : FreeGaugeElem d_model n_kv P d_ff)
    (B : TransformerBlock d_model n_q n_kv P d_ff) :
    TransformerBlock d_model n_q n_kv P d_ff where
  kvOf := B.kvOf
  gamma1 := fun j => qMul (g.s1_inv j) (B.gamma1 j)
  W_Q := fun r p =>
    mat2ApplyRows d_model (cstar (g.a_qk (B.kvOf r) p) (g.b_qk (B.kvOf r) p))
      (matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model g.s1))
  W_K := fun h p =>
    mat2ApplyRows d_model (cstarTransposeInv (g.a_qk h p) (g.b_qk h p) (g.h_qk h p))
      (matMul 2 d_model d_model (B.W_K h p) (diagMat d_model g.s1))
  W_V := fun h =>
    matMul (2 * P) (2 * P) d_model (g.M_vo h)
      (matMul (2 * P) d_model d_model (B.W_V h) (diagMat d_model g.s1))
  W_O := fun r => matMul d_model (2 * P) (2 * P) (B.W_O r) (g.M_vo_inv (B.kvOf r))
  gamma2 := fun j => qMul (g.s2_inv j) (B.gamma2 j)
  W_gate := matMul d_ff d_model d_model B.W_gate (diagMat d_model g.s2)
  W_up := matMul d_ff d_ff d_model (diagMat d_ff g.d_ff_inv)
            (matMul d_ff d_model d_model B.W_up (diagMat d_model g.s2))
  W_down := matMul d_model d_ff d_ff B.W_down (diagMat d_ff g.d_ff_s)

def blockRopeScore {d_model n_q n_kv P d_ff : Nat}
    (B : TransformerBlock d_model n_q n_kv P d_ff)
    (r : Fin n_q) (cm sm cn sn : Fin P → QRat)
    (xhat_m xhat_n : Fin d_model → QRat) : QRat :=
  let xm := fun j => qMul (B.gamma1 j) (xhat_m j)
  let xn := fun j => qMul (B.gamma1 j) (xhat_n j)
  sumFin P (fun p =>
    dot2 (mat2VecMul (rot2 (cm p) (sm p)) (evalVec2Proj d_model (B.W_Q r p) xm))
         (mat2VecMul (rot2 (cn p) (sn p)) (evalVec2Proj d_model (B.W_K (B.kvOf r) p) xn)))

/-- Abstracted Pre-Norm Transformer block forward pass.
    Explicit abstraction disclosure: `blockFullForward` parameterizes over arbitrary pre-normalized
    input `X_norm1`, arbitrary attention weights `alpha`, and any congruent pre-MLP normalization
    map `normFn` (strictly stronger than fixing one concrete rational proxy or softmax formula).
    Coupling `alpha := attnWeightFn (blockRopeScore ...)` for any congruent softmax/attention map
    is established immediately below in `full_block_softmax_congruence_corollary`. -/
def blockFullForward {d_model n_q n_kv P d_ff seq : Nat}
    (B : TransformerBlock d_model n_q n_kv P d_ff)
    (phi : QRat → QRat)
    (normFn : (Fin d_model → QRat) → (Fin d_model → QRat))
    (alpha : Fin n_q → Fin seq → QRat)
    (X_resid : Fin seq → Fin d_model → QRat)
    (X_norm1 : Fin seq → Fin d_model → QRat)
    (cur : Fin seq) : Fin d_model → QRat :=
  let attnOut := gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha
    (fun t j => qMul (B.gamma1 j) (X_norm1 t j))
  let h1 := fun i => qAdd (X_resid cur i) (attnOut i)
  let h1_norm := normFn h1
  let mlpIn := fun j => qMul (B.gamma2 j) (h1_norm j)
  let mlpOut := swigluOutput d_model d_ff phi B.W_gate B.W_up B.W_down mlpIn
  fun i => qAdd (h1 i) (mlpOut i)

/-- Part 2 of Family 4a (without requiring a query head index `r`): `blockFullForward` is
    strictly invariant under every `g ∈ G_free` for ALL `n_q : Nat` (including `n_q = 0`). -/
theorem full_block_forward_free_gauge_invariance {d_model n_q n_kv P d_ff seq : Nat}
    (g : FreeGaugeElem d_model n_kv P d_ff)
    (B : TransformerBlock d_model n_q n_kv P d_ff)
    (phi : QRat → QRat)
    (normFn : (Fin d_model → QRat) → (Fin d_model → QRat))
    (hnorm_congr : ∀ u v, VecEq d_model u v → VecEq d_model (normFn u) (normFn v))
    (hphi_congr : ∀ x y, qEq x y → qEq (phi x) (phi y))
    (alpha : Fin n_q → Fin seq → QRat)
    (X_resid X_norm1 : Fin seq → Fin d_model → QRat) (cur : Fin seq) :
    VecEq d_model
      (blockFullForward (applyFreeGauge g B) phi normFn alpha X_resid X_norm1 cur)
      (blockFullForward B phi normFn alpha X_resid X_norm1 cur) := by
  let B' := applyFreeGauge g B
  intro i
  let X1 := fun t j => qMul (B.gamma1 j) (X_norm1 t j)
  let X1' := fun t j => qMul (qMul (g.s1_inv j) (B.gamma1 j)) (X_norm1 t j)
  -- Step 2a: Attention output invariance (GQA GL(d_h) + pre-Attn LN s1)
  have hAttn : VecEq d_model
      (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B'.W_V B'.W_O alpha X1')
      (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha X1) := by
    have hMid : VecEq d_model
        (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B'.W_V B'.W_O alpha X1')
        (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf
          (fun h => matMul (2 * P) (2 * P) d_model (g.M_vo h) (B.W_V h)) B'.W_O alpha X1) := by
      intro ii
      apply sumFin_congr
      intro rr
      apply matVecMul_congr d_model (2 * P) (fun _ _ => qEq_refl _)
      intro jj
      apply sumFin_congr
      intro t
      apply qEq_mul_congr (qEq_refl _)
      have hv_pre : VecEq (2 * P)
          (matVecMul (2 * P) d_model
            (matMul (2 * P) d_model d_model (B.W_V (B.kvOf rr)) (diagMat d_model g.s1)) (X1' t))
          (matVecMul (2 * P) d_model (B.W_V (B.kvOf rr)) (X1 t)) :=
        pre_rmsnorm_shared_diag_invariance d_model 1 (fun _ => 2 * P) B.gamma1
          (fun _ => B.W_V (B.kvOf rr)) g.s1 g.s1_inv g.h_s1 (X_norm1 t) ⟨0, by omega⟩
      exact qEq_trans (matVecMul_assoc (2 * P) (2 * P) d_model (g.M_vo (B.kvOf rr)) _ (X1' t) jj)
        (qEq_trans (matVecMul_congr (2 * P) (2 * P) (fun _ _ => qEq_refl _) hv_pre jj)
          (qEq_symm (matVecMul_assoc (2 * P) (2 * P) d_model (g.M_vo (B.kvOf rr)) (B.W_V (B.kvOf rr)) (X1 t) jj)))
    have hGL := gqa_vo_gl_invariance d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O
      g.M_vo g.M_vo_inv g.h_vo_left alpha X1
    intro ii
    exact qEq_trans (hMid ii) (hGL ii)
  -- Step 2b: Residual h1 & normFn congruence
  let h1 := fun ii => qAdd (X_resid cur ii)
    (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha X1 ii)
  let h1' := fun ii => qAdd (X_resid cur ii)
    (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B'.W_V B'.W_O alpha X1' ii)
  have hh1 : VecEq d_model h1' h1 := fun ii => qEq_add_congr (qEq_refl _) (hAttn ii)
  have hh1_norm : VecEq d_model (normFn h1') (normFn h1) := hnorm_congr h1' h1 hh1
  -- Step 2c: Pre-MLP LN s2 + SwiGLU up->down diag invariance
  let mlpIn := fun j => qMul (B.gamma2 j) (normFn h1 j)
  let mlpIn' := fun j => qMul (qMul (g.s2_inv j) (B.gamma2 j)) (normFn h1' j)
  let mlpIn'_ref := fun j => qMul (qMul (g.s2_inv j) (B.gamma2 j)) (normFn h1 j)
  have hmlpIn_eq : VecEq d_model mlpIn' mlpIn'_ref :=
    fun j => qEq_mul_congr (qEq_refl _) (hh1_norm j)
  have hgate : VecEq d_ff (matVecMul d_ff d_model B'.W_gate mlpIn')
                          (matVecMul d_ff d_model B.W_gate mlpIn) := by
    intro j
    have h1_c := matVecMul_congr d_ff d_model (fun r c => qEq_refl (B'.W_gate r c)) hmlpIn_eq j
    have h2_c := pre_rmsnorm_shared_diag_invariance d_model 1 (fun _ => d_ff) B.gamma2
      (fun _ => B.W_gate) g.s2 g.s2_inv g.h_s2 (normFn h1) ⟨0, by omega⟩ j
    exact qEq_trans h1_c h2_c
  have hup : VecEq d_ff (matVecMul d_ff d_model B'.W_up mlpIn')
                        (matVecMul d_ff d_model (matMul d_ff d_ff d_model (diagMat d_ff g.d_ff_inv) B.W_up) mlpIn) := by
    intro j
    have h1_c := matVecMul_congr d_ff d_model (fun r c => qEq_refl (B'.W_up r c)) hmlpIn_eq j
    have h2_c := matVecMul_assoc d_ff d_ff d_model (diagMat d_ff g.d_ff_inv)
      (matMul d_ff d_model d_model B.W_up (diagMat d_model g.s2)) mlpIn'_ref j
    have h3_c := pre_rmsnorm_shared_diag_invariance d_model 1 (fun _ => d_ff) B.gamma2
      (fun _ => B.W_up) g.s2 g.s2_inv g.h_s2 (normFn h1) ⟨0, by omega⟩
    have h4_c := matVecMul_congr d_ff d_ff (fun r c => qEq_refl (diagMat d_ff g.d_ff_inv r c)) h3_c j
    have h5_c := qEq_symm (matVecMul_assoc d_ff d_ff d_model (diagMat d_ff g.d_ff_inv) B.W_up mlpIn j)
    exact qEq_trans h1_c (qEq_trans h2_c (qEq_trans h4_c h5_c))
  have hmlp_step1 : qEq (swigluOutput d_model d_ff phi B'.W_gate B'.W_up B'.W_down mlpIn' i)
                        (swigluOutput d_model d_ff phi B.W_gate
                          (matMul d_ff d_ff d_model (diagMat d_ff g.d_ff_inv) B.W_up) B'.W_down mlpIn i) := by
    apply sumFin_congr
    intro j
    exact qEq_mul_congr (qEq_refl _) (qEq_mul_congr (hphi_congr _ _ (hgate j)) (hup j))
  have hmlp_step2 := swiglu_up_down_diag_invariance d_model d_ff phi B.W_gate B.W_up B.W_down
    g.d_ff_s g.d_ff_inv g.h_ff mlpIn i
  exact qEq_add_congr (hh1 i) (qEq_trans hmlp_step1 hmlp_step2)

/-- End-to-End Theorem Family 4a: Joint action of the full product group `G_free` preserves
    BOTH every RoPE attention logit `blockRopeScore` AND the entire Transformer block output
    `blockFullForward` (Pre-Attn RMSNorm -> GQA Attn+O+Resid -> Pre-MLP RMSNorm -> SwiGLU+Resid)
    IDENTICALLY at ZERO extra runtime ops! -/
theorem full_block_free_gauge_invariance {d_model n_q n_kv P d_ff seq : Nat}
    (g : FreeGaugeElem d_model n_kv P d_ff)
    (B : TransformerBlock d_model n_q n_kv P d_ff)
    (phi : QRat → QRat)
    (normFn : (Fin d_model → QRat) → (Fin d_model → QRat))
    (hnorm_congr : ∀ u v, VecEq d_model u v → VecEq d_model (normFn u) (normFn v))
    (hphi_congr : ∀ x y, qEq x y → qEq (phi x) (phi y))
    (r : Fin n_q) (cm sm cn sn : Fin P → QRat)
    (xhat_m xhat_n : Fin d_model → QRat)
    (alpha : Fin n_q → Fin seq → QRat)
    (X_resid X_norm1 : Fin seq → Fin d_model → QRat) (cur : Fin seq) :
    qEq (blockRopeScore (applyFreeGauge g B) r cm sm cn sn xhat_m xhat_n)
        (blockRopeScore B r cm sm cn sn xhat_m xhat_n) ∧
    VecEq d_model
      (blockFullForward (applyFreeGauge g B) phi normFn alpha X_resid X_norm1 cur)
      (blockFullForward B phi normFn alpha X_resid X_norm1 cur) := by
  let B' := applyFreeGauge g B
  constructor
  · -- Part 1: RoPE attention logit invariance under pre-LN s1 + RoPE C^*
    unfold blockRopeScore
    apply sumFin_congr
    intro p
    let xm := fun j => qMul (B.gamma1 j) (xhat_m j)
    let xn := fun j => qMul (B.gamma1 j) (xhat_n j)
    let xm' := fun j => qMul (qMul (g.s1_inv j) (B.gamma1 j)) (xhat_m j)
    let xn' := fun j => qMul (qMul (g.s1_inv j) (B.gamma1 j)) (xhat_n j)
    have hq_pre : VecEq 2
        (matVecMul 2 d_model (matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model g.s1)) xm')
        (matVecMul 2 d_model (B.W_Q r p) xm) :=
      pre_rmsnorm_shared_diag_invariance d_model 1 (fun _ => 2) B.gamma1 (fun _ => B.W_Q r p)
        g.s1 g.s1_inv g.h_s1 xhat_m ⟨0, by omega⟩
    have hk_pre : VecEq 2
        (matVecMul 2 d_model (matMul 2 d_model d_model (B.W_K (B.kvOf r) p) (diagMat d_model g.s1)) xn')
        (matVecMul 2 d_model (B.W_K (B.kvOf r) p) xn) :=
      pre_rmsnorm_shared_diag_invariance d_model 1 (fun _ => 2) B.gamma1 (fun _ => B.W_K (B.kvOf r) p)
        g.s1 g.s1_inv g.h_s1 xhat_n ⟨0, by omega⟩
    have hq_vec : vec2Eq (evalVec2Proj d_model (B'.W_Q r p) xm')
        (mat2VecMul (cstar (g.a_qk (B.kvOf r) p) (g.b_qk (B.kvOf r) p)) (evalVec2Proj d_model (B.W_Q r p) xm)) :=
      let s1 := evalVec2Proj_mat2ApplyRows d_model (cstar (g.a_qk (B.kvOf r) p) (g.b_qk (B.kvOf r) p))
        (matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model g.s1)) xm'
      let s2 := mat2VecMul_congr ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩
        ⟨hq_pre ⟨0, by omega⟩, hq_pre ⟨1, by omega⟩⟩
      ⟨qEq_trans s1.1 s2.1, qEq_trans s1.2 s2.2⟩
    have hk_vec : vec2Eq (evalVec2Proj d_model (B'.W_K (B.kvOf r) p) xn')
        (mat2VecMul (cstarTransposeInv (g.a_qk (B.kvOf r) p) (g.b_qk (B.kvOf r) p) (g.h_qk (B.kvOf r) p))
          (evalVec2Proj d_model (B.W_K (B.kvOf r) p) xn)) :=
      let s1 := evalVec2Proj_mat2ApplyRows d_model
        (cstarTransposeInv (g.a_qk (B.kvOf r) p) (g.b_qk (B.kvOf r) p) (g.h_qk (B.kvOf r) p))
        (matMul 2 d_model d_model (B.W_K (B.kvOf r) p) (diagMat d_model g.s1)) xn'
      let s2 := mat2VecMul_congr ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩
        ⟨hk_pre ⟨0, by omega⟩, hk_pre ⟨1, by omega⟩⟩
      ⟨qEq_trans s1.1 s2.1, qEq_trans s1.2 s2.2⟩
    have hd1 := dot2_congr
      (mat2VecMul_congr (A := rot2 (cm p) (sm p)) (B := rot2 (cm p) (sm p))
        ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩ hq_vec)
      (mat2VecMul_congr (A := rot2 (cn p) (sn p)) (B := rot2 (cn p) (sn p))
        ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩ hk_vec)
    exact qEq_trans hd1 (rope_qk_single_plane_invariance _ _ _ _ _ _ _ _ _)
  · exact full_block_forward_free_gauge_invariance g B phi normFn hnorm_congr hphi_congr alpha X_resid X_norm1 cur

/-- Attention-weight congruence for `blockFullForward`: equal `alpha` tables produce equal outputs
    for any congruent `normFn` and `phi`. -/
theorem blockFullForward_alpha_congr {d_model n_q n_kv P d_ff seq : Nat}
    (B : TransformerBlock d_model n_q n_kv P d_ff)
    (phi : QRat → QRat)
    (normFn : (Fin d_model → QRat) → (Fin d_model → QRat))
    (hnorm_congr : ∀ u v, VecEq d_model u v → VecEq d_model (normFn u) (normFn v))
    (hphi_congr : ∀ x y, qEq x y → qEq (phi x) (phi y))
    (alpha1 alpha2 : Fin n_q → Fin seq → QRat)
    (halpha : ∀ r t, qEq (alpha1 r t) (alpha2 r t))
    (X_resid X_norm1 : Fin seq → Fin d_model → QRat) (cur : Fin seq) :
    VecEq d_model
      (blockFullForward B phi normFn alpha1 X_resid X_norm1 cur)
      (blockFullForward B phi normFn alpha2 X_resid X_norm1 cur) := by
  let X1 := fun t j => qMul (B.gamma1 j) (X_norm1 t j)
  have hAttn : VecEq d_model
      (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha1 X1)
      (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha2 X1) := by
    intro i
    apply sumFin_congr
    intro r
    apply matVecMul_congr d_model (2 * P) (fun _ _ => qEq_refl _)
    intro j
    apply sumFin_congr
    intro t
    exact qEq_mul_congr (halpha r t) (qEq_refl _)
  let h1a := fun i => qAdd (X_resid cur i)
    (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha1 X1 i)
  let h1b := fun i => qAdd (X_resid cur i)
    (gqaAttentionOutput d_model (2 * P) seq n_q n_kv B.kvOf B.W_V B.W_O alpha2 X1 i)
  have hh1 : VecEq d_model h1a h1b := fun i => qEq_add_congr (qEq_refl _) (hAttn i)
  have hh1_norm : VecEq d_model (normFn h1a) (normFn h1b) := hnorm_congr h1a h1b hh1
  have hmlpIn : VecEq d_model
      (fun j => qMul (B.gamma2 j) (normFn h1a j))
      (fun j => qMul (B.gamma2 j) (normFn h1b j)) :=
    fun j => qEq_mul_congr (qEq_refl _) (hh1_norm j)
  intro i
  have hmlp : qEq
      (swigluOutput d_model d_ff phi B.W_gate B.W_up B.W_down (fun j => qMul (B.gamma2 j) (normFn h1a j)) i)
      (swigluOutput d_model d_ff phi B.W_gate B.W_up B.W_down (fun j => qMul (B.gamma2 j) (normFn h1b j)) i) := by
    apply sumFin_congr
    intro j
    apply qEq_mul_congr (qEq_refl _)
    exact qEq_mul_congr
      (hphi_congr _ _ (matVecMul_congr d_ff d_model (fun _ _ => qEq_refl _) hmlpIn j))
      (matVecMul_congr d_ff d_model (fun _ _ => qEq_refl _) hmlpIn j)
  exact qEq_add_congr (hh1 i) hmlp

/-- Softmax-Congruence Corollary (Family 4a'): Coupling `blockRopeScore` into ANY congruent
    attention-weight map `attnWeightFn` (e.g. causal softmax over RoPE logits) preserves the full
    Transformer block output identically under every `g ∈ G_free`. -/
theorem full_block_softmax_congruence_corollary {d_model n_q n_kv P d_ff seq : Nat}
    (g : FreeGaugeElem d_model n_kv P d_ff)
    (B : TransformerBlock d_model n_q n_kv P d_ff)
    (phi : QRat → QRat)
    (normFn : (Fin d_model → QRat) → (Fin d_model → QRat))
    (attnWeightFn : (Fin n_q → Fin seq → QRat) → (Fin n_q → Fin seq → QRat))
    (hnorm_congr : ∀ u v, VecEq d_model u v → VecEq d_model (normFn u) (normFn v))
    (hphi_congr : ∀ x y, qEq x y → qEq (phi x) (phi y))
    (hattn_congr : ∀ s1 s2, (∀ r t, qEq (s1 r t) (s2 r t)) →
      ∀ r t, qEq (attnWeightFn s1 r t) (attnWeightFn s2 r t))
    (c_pos s_pos : Fin seq → Fin P → QRat)
    (X_resid X_norm1 : Fin seq → Fin d_model → QRat) (cur : Fin seq) :
    let scores : TransformerBlock d_model n_q n_kv P d_ff → Fin n_q → Fin seq → QRat :=
      fun blk r t => blockRopeScore blk r (c_pos cur) (s_pos cur) (c_pos t) (s_pos t) (X_norm1 cur) (X_norm1 t)
    VecEq d_model
      (blockFullForward (applyFreeGauge g B) phi normFn (attnWeightFn (scores (applyFreeGauge g B))) X_resid X_norm1 cur)
      (blockFullForward B phi normFn (attnWeightFn (scores B)) X_resid X_norm1 cur) := by
  intro scores
  let B' := applyFreeGauge g B
  have hsc : ∀ r t, qEq (scores B' r t) (scores B r t) := fun r t =>
    (full_block_free_gauge_invariance g B phi normFn hnorm_congr hphi_congr
      r (c_pos cur) (s_pos cur) (c_pos t) (s_pos t) (X_norm1 cur) (X_norm1 t)
      (attnWeightFn (scores B)) X_resid X_norm1 cur).1
  have halpha : ∀ r t, qEq (attnWeightFn (scores B') r t) (attnWeightFn (scores B) r t) :=
    hattn_congr (scores B') (scores B) hsc
  have hstep1 := blockFullForward_alpha_congr B' phi normFn hnorm_congr hphi_congr
    (attnWeightFn (scores B')) (attnWeightFn (scores B)) halpha X_resid X_norm1 cur
  have hstep2 := full_block_forward_free_gauge_invariance g B phi normFn hnorm_congr hphi_congr
    (attnWeightFn (scores B)) X_resid X_norm1 cur
  intro i
  exact qEq_trans (hstep1 i) (hstep2 i)

/-! ### Complete 9/9-Field `TransformerBlock` Group-Action Laws (`id`, `inv`, `comp`) -/

theorem mat2Eq_refl (A : Mat2) : mat2Eq A A :=
  ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩

theorem mat2Eq_symm {A B : Mat2} (h : mat2Eq A B) : mat2Eq B A :=
  ⟨qEq_symm h.1, qEq_symm h.2.1, qEq_symm h.2.2.1, qEq_symm h.2.2.2⟩

theorem mat2Eq_trans {A B C : Mat2} (h1 : mat2Eq A B) (h2 : mat2Eq B C) : mat2Eq A C :=
  ⟨qEq_trans h1.1 h2.1, qEq_trans h1.2.1 h2.2.1, qEq_trans h1.2.2.1 h2.2.2.1, qEq_trans h1.2.2.2 h2.2.2.2⟩

theorem mat2Mul_congr {A1 A2 B1 B2 : Mat2} (hA : mat2Eq A1 A2) (hB : mat2Eq B1 B2) :
    mat2Eq (mat2Mul A1 B1) (mat2Mul A2 B2) :=
  ⟨qEq_add_congr (qEq_mul_congr hA.1 hB.1) (qEq_mul_congr hA.2.1 hB.2.2.1),
   qEq_add_congr (qEq_mul_congr hA.1 hB.2.1) (qEq_mul_congr hA.2.1 hB.2.2.2),
   qEq_add_congr (qEq_mul_congr hA.2.2.1 hB.1) (qEq_mul_congr hA.2.2.2 hB.2.2.1),
   qEq_add_congr (qEq_mul_congr hA.2.2.1 hB.2.1) (qEq_mul_congr hA.2.2.2 hB.2.2.2)⟩

theorem mat2ApplyRows_congr (d_model : Nat) {A B : Mat2} {W1 W2 : Fin 2 → Fin d_model → QRat}
    (hAB : mat2Eq A B) (hW : MatEq 2 d_model W1 W2) :
    MatEq 2 d_model (mat2ApplyRows d_model A W1) (mat2ApplyRows d_model B W2) := by
  intro r c
  unfold mat2ApplyRows
  split
  · exact qEq_add_congr (qEq_mul_congr hAB.1 (hW ⟨0, by omega⟩ c))
                        (qEq_mul_congr hAB.2.1 (hW ⟨1, by omega⟩ c))
  · exact qEq_add_congr (qEq_mul_congr hAB.2.2.1 (hW ⟨0, by omega⟩ c))
                        (qEq_mul_congr hAB.2.2.2 (hW ⟨1, by omega⟩ c))

theorem mat2ApplyRows_eye (d_model : Nat) (W : Fin 2 → Fin d_model → QRat) :
    MatEq 2 d_model (mat2ApplyRows d_model mat2Eye W) W := by
  intro r c
  unfold mat2ApplyRows mat2Eye
  split
  · rename_i h0
    have hr : (⟨0, by omega⟩ : Fin 2) = r := Fin.ext h0.symm
    rw [hr]
    exact qEq_trans (qEq_add_congr (qOne_mul (W r c)) (qZero_mul _)) (qAdd_zero (W r c))
  · rename_i h0
    have h1 : r.val = 1 := by omega
    have hr : (⟨1, by omega⟩ : Fin 2) = r := Fin.ext h1.symm
    rw [hr]
    exact qEq_trans (qEq_add_congr (qZero_mul _) (qOne_mul (W r c))) (qZero_add (W r c))

theorem mat2ApplyRows_comp (d_model : Nat) (A B : Mat2) (W : Fin 2 → Fin d_model → QRat) :
    MatEq 2 d_model (mat2ApplyRows d_model A (mat2ApplyRows d_model B W))
                    (mat2ApplyRows d_model (mat2Mul A B) W) := by
  intro r c
  let v : Vec2 := ⟨W ⟨0, by omega⟩ c, W ⟨1, by omega⟩ c⟩
  have hass := mat2VecMul_assoc A B v
  unfold mat2ApplyRows
  split
  · exact qEq_symm hass.1
  · exact qEq_symm hass.2

theorem mat2ApplyRows_comm_diag_right (d_model : Nat) (A : Mat2)
    (W : Fin 2 → Fin d_model → QRat) (s : Fin d_model → QRat) :
    MatEq 2 d_model
      (matMul 2 d_model d_model (mat2ApplyRows d_model A W) (diagMat d_model s))
      (mat2ApplyRows d_model A (matMul 2 d_model d_model W (diagMat d_model s))) := by
  intro r c
  have hd := matMul_diag_right 2 d_model (mat2ApplyRows d_model A W) s r c
  have h0 := matMul_diag_right 2 d_model W s ⟨0, by omega⟩ c
  have h1 := matMul_diag_right 2 d_model W s ⟨1, by omega⟩ c
  apply qEq_trans hd
  change qEq (qMul (mat2ApplyRows d_model A W r c) (s c))
             (mat2ApplyRows d_model A (matMul 2 d_model d_model W (diagMat d_model s)) r c)
  unfold mat2ApplyRows
  split
  · exact qEq_trans (qAdd_mul _ _ (s c))
      (qEq_add_congr (qEq_trans (qMul_assoc A.a00 _ (s c)) (qEq_mul_congr (qEq_refl A.a00) (qEq_symm h0)))
                     (qEq_trans (qMul_assoc A.a01 _ (s c)) (qEq_mul_congr (qEq_refl A.a01) (qEq_symm h1))))
  · exact qEq_trans (qAdd_mul _ _ (s c))
      (qEq_add_congr (qEq_trans (qMul_assoc A.a10 _ (s c)) (qEq_mul_congr (qEq_refl A.a10) (qEq_symm h0)))
                     (qEq_trans (qMul_assoc A.a11 _ (s c)) (qEq_mul_congr (qEq_refl A.a11) (qEq_symm h1))))

theorem cstar_eye_eq : mat2Eq (cstar qOne qZero) mat2Eye :=
  ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩

theorem cstarTransposeInv_eye_eq (hne : ¬ qEq (cstarNormSq qOne qZero) qZero) :
    mat2Eq (cstarTransposeInv qOne qZero hne) mat2Eye := by
  have hnorm1 : qEq (cstarNormSq qOne qZero) qOne := by
    change (1 * 1 * (1 * 1) + 0 * 0 * (1 * 1)) * 1 = 1 * ((1 * 1) * (1 * 1))
    omega
  have hinv1 : qEq (qInv (cstarNormSq qOne qZero) hne) qOne :=
    qEq_trans (qEq_symm (qMul_one _))
      (qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_symm hnorm1)) (qInv_mul_cancel _ hne))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact qEq_trans (qMul_one _) hinv1
  · exact qEq_trans (qEq_neg_congr (qMul_zero _)) (qEq_refl qZero)
  · exact qMul_zero _
  · exact qEq_trans (qMul_one _) hinv1

theorem cstar_inv_mul_cancel (a b : QRat) (hne : ¬ qEq (cstarNormSq a b) qZero) :
    let invN := qInv (cstarNormSq a b) hne
    mat2Eq (mat2Mul (cstar (qMul invN a) (qNeg (qMul invN b))) (cstar a b)) mat2Eye := by
  intro invN
  have hmul := cstar_group_mul (qMul invN a) (qNeg (qMul invN b)) a b
  have hreal : qEq (qSub (qMul (qMul invN a) a) (qMul (qNeg (qMul invN b)) b)) qOne := by
    have t1 : qEq (qMul (qMul invN a) a) (qMul invN (qSq a)) := qMul_assoc invN a a
    have t2 : qEq (qNeg (qMul (qNeg (qMul invN b)) b)) (qMul invN (qSq b)) :=
      qEq_trans (qEq_neg_congr (qNeg_mul (qMul invN b) b))
        (qEq_trans (qNeg_neg _) (qMul_assoc invN b b))
    exact qEq_trans (qEq_add_congr t1 t2)
      (qEq_trans (qEq_symm (qMul_add invN (qSq a) (qSq b))) (qInv_mul_cancel (cstarNormSq a b) hne))
  have himag : qEq (qAdd (qMul (qMul invN a) b) (qMul (qNeg (qMul invN b)) a)) qZero := by
    have t1 : qEq (qMul (qMul invN a) b) (qMul invN (qMul a b)) := qMul_assoc invN a b
    have t2 : qEq (qMul (qNeg (qMul invN b)) a) (qNeg (qMul invN (qMul a b))) :=
      qEq_trans (qNeg_mul (qMul invN b) a)
        (qEq_neg_congr (qEq_trans (qMul_assoc invN b a) (qEq_mul_congr (qEq_refl invN) (qMul_comm b a))))
    exact qEq_trans (qEq_add_congr t1 t2) (qAdd_neg_cancel _)
  exact mat2Eq_trans hmul ⟨hreal, qEq_trans (qEq_neg_congr himag) (qEq_refl qZero), himag, hreal⟩

theorem cstarTransposeInv_inv_cancel (a b : QRat) (hne : ¬ qEq (cstarNormSq a b) qZero)
    (hne_inv : ¬ qEq (cstarNormSq (qMul (qInv (cstarNormSq a b) hne) a)
                                  (qNeg (qMul (qInv (cstarNormSq a b) hne) b))) qZero) :
    let invN := qInv (cstarNormSq a b) hne
    mat2Eq (mat2Mul (cstarTransposeInv (qMul invN a) (qNeg (qMul invN b)) hne_inv)
                    (cstarTransposeInv a b hne))
           mat2Eye := by
  intro invN
  let N := cstarNormSq a b
  let a' := qMul invN a
  let b' := qNeg (qMul invN b)
  let N' := cstarNormSq a' b'
  have hsq_mul : ∀ x : QRat, qEq (qSq (qMul invN x)) (qMul (qSq invN) (qSq x)) := fun x =>
    qEq_trans (qMul_assoc invN x (qMul invN x))
      (qEq_trans (qEq_mul_congr (qEq_refl invN)
        (qEq_trans (qEq_symm (qMul_assoc x invN x))
          (qEq_trans (qEq_mul_congr (qMul_comm x invN) (qEq_refl x)) (qMul_assoc invN x x))))
        (qEq_symm (qMul_assoc invN invN (qSq x))))
  have hN' : qEq N' invN := by
    have s_neg : qEq (qSq b') (qSq (qMul invN b)) :=
      qEq_trans (qNeg_mul _ _) (qEq_trans (qEq_neg_congr (qMul_neg _ _)) (qNeg_neg _))
    have s_fac : qEq N' (qMul (qSq invN) N) :=
      qEq_trans (qEq_add_congr (hsq_mul a) (qEq_trans s_neg (hsq_mul b))) (qEq_symm (qMul_add _ _ _))
    exact qEq_trans s_fac
      (qEq_trans (qMul_assoc invN invN N)
        (qEq_trans (qEq_mul_congr (qEq_refl invN) (qInv_mul_cancel N hne)) (qMul_one invN)))
  have hinvN' : qEq (qInv N' hne_inv) N := by
    have h1 : qEq (qMul (qInv N' hne_inv) invN) qOne :=
      qEq_trans (qEq_mul_congr (qEq_refl _) (qEq_symm hN')) (qInv_mul_cancel N' hne_inv)
    have h2 : qEq (qMul (qMul (qInv N' hne_inv) invN) N) N :=
      qEq_trans (qEq_mul_congr h1 (qEq_refl N)) (qOne_mul N)
    have h3 : qEq (qMul (qMul (qInv N' hne_inv) invN) N) (qInv N' hne_inv) :=
      qEq_trans (qMul_assoc _ invN N)
        (qEq_trans (qEq_mul_congr (qEq_refl _) (qInv_mul_cancel N hne)) (qMul_one _))
    exact qEq_trans (qEq_symm h3) h2
  have ha'' : qEq (qMul (qInv N' hne_inv) a') a :=
    qEq_trans (qEq_mul_congr hinvN' (qEq_refl a'))
      (qEq_trans (qEq_symm (qMul_assoc N invN a))
        (qEq_trans (qEq_mul_congr (qMul_inv_cancel N hne) (qEq_refl a)) (qOne_mul a)))
  have hb'' : qEq (qMul (qInv N' hne_inv) b') (qNeg b) :=
    qEq_trans (qMul_neg (qInv N' hne_inv) (qMul invN b))
      (qEq_neg_congr (qEq_trans (qEq_mul_congr hinvN' (qEq_refl (qMul invN b)))
        (qEq_trans (qEq_symm (qMul_assoc N invN b))
          (qEq_trans (qEq_mul_congr (qMul_inv_cancel N hne) (qEq_refl b)) (qOne_mul b)))))
  have htr : mat2Eq (cstarTransposeInv a' b' hne_inv) (mat2Transpose (cstar a b)) :=
    ⟨ha'', qEq_trans (qEq_neg_congr hb'') (qNeg_neg b), hb'', ha''⟩
  exact mat2Eq_trans
    (mat2Mul_congr htr ⟨qEq_refl _, qEq_refl _, qEq_refl _, qEq_refl _⟩)
    (cstar_transpose_inv_cancel a b hne)

/-- Group Identity Element & Identity Action Law for `G_free`. -/
def freeGaugeId (d_model n_kv P d_ff : Nat) : FreeGaugeElem d_model n_kv P d_ff where
  s1 := fun _ => qOne
  s1_inv := fun _ => qOne
  h_s1 := fun _ => qMul_one qOne
  M_vo := fun _ => eyeMat (2 * P)
  M_vo_inv := fun _ => eyeMat (2 * P)
  h_vo_left := fun _ => matMul_eye_left (2 * P) (2 * P) (eyeMat (2 * P))
  h_vo_right := fun _ => matMul_eye_left (2 * P) (2 * P) (eyeMat (2 * P))
  a_qk := fun _ _ => qOne
  b_qk := fun _ _ => qZero
  h_qk := fun _ _ h0 => by
    change (1 * 1 * (1 * 1) + 0 * 0 * (1 * 1)) * 1 = 0 * (1 * 1 * (1 * 1)) at h0
    omega
  s2 := fun _ => qOne
  s2_inv := fun _ => qOne
  h_s2 := fun _ => qMul_one qOne
  d_ff_s := fun _ => qOne
  d_ff_inv := fun _ => qOne
  h_ff := fun _ => qMul_one qOne

def freeGaugeInv {d_model n_kv P d_ff : Nat}
    (g : FreeGaugeElem d_model n_kv P d_ff) : FreeGaugeElem d_model n_kv P d_ff where
  s1 := g.s1_inv
  s1_inv := g.s1
  h_s1 := fun j => qEq_trans (qMul_comm _ _) (g.h_s1 j)
  M_vo := g.M_vo_inv
  M_vo_inv := g.M_vo
  h_vo_left := g.h_vo_right
  h_vo_right := g.h_vo_left
  a_qk := fun h p => qMul (qInv (cstarNormSq (g.a_qk h p) (g.b_qk h p)) (g.h_qk h p)) (g.a_qk h p)
  b_qk := fun h p => qNeg (qMul (qInv (cstarNormSq (g.a_qk h p) (g.b_qk h p)) (g.h_qk h p)) (g.b_qk h p))
  h_qk := fun h p => by
    let invN := qInv (cstarNormSq (g.a_qk h p) (g.b_qk h p)) (g.h_qk h p)
    have hinv_ne : ¬ qEq invN qZero := by
      intro h0
      have h1 := qEq_trans (qEq_symm (qInv_mul_cancel _ (g.h_qk h p)))
        (qEq_trans (qEq_mul_congr h0 (qEq_refl _)) (qZero_mul _))
      change 1 * 1 = 0 * 1 at h1; omega
    have hnorm : qEq (cstarNormSq (qMul invN (g.a_qk h p)) (qNeg (qMul invN (g.b_qk h p))))
                     (qMul (qSq invN) (cstarNormSq (g.a_qk h p) (g.b_qk h p))) := by
      have s1 : ∀ x : QRat, qEq (qSq (qMul invN x)) (qMul (qSq invN) (qSq x)) := fun x =>
        qEq_trans (qMul_assoc invN x (qMul invN x))
          (qEq_trans (qEq_mul_congr (qEq_refl invN)
            (qEq_trans (qEq_symm (qMul_assoc x invN x))
              (qEq_trans (qEq_mul_congr (qMul_comm x invN) (qEq_refl x)) (qMul_assoc invN x x))))
            (qEq_symm (qMul_assoc invN invN (qSq x))))
      have s2 : qEq (qSq (qNeg (qMul invN (g.b_qk h p)))) (qSq (qMul invN (g.b_qk h p))) :=
        qEq_trans (qNeg_mul _ _) (qEq_trans (qEq_neg_congr (qMul_neg _ _)) (qNeg_neg _))
      exact qEq_trans (qEq_add_congr (s1 _) (qEq_trans s2 (s1 _))) (qEq_symm (qMul_add _ _ _))
    intro h0
    have hprod0 := qEq_trans (qEq_symm hnorm) h0
    cases (qMul_eq_zero_iff (qSq invN) (cstarNormSq (g.a_qk h p) (g.b_qk h p))).mp hprod0 with
    | inl hsq => exact (qNe_zero_of_pos (qSq_pos_of_ne_zero hinv_ne)) hsq
    | inr hn => exact g.h_qk h p hn
  s2 := g.s2_inv
  s2_inv := g.s2
  h_s2 := fun j => qEq_trans (qMul_comm _ _) (g.h_s2 j)
  d_ff_s := g.d_ff_inv
  d_ff_inv := g.d_ff_s
  h_ff := fun j => qEq_trans (qMul_comm _ _) (g.h_ff j)

/-- Complete 9/9-field Group Identity Action Law: `applyFreeGauge freeGaugeId B = B` across ALL
    9 fields (`gamma1, W_Q, W_K, W_V, W_O, gamma2, W_gate, W_up, W_down`). -/
theorem free_gauge_id_preserves_block {d_model n_q n_kv P d_ff : Nat}
    (B : TransformerBlock d_model n_q n_kv P d_ff) :
    BlockEq (applyFreeGauge (freeGaugeId d_model n_kv P d_ff) B) B := by
  have hdiag1 : ∀ n : Nat, MatEq n n (diagMat n (fun _ => qOne)) (eyeMat n) := fun n i j =>
    qOne_mul (deltaQ i.val j.val)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. gamma1
    intro j
    exact qOne_mul (B.gamma1 j)
  · -- 2. W_Q
    intro r p i j
    have hmul_id : MatEq 2 d_model
        (matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model (fun _ => qOne))) (B.W_Q r p) :=
      fun rr cc =>
        qEq_trans (matMul_congr 2 d_model d_model (fun _ _ => qEq_refl _) (hdiag1 d_model) rr cc)
          (matMul_eye_right 2 d_model (B.W_Q r p) rr cc)
    exact qEq_trans (mat2ApplyRows_congr d_model cstar_eye_eq hmul_id i j)
      (mat2ApplyRows_eye d_model (B.W_Q r p) i j)
  · -- 3. W_K
    intro h p i j
    have hmul_id : MatEq 2 d_model
        (matMul 2 d_model d_model (B.W_K h p) (diagMat d_model (fun _ => qOne))) (B.W_K h p) :=
      fun rr cc =>
        qEq_trans (matMul_congr 2 d_model d_model (fun _ _ => qEq_refl _) (hdiag1 d_model) rr cc)
          (matMul_eye_right 2 d_model (B.W_K h p) rr cc)
    exact qEq_trans
      (mat2ApplyRows_congr d_model (cstarTransposeInv_eye_eq ((freeGaugeId d_model n_kv P d_ff).h_qk h p)) hmul_id i j)
      (mat2ApplyRows_eye d_model (B.W_K h p) i j)
  · -- 4. W_V
    intro h i j
    exact qEq_trans (matMul_eye_left (2 * P) d_model _ i j)
      (qEq_trans (matMul_congr (2 * P) d_model d_model (fun _ _ => qEq_refl _) (hdiag1 d_model) i j)
        (matMul_eye_right (2 * P) d_model (B.W_V h) i j))
  · -- 5. W_O
    intro r i j
    exact matMul_eye_right d_model (2 * P) (B.W_O r) i j
  · -- 6. gamma2
    intro j
    exact qOne_mul (B.gamma2 j)
  · -- 7. W_gate
    intro i j
    exact qEq_trans (matMul_congr d_ff d_model d_model (fun _ _ => qEq_refl _) (hdiag1 d_model) i j)
      (matMul_eye_right d_ff d_model B.W_gate i j)
  · -- 8. W_up
    intro i j
    exact qEq_trans (matMul_congr d_ff d_ff d_model (hdiag1 d_ff) (fun _ _ => qEq_refl _) i j)
      (qEq_trans (matMul_eye_left d_ff d_model _ i j)
        (qEq_trans (matMul_congr d_ff d_model d_model (fun _ _ => qEq_refl _) (hdiag1 d_model) i j)
          (matMul_eye_right d_ff d_model B.W_up i j)))
  · -- 9. W_down
    intro i j
    exact qEq_trans (matMul_congr d_model d_ff d_ff (fun _ _ => qEq_refl _) (hdiag1 d_ff) i j)
      (matMul_eye_right d_model d_ff B.W_down i j)

/-- Complete 9/9-field Group Inverse Action Law: `applyFreeGauge (freeGaugeInv g) (applyFreeGauge g B) = B`
    across ALL 9 fields (`gamma1, W_Q, W_K, W_V, W_O, gamma2, W_gate, W_up, W_down`). -/
theorem free_gauge_inv_recovers_block {d_model n_q n_kv P d_ff : Nat}
    (g : FreeGaugeElem d_model n_kv P d_ff)
    (B : TransformerBlock d_model n_q n_kv P d_ff) :
    BlockEq (applyFreeGauge (freeGaugeInv g) (applyFreeGauge g B)) B := by
  have hs1_cancel : MatEq d_model d_model
      (matMul d_model d_model d_model (diagMat d_model g.s1) (diagMat d_model g.s1_inv))
      (eyeMat d_model) := matMul_diag_inv d_model g.s1 g.s1_inv g.h_s1
  have hs2_cancel : MatEq d_model d_model
      (matMul d_model d_model d_model (diagMat d_model g.s2) (diagMat d_model g.s2_inv))
      (eyeMat d_model) := matMul_diag_inv d_model g.s2 g.s2_inv g.h_s2
  have hff_cancel : MatEq d_ff d_ff
      (matMul d_ff d_ff d_ff (diagMat d_ff g.d_ff_s) (diagMat d_ff g.d_ff_inv))
      (eyeMat d_ff) := matMul_diag_inv d_ff g.d_ff_s g.d_ff_inv g.h_ff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. gamma1
    intro j
    exact qEq_trans (qEq_symm (qMul_assoc (g.s1 j) (g.s1_inv j) (B.gamma1 j)))
      (qEq_trans (qEq_mul_congr (g.h_s1 j) (qEq_refl _)) (qOne_mul (B.gamma1 j)))
  · -- 2. W_Q
    intro r p i j
    let h := B.kvOf r
    let A1 := cstar (g.a_qk h p) (g.b_qk h p)
    let A2 := cstar ((freeGaugeInv g).a_qk h p) ((freeGaugeInv g).b_qk h p)
    let M1 := matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model g.s1)
    have hcomm := mat2ApplyRows_comm_diag_right d_model A1 M1 g.s1_inv
    have hstep1 := mat2ApplyRows_congr d_model (mat2Eq_refl A2) hcomm i j
    have hstep2 := mat2ApplyRows_comp d_model A2 A1 (matMul 2 d_model d_model M1 (diagMat d_model g.s1_inv)) i j
    have hmat_cancel : MatEq 2 d_model (matMul 2 d_model d_model M1 (diagMat d_model g.s1_inv)) (B.W_Q r p) :=
      fun rr cc =>
        qEq_trans (matMul_assoc 2 d_model d_model d_model (B.W_Q r p) (diagMat d_model g.s1) (diagMat d_model g.s1_inv) rr cc)
          (qEq_trans (matMul_congr 2 d_model d_model (fun _ _ => qEq_refl _) hs1_cancel rr cc)
            (matMul_eye_right 2 d_model (B.W_Q r p) rr cc))
    have hstep3 := mat2ApplyRows_congr d_model (cstar_inv_mul_cancel (g.a_qk h p) (g.b_qk h p) (g.h_qk h p)) hmat_cancel i j
    exact qEq_trans hstep1 (qEq_trans hstep2 (qEq_trans hstep3 (mat2ApplyRows_eye d_model (B.W_Q r p) i j)))
  · -- 3. W_K
    intro h p i j
    let A1 := cstarTransposeInv (g.a_qk h p) (g.b_qk h p) (g.h_qk h p)
    let A2 := cstarTransposeInv ((freeGaugeInv g).a_qk h p) ((freeGaugeInv g).b_qk h p) ((freeGaugeInv g).h_qk h p)
    let M1 := matMul 2 d_model d_model (B.W_K h p) (diagMat d_model g.s1)
    have hcomm := mat2ApplyRows_comm_diag_right d_model A1 M1 g.s1_inv
    have hstep1 := mat2ApplyRows_congr d_model (mat2Eq_refl A2) hcomm i j
    have hstep2 := mat2ApplyRows_comp d_model A2 A1 (matMul 2 d_model d_model M1 (diagMat d_model g.s1_inv)) i j
    have hmat_cancel : MatEq 2 d_model (matMul 2 d_model d_model M1 (diagMat d_model g.s1_inv)) (B.W_K h p) :=
      fun rr cc =>
        qEq_trans (matMul_assoc 2 d_model d_model d_model (B.W_K h p) (diagMat d_model g.s1) (diagMat d_model g.s1_inv) rr cc)
          (qEq_trans (matMul_congr 2 d_model d_model (fun _ _ => qEq_refl _) hs1_cancel rr cc)
            (matMul_eye_right 2 d_model (B.W_K h p) rr cc))
    have hstep3 := mat2ApplyRows_congr d_model
      (cstarTransposeInv_inv_cancel (g.a_qk h p) (g.b_qk h p) (g.h_qk h p) ((freeGaugeInv g).h_qk h p)) hmat_cancel i j
    exact qEq_trans hstep1 (qEq_trans hstep2 (qEq_trans hstep3 (mat2ApplyRows_eye d_model (B.W_K h p) i j)))
  · -- 4. W_V
    intro h i j
    let A := matMul (2 * P) d_model d_model (B.W_V h) (diagMat d_model g.s1)
    have p1 := matMul_assoc (2 * P) (2 * P) (2 * P) d_model (g.M_vo_inv h) (g.M_vo h)
      (matMul (2 * P) d_model d_model A (diagMat d_model g.s1_inv)) i j
    have p0 : MatEq (2 * P) d_model
        (matMul (2 * P) d_model d_model (matMul (2 * P) (2 * P) d_model (g.M_vo h) A) (diagMat d_model g.s1_inv))
        (matMul (2 * P) (2 * P) d_model (g.M_vo h) (matMul (2 * P) d_model d_model A (diagMat d_model g.s1_inv))) :=
      matMul_assoc (2 * P) (2 * P) d_model d_model (g.M_vo h) A (diagMat d_model g.s1_inv)
    have q1 := matMul_congr (2 * P) (2 * P) d_model (fun r c => qEq_refl (g.M_vo_inv h r c)) p0 i j
    have q2 := qEq_symm p1
    have q3 := matMul_congr (2 * P) (2 * P) d_model (g.h_vo_left h)
      (fun r c => qEq_refl (matMul (2 * P) d_model d_model A (diagMat d_model g.s1_inv) r c)) i j
    have q4 := matMul_eye_left (2 * P) d_model (matMul (2 * P) d_model d_model A (diagMat d_model g.s1_inv)) i j
    have q5 := matMul_assoc (2 * P) d_model d_model d_model (B.W_V h) (diagMat d_model g.s1) (diagMat d_model g.s1_inv) i j
    have q6 := matMul_congr (2 * P) d_model d_model (fun r c => qEq_refl (B.W_V h r c)) hs1_cancel i j
    have q7 := matMul_eye_right (2 * P) d_model (B.W_V h) i j
    exact qEq_trans q1 (qEq_trans q2 (qEq_trans q3 (qEq_trans q4 (qEq_trans q5 (qEq_trans q6 q7)))))
  · -- 5. W_O
    intro r i j
    exact qEq_trans (matMul_assoc d_model (2 * P) (2 * P) (2 * P) (B.W_O r) (g.M_vo_inv (B.kvOf r)) (g.M_vo (B.kvOf r)) i j)
      (qEq_trans (matMul_congr d_model (2 * P) (2 * P) (fun _ _ => qEq_refl _) (g.h_vo_left (B.kvOf r)) i j)
        (matMul_eye_right d_model (2 * P) (B.W_O r) i j))
  · -- 6. gamma2
    intro j
    exact qEq_trans (qEq_symm (qMul_assoc (g.s2 j) (g.s2_inv j) (B.gamma2 j)))
      (qEq_trans (qEq_mul_congr (g.h_s2 j) (qEq_refl _)) (qOne_mul (B.gamma2 j)))
  · -- 7. W_gate
    intro i j
    exact qEq_trans (matMul_assoc d_ff d_model d_model d_model B.W_gate (diagMat d_model g.s2) (diagMat d_model g.s2_inv) i j)
      (qEq_trans (matMul_congr d_ff d_model d_model (fun _ _ => qEq_refl _) hs2_cancel i j)
        (matMul_eye_right d_ff d_model B.W_gate i j))
  · -- 8. W_up
    intro i j
    let A := matMul d_ff d_model d_model B.W_up (diagMat d_model g.s2)
    have p0 := matMul_assoc d_ff d_ff d_model d_model (diagMat d_ff g.d_ff_inv) A (diagMat d_model g.s2_inv)
    have q1 := matMul_congr d_ff d_ff d_model (fun r c => qEq_refl (diagMat d_ff g.d_ff_s r c)) p0 i j
    have q2 := qEq_symm (matMul_assoc d_ff d_ff d_ff d_model (diagMat d_ff g.d_ff_s) (diagMat d_ff g.d_ff_inv)
      (matMul d_ff d_model d_model A (diagMat d_model g.s2_inv)) i j)
    have q3 := matMul_congr d_ff d_ff d_model hff_cancel
      (fun r c => qEq_refl (matMul d_ff d_model d_model A (diagMat d_model g.s2_inv) r c)) i j
    have q4 := matMul_eye_left d_ff d_model (matMul d_ff d_model d_model A (diagMat d_model g.s2_inv)) i j
    have q5 := matMul_assoc d_ff d_model d_model d_model B.W_up (diagMat d_model g.s2) (diagMat d_model g.s2_inv) i j
    have q6 := matMul_congr d_ff d_model d_model (fun r c => qEq_refl (B.W_up r c)) hs2_cancel i j
    have q7 := matMul_eye_right d_ff d_model B.W_up i j
    exact qEq_trans q1 (qEq_trans q2 (qEq_trans q3 (qEq_trans q4 (qEq_trans q5 (qEq_trans q6 q7)))))
  · -- 9. W_down
    intro i j
    exact qEq_trans (matMul_assoc d_model d_ff d_ff d_ff B.W_down (diagMat d_ff g.d_ff_s) (diagMat d_ff g.d_ff_inv) i j)
      (qEq_trans (matMul_congr d_model d_ff d_ff (fun _ _ => qEq_refl _) hff_cancel i j)
        (matMul_eye_right d_model d_ff B.W_down i j))

theorem cstarNormSq_mul (a1 b1 a2 b2 : QRat) :
    qEq (cstarNormSq (qSub (qMul a1 a2) (qMul b1 b2)) (qAdd (qMul a1 b2) (qMul b1 a2)))
        (qMul (cstarNormSq a1 b1) (cstarNormSq a2 b2)) := by
  -- Use exact Brahmagupta-Fibonacci identity via cleared denominators in Int:
  -- Let A1 = a1.num * b1.den, B1 = b1.num * a1.den, D1 = a1.den * b1.den
  -- Let A2 = a2.num * b2.den, B2 = b2.num * a2.den, D2 = a2.den * b2.den
  -- Or simply prove by expanding over QRat using our ring lemmas!
  let x := qMul a1 a2
  let y := qMul b1 b2
  let u := qMul a1 b2
  let v := qMul b1 a2
  have h1 : qEq (qSq (qSub x y)) (qSub (qAdd (qSq x) (qSq y)) (qMul (qOfInt 2) (qMul x y))) := by
    have p1 := qMul_add (qSub x y) x (qNeg y)
    have p2 := qAdd_mul x (qNeg y) x
    have p3 := qAdd_mul x (qNeg y) (qNeg y)
    have p4 : qEq (qMul (qNeg y) (qNeg y)) (qSq y) :=
      qEq_trans (qNeg_mul y (qNeg y)) (qEq_trans (qEq_neg_congr (qMul_neg y y)) (qNeg_neg (qSq y)))
    have p5 : qEq (qMul (qNeg y) x) (qNeg (qMul x y)) :=
      qEq_trans (qNeg_mul y x) (qEq_neg_congr (qMul_comm y x))
    have p6 : qEq (qMul x (qNeg y)) (qNeg (qMul x y)) := qMul_neg x y
    have hre4 : ∀ (c1 d1 c2 d2 : QRat),
        qEq (qAdd (qAdd c1 d1) (qAdd c2 d2)) (qAdd (qAdd c1 c2) (qAdd d1 d2)) := by
      intro c1 d1 c2 d2
      exact qEq_trans (qAdd_assoc c1 d1 _)
        (qEq_trans (qEq_add_congr (qEq_refl c1) (qEq_symm (qAdd_assoc d1 c2 d2)))
          (qEq_trans (qEq_add_congr (qEq_refl c1) (qEq_add_congr (qAdd_comm d1 c2) (qEq_refl d2)))
            (qEq_trans (qEq_add_congr (qEq_refl c1) (qAdd_assoc c2 d1 d2))
              (qEq_symm (qAdd_assoc c1 c2 _)))))
    have h2m : qEq (qAdd (qNeg (qMul x y)) (qNeg (qMul x y))) (qNeg (qMul (qOfInt 2) (qMul x y))) := by
      let m := qMul x y
      change ((-m.num) * m.den + (-m.num) * m.den) * (1 * m.den) = (-(2 * m.num)) * (m.den * m.den)
      rw [Int.one_mul, Int.neg_mul, Int.neg_mul, Int.add_mul, Int.neg_mul, Int.mul_assoc 2 m.num,
          Int.mul_assoc m.num m.den m.den]
      omega
    have hstep := qEq_trans p1 (qEq_add_congr (qEq_trans p2 (qEq_add_congr (qEq_refl _) p5))
                                              (qEq_trans p3 (qEq_add_congr p6 p4)))
    have hstep2 := qEq_trans hstep
      (qEq_trans (qEq_add_congr (qEq_refl _) (qAdd_comm _ _))
        (qEq_trans (hre4 (qSq x) (qNeg (qMul x y)) (qSq y) (qNeg (qMul x y)))
          (qEq_add_congr (qEq_refl _) h2m)))
    exact hstep2
  have h2 : qEq (qSq (qAdd u v)) (qAdd (qAdd (qSq u) (qSq v)) (qMul (qOfInt 2) (qMul u v))) := by
    have p1 := qMul_add (qAdd u v) u v
    have p2 := qAdd_mul u v u
    have p3 := qAdd_mul u v v
    have p4 := qMul_comm v u
    have hre4 : ∀ (c1 d1 c2 d2 : QRat),
        qEq (qAdd (qAdd c1 d1) (qAdd c2 d2)) (qAdd (qAdd c1 c2) (qAdd d1 d2)) := by
      intro c1 d1 c2 d2
      exact qEq_trans (qAdd_assoc c1 d1 _)
        (qEq_trans (qEq_add_congr (qEq_refl c1) (qEq_symm (qAdd_assoc d1 c2 d2)))
          (qEq_trans (qEq_add_congr (qEq_refl c1) (qEq_add_congr (qAdd_comm d1 c2) (qEq_refl d2)))
            (qEq_trans (qEq_add_congr (qEq_refl c1) (qAdd_assoc c2 d1 d2))
              (qEq_symm (qAdd_assoc c1 c2 _)))))
    have h2m : qEq (qAdd (qMul u v) (qMul u v)) (qMul (qOfInt 2) (qMul u v)) := by
      let m := qMul u v
      change (m.num * m.den + m.num * m.den) * (1 * m.den) = (2 * m.num) * (m.den * m.den)
      rw [Int.one_mul, Int.add_mul, Int.mul_assoc 2 m.num, Int.mul_assoc m.num m.den m.den]
      omega
    exact qEq_trans p1
      (qEq_trans (qEq_add_congr (qEq_trans p2 (qEq_add_congr (qEq_refl _) p4)) p3)
        (qEq_trans (qEq_add_congr (qEq_refl _) (qAdd_comm _ _))
          (qEq_trans (hre4 (qSq u) (qMul u v) (qSq v) (qMul u v))
            (qEq_add_congr (qEq_refl _) h2m))))
  have hxy_uv : qEq (qMul x y) (qMul u v) := by
    -- (a1*a2)*(b1*b2) = (a1*b2)*(b1*a2)
    exact qEq_trans (qMul_assoc a1 a2 (qMul b1 b2))
      (qEq_trans (qEq_mul_congr (qEq_refl a1)
        (qEq_trans (qEq_symm (qMul_assoc a2 b1 b2))
          (qEq_trans (qEq_mul_congr (qMul_comm a2 b1) (qEq_refl b2))
            (qEq_trans (qMul_assoc b1 a2 b2)
              (qEq_trans (qMul_comm b1 (qMul a2 b2))
                (qEq_trans (qEq_mul_congr (qMul_comm a2 b2) (qEq_refl b1))
                  (qEq_trans (qMul_assoc b2 a2 b1)
                    (qEq_mul_congr (qEq_refl b2) (qMul_comm a2 b1)))))))))
        (qEq_symm (qMul_assoc a1 b2 (qMul b1 a2))))
  have hre4 : ∀ (c1 d1 c2 d2 : QRat),
      qEq (qAdd (qAdd c1 d1) (qAdd c2 d2)) (qAdd (qAdd c1 c2) (qAdd d1 d2)) := by
    intro c1 d1 c2 d2
    exact qEq_trans (qAdd_assoc c1 d1 _)
      (qEq_trans (qEq_add_congr (qEq_refl c1) (qEq_symm (qAdd_assoc d1 c2 d2)))
        (qEq_trans (qEq_add_congr (qEq_refl c1) (qEq_add_congr (qAdd_comm d1 c2) (qEq_refl d2)))
          (qEq_trans (qEq_add_congr (qEq_refl c1) (qAdd_assoc c2 d1 d2))
            (qEq_symm (qAdd_assoc c1 c2 _)))))
  have hsq_mul : ∀ p q : QRat, qEq (qSq (qMul p q)) (qMul (qSq p) (qSq q)) := fun p q =>
    qEq_trans (qMul_assoc p q (qMul p q))
      (qEq_trans (qEq_mul_congr (qEq_refl p)
        (qEq_trans (qEq_symm (qMul_assoc q p q))
          (qEq_trans (qEq_mul_congr (qMul_comm q p) (qEq_refl q)) (qMul_assoc p q q))))
        (qEq_symm (qMul_assoc p p (qSq q))))
  have hcancel : qEq (qAdd (qNeg (qMul (qOfInt 2) (qMul x y))) (qMul (qOfInt 2) (qMul u v))) qZero :=
    qEq_trans (qEq_add_congr (qEq_neg_congr (qEq_mul_congr (qEq_refl (qOfInt 2)) hxy_uv)) (qEq_refl _))
      (qEq_trans (qAdd_comm _ _) (qAdd_neg_cancel _))
  have hL : qEq (cstarNormSq (qSub x y) (qAdd u v))
                (qAdd (qAdd (qSq x) (qSq y)) (qAdd (qSq u) (qSq v))) :=
    qEq_trans (qEq_add_congr h1 h2)
      (qEq_trans (hre4 _ _ _ _) (qEq_trans (qEq_add_congr (qEq_refl _) hcancel) (qAdd_zero _)))
  have hR : qEq (qMul (cstarNormSq a1 b1) (cstarNormSq a2 b2))
                (qAdd (qAdd (qSq x) (qSq y)) (qAdd (qSq u) (qSq v))) := by
    have r1 := qAdd_mul (qSq a1) (qSq b1) (qAdd (qSq a2) (qSq b2))
    have r2 := qEq_add_congr (qMul_add (qSq a1) (qSq a2) (qSq b2)) (qMul_add (qSq b1) (qSq a2) (qSq b2))
    have r3 : qEq (qAdd (qAdd (qMul (qSq a1) (qSq a2)) (qMul (qSq a1) (qSq b2)))
                        (qAdd (qMul (qSq b1) (qSq a2)) (qMul (qSq b1) (qSq b2))))
                  (qAdd (qAdd (qSq x) (qSq u)) (qAdd (qSq v) (qSq y))) :=
      qEq_add_congr (qEq_add_congr (qEq_symm (hsq_mul a1 a2)) (qEq_symm (hsq_mul a1 b2)))
                    (qEq_add_congr (qEq_symm (hsq_mul b1 a2)) (qEq_symm (hsq_mul b1 b2)))
    have r4 : qEq (qAdd (qAdd (qSq x) (qSq u)) (qAdd (qSq v) (qSq y)))
                  (qAdd (qAdd (qSq x) (qSq y)) (qAdd (qSq u) (qSq v))) :=
      qEq_trans (qEq_add_congr (qEq_refl _) (qAdd_comm (qSq v) (qSq y))) (hre4 (qSq x) (qSq u) (qSq y) (qSq v))
    exact qEq_trans r1 (qEq_trans r2 (qEq_trans r3 r4))
  exact qEq_trans hL (qEq_symm hR)

def freeGaugeComp {d_model n_kv P d_ff : Nat}
    (g2 g1 : FreeGaugeElem d_model n_kv P d_ff) : FreeGaugeElem d_model n_kv P d_ff where
  s1 := fun j => qMul (g1.s1 j) (g2.s1 j)
  s1_inv := fun j => qMul (g2.s1_inv j) (g1.s1_inv j)
  h_s1 := fun j =>
    qEq_trans (qMul_assoc (g1.s1 j) (g2.s1 j) (qMul (g2.s1_inv j) (g1.s1_inv j)))
      (qEq_trans (qEq_mul_congr (qEq_refl _)
        (qEq_trans (qEq_symm (qMul_assoc (g2.s1 j) (g2.s1_inv j) (g1.s1_inv j)))
          (qEq_trans (qEq_mul_congr (g2.h_s1 j) (qEq_refl _)) (qOne_mul _))))
        (g1.h_s1 j))
  M_vo := fun h => matMul (2 * P) (2 * P) (2 * P) (g2.M_vo h) (g1.M_vo h)
  M_vo_inv := fun h => matMul (2 * P) (2 * P) (2 * P) (g1.M_vo_inv h) (g2.M_vo_inv h)
  h_vo_left := fun h i j =>
    qEq_trans (matMul_assoc (2 * P) (2 * P) (2 * P) (2 * P) (g1.M_vo_inv h) (g2.M_vo_inv h)
      (matMul (2 * P) (2 * P) (2 * P) (g2.M_vo h) (g1.M_vo h)) i j)
      (qEq_trans (matMul_congr (2 * P) (2 * P) (2 * P) (fun r c => qEq_refl (g1.M_vo_inv h r c))
        (fun r c => qEq_trans (qEq_symm (matMul_assoc (2 * P) (2 * P) (2 * P) (2 * P)
            (g2.M_vo_inv h) (g2.M_vo h) (g1.M_vo h) r c))
          (qEq_trans (matMul_congr (2 * P) (2 * P) (2 * P) (g2.h_vo_left h)
              (fun a b => qEq_refl (g1.M_vo h a b)) r c)
            (matMul_eye_left (2 * P) (2 * P) (g1.M_vo h) r c))) i j)
        (g1.h_vo_left h i j))
  h_vo_right := fun h i j =>
    qEq_trans (matMul_assoc (2 * P) (2 * P) (2 * P) (2 * P) (g2.M_vo h) (g1.M_vo h)
      (matMul (2 * P) (2 * P) (2 * P) (g1.M_vo_inv h) (g2.M_vo_inv h)) i j)
      (qEq_trans (matMul_congr (2 * P) (2 * P) (2 * P) (fun r c => qEq_refl (g2.M_vo h r c))
        (fun r c => qEq_trans (qEq_symm (matMul_assoc (2 * P) (2 * P) (2 * P) (2 * P)
            (g1.M_vo h) (g1.M_vo_inv h) (g2.M_vo_inv h) r c))
          (qEq_trans (matMul_congr (2 * P) (2 * P) (2 * P) (g1.h_vo_right h)
              (fun a b => qEq_refl (g2.M_vo_inv h a b)) r c)
            (matMul_eye_left (2 * P) (2 * P) (g2.M_vo_inv h) r c))) i j)
        (g2.h_vo_right h i j))
  a_qk := fun h p => qSub (qMul (g2.a_qk h p) (g1.a_qk h p)) (qMul (g2.b_qk h p) (g1.b_qk h p))
  b_qk := fun h p => qAdd (qMul (g2.a_qk h p) (g1.b_qk h p)) (qMul (g2.b_qk h p) (g1.a_qk h p))
  h_qk := fun h p h0 => by
    have hmul0 := qEq_trans (qEq_symm (cstarNormSq_mul (g2.a_qk h p) (g2.b_qk h p) (g1.a_qk h p) (g1.b_qk h p))) h0
    cases (qMul_eq_zero_iff _ _).mp hmul0 with
    | inl h2 => exact g2.h_qk h p h2
    | inr h1 => exact g1.h_qk h p h1
  s2 := fun j => qMul (g1.s2 j) (g2.s2 j)
  s2_inv := fun j => qMul (g2.s2_inv j) (g1.s2_inv j)
  h_s2 := fun j =>
    qEq_trans (qMul_assoc (g1.s2 j) (g2.s2 j) (qMul (g2.s2_inv j) (g1.s2_inv j)))
      (qEq_trans (qEq_mul_congr (qEq_refl _)
        (qEq_trans (qEq_symm (qMul_assoc (g2.s2 j) (g2.s2_inv j) (g1.s2_inv j)))
          (qEq_trans (qEq_mul_congr (g2.h_s2 j) (qEq_refl _)) (qOne_mul _))))
        (g1.h_s2 j))
  d_ff_s := fun j => qMul (g1.d_ff_s j) (g2.d_ff_s j)
  d_ff_inv := fun j => qMul (g2.d_ff_inv j) (g1.d_ff_inv j)
  h_ff := fun j =>
    qEq_trans (qMul_assoc (g1.d_ff_s j) (g2.d_ff_s j) (qMul (g2.d_ff_inv j) (g1.d_ff_inv j)))
      (qEq_trans (qEq_mul_congr (qEq_refl _)
        (qEq_trans (qEq_symm (qMul_assoc (g2.d_ff_s j) (g2.d_ff_inv j) (g1.d_ff_inv j)))
          (qEq_trans (qEq_mul_congr (g2.h_ff j) (qEq_refl _)) (qOne_mul _))))
        (g1.h_ff j))

theorem cstarTransposeInv_comp (a2 b2 a1 b1 : QRat)
    (h2 : ¬ qEq (cstarNormSq a2 b2) qZero)
    (h1 : ¬ qEq (cstarNormSq a1 b1) qZero)
    (h12 : ¬ qEq (cstarNormSq (qSub (qMul a2 a1) (qMul b2 b1))
                              (qAdd (qMul a2 b1) (qMul b2 a1))) qZero) :
    mat2Eq (mat2Mul (cstarTransposeInv a2 b2 h2) (cstarTransposeInv a1 b1 h1))
           (cstarTransposeInv (qSub (qMul a2 a1) (qMul b2 b1))
                              (qAdd (qMul a2 b1) (qMul b2 a1)) h12) := by
  let N2 := cstarNormSq a2 b2
  let N1 := cstarNormSq a1 b1
  let a12 := qSub (qMul a2 a1) (qMul b2 b1)
  let b12 := qAdd (qMul a2 b1) (qMul b2 a1)
  let N12 := cstarNormSq a12 b12
  let invN2 := qInv N2 h2
  let invN1 := qInv N1 h1
  let invN12 := qInv N12 h12
  have hprod_one : qEq (qMul (qMul invN2 invN1) N12) qOne := by
    have p1 : qEq (qMul (qMul invN2 invN1) N12) (qMul (qMul invN2 invN1) (qMul N2 N1)) :=
      qEq_mul_congr (qEq_refl _) (cstarNormSq_mul a2 b2 a1 b1)
    have p2 : qEq (qMul (qMul invN2 invN1) (qMul N2 N1))
                  (qMul (qMul invN2 N2) (qMul invN1 N1)) :=
      qEq_trans (qMul_assoc invN2 invN1 (qMul N2 N1))
        (qEq_trans (qEq_mul_congr (qEq_refl invN2)
          (qEq_trans (qEq_symm (qMul_assoc invN1 N2 N1))
            (qEq_trans (qEq_mul_congr (qMul_comm invN1 N2) (qEq_refl N1))
              (qMul_assoc N2 invN1 N1))))
          (qEq_symm (qMul_assoc invN2 N2 (qMul invN1 N1))))
    exact qEq_trans p1 (qEq_trans p2
      (qEq_trans (qEq_mul_congr (qInv_mul_cancel N2 h2) (qInv_mul_cancel N1 h1)) (qMul_one qOne)))
  have hinv_eq : qEq (qMul invN2 invN1) invN12 :=
    qEq_mul_cancel_right h12 (qEq_trans hprod_one (qEq_symm (qInv_mul_cancel N12 h12)))
  have hre : ∀ x y : QRat, qEq (qMul (qMul invN2 x) (qMul invN1 y)) (qMul invN12 (qMul x y)) := fun x y =>
    qEq_trans (qMul_assoc invN2 x (qMul invN1 y))
      (qEq_trans (qEq_mul_congr (qEq_refl invN2)
        (qEq_trans (qEq_symm (qMul_assoc x invN1 y))
          (qEq_trans (qEq_mul_congr (qMul_comm x invN1) (qEq_refl y)) (qMul_assoc invN1 x y))))
        (qEq_trans (qEq_symm (qMul_assoc invN2 invN1 (qMul x y)))
          (qEq_mul_congr hinv_eq (qEq_refl (qMul x y)))))
  have ha_part : qEq (qSub (qMul (qMul invN2 a2) (qMul invN1 a1)) (qMul (qMul invN2 b2) (qMul invN1 b1)))
                     (qMul invN12 a12) :=
    qEq_trans (qEq_sub_congr (hre a2 a1) (hre b2 b1))
      (qEq_trans (qEq_add_congr (qEq_refl _) (qEq_symm (qMul_neg invN12 _))) (qEq_symm (qMul_add invN12 _ _)))
  have hb_part : qEq (qAdd (qMul (qMul invN2 a2) (qMul invN1 b1)) (qMul (qMul invN2 b2) (qMul invN1 a1)))
                     (qMul invN12 b12) :=
    qEq_trans (qEq_add_congr (hre a2 b1) (hre b2 a1)) (qEq_symm (qMul_add invN12 _ _))
  exact mat2Eq_trans
    (cstar_group_mul (qMul invN2 a2) (qMul invN2 b2) (qMul invN1 a1) (qMul invN1 b1))
    ⟨ha_part, qEq_neg_congr hb_part, hb_part, ha_part⟩

/-- Complete 9/9-field Group Composition Homomorphism Law:
    `applyFreeGauge g2 (applyFreeGauge g1 B) = applyFreeGauge (freeGaugeComp g2 g1) B`
    across ALL 9 fields (`gamma1, W_Q, W_K, W_V, W_O, gamma2, W_gate, W_up, W_down`). -/
theorem free_gauge_comp_action_block {d_model n_q n_kv P d_ff : Nat}
    (g2 g1 : FreeGaugeElem d_model n_kv P d_ff)
    (B : TransformerBlock d_model n_q n_kv P d_ff) :
    BlockEq (applyFreeGauge g2 (applyFreeGauge g1 B))
            (applyFreeGauge (freeGaugeComp g2 g1) B) := by
  have hdiag_mul : ∀ (n : Nat) (x y : Fin n → QRat),
      MatEq n n (matMul n n n (diagMat n x) (diagMat n y)) (diagMat n (fun j => qMul (x j) (y j))) := by
    intro n x y i j
    exact qEq_trans (matMul_diag_left n n x (diagMat n y) i j) (qEq_symm (qMul_assoc (x i) (y i) (deltaQ i.val j.val)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. gamma1
    intro j
    exact qEq_symm (qMul_assoc (g2.s1_inv j) (g1.s1_inv j) (B.gamma1 j))
  · -- 2. W_Q
    intro r p i j
    let h := B.kvOf r
    let A1 := cstar (g1.a_qk h p) (g1.b_qk h p)
    let A2 := cstar (g2.a_qk h p) (g2.b_qk h p)
    let M1 := matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model g1.s1)
    have hcomm := mat2ApplyRows_comm_diag_right d_model A1 M1 g2.s1
    have hstep1 := mat2ApplyRows_congr d_model (mat2Eq_refl A2) hcomm i j
    have hstep2 := mat2ApplyRows_comp d_model A2 A1 (matMul 2 d_model d_model M1 (diagMat d_model g2.s1)) i j
    have hmat_comp : MatEq 2 d_model
        (matMul 2 d_model d_model M1 (diagMat d_model g2.s1))
        (matMul 2 d_model d_model (B.W_Q r p) (diagMat d_model (freeGaugeComp g2 g1).s1)) :=
      fun rr cc =>
        qEq_trans (matMul_assoc 2 d_model d_model d_model (B.W_Q r p) (diagMat d_model g1.s1) (diagMat d_model g2.s1) rr cc)
          (matMul_congr 2 d_model d_model (fun _ _ => qEq_refl _) (hdiag_mul d_model g1.s1 g2.s1) rr cc)
    have hstep3 := mat2ApplyRows_congr d_model
      (cstar_group_mul (g2.a_qk h p) (g2.b_qk h p) (g1.a_qk h p) (g1.b_qk h p)) hmat_comp i j
    exact qEq_trans hstep1 (qEq_trans hstep2 hstep3)
  · -- 3. W_K
    intro h p i j
    let A1 := cstarTransposeInv (g1.a_qk h p) (g1.b_qk h p) (g1.h_qk h p)
    let A2 := cstarTransposeInv (g2.a_qk h p) (g2.b_qk h p) (g2.h_qk h p)
    let M1 := matMul 2 d_model d_model (B.W_K h p) (diagMat d_model g1.s1)
    have hcomm := mat2ApplyRows_comm_diag_right d_model A1 M1 g2.s1
    have hstep1 := mat2ApplyRows_congr d_model (mat2Eq_refl A2) hcomm i j
    have hstep2 := mat2ApplyRows_comp d_model A2 A1 (matMul 2 d_model d_model M1 (diagMat d_model g2.s1)) i j
    have hmat_comp : MatEq 2 d_model
        (matMul 2 d_model d_model M1 (diagMat d_model g2.s1))
        (matMul 2 d_model d_model (B.W_K h p) (diagMat d_model (freeGaugeComp g2 g1).s1)) :=
      fun rr cc =>
        qEq_trans (matMul_assoc 2 d_model d_model d_model (B.W_K h p) (diagMat d_model g1.s1) (diagMat d_model g2.s1) rr cc)
          (matMul_congr 2 d_model d_model (fun _ _ => qEq_refl _) (hdiag_mul d_model g1.s1 g2.s1) rr cc)
    have hstep3 := mat2ApplyRows_congr d_model
      (cstarTransposeInv_comp (g2.a_qk h p) (g2.b_qk h p) (g1.a_qk h p) (g1.b_qk h p)
        (g2.h_qk h p) (g1.h_qk h p) ((freeGaugeComp g2 g1).h_qk h p)) hmat_comp i j
    exact qEq_trans hstep1 (qEq_trans hstep2 hstep3)
  · -- 4. W_V
    intro h i j
    let A := matMul (2 * P) d_model d_model (B.W_V h) (diagMat d_model g1.s1)
    have p0 : MatEq (2 * P) d_model
        (matMul (2 * P) d_model d_model (matMul (2 * P) (2 * P) d_model (g1.M_vo h) A) (diagMat d_model g2.s1))
        (matMul (2 * P) (2 * P) d_model (g1.M_vo h) (matMul (2 * P) d_model d_model A (diagMat d_model g2.s1))) :=
      matMul_assoc (2 * P) (2 * P) d_model d_model (g1.M_vo h) A (diagMat d_model g2.s1)
    have q1 := matMul_congr (2 * P) (2 * P) d_model (fun r c => qEq_refl (g2.M_vo h r c)) p0 i j
    have q2 := qEq_symm (matMul_assoc (2 * P) (2 * P) (2 * P) d_model (g2.M_vo h) (g1.M_vo h)
      (matMul (2 * P) d_model d_model A (diagMat d_model g2.s1)) i j)
    have hA2 : MatEq (2 * P) d_model
        (matMul (2 * P) d_model d_model A (diagMat d_model g2.s1))
        (matMul (2 * P) d_model d_model (B.W_V h) (diagMat d_model (freeGaugeComp g2 g1).s1)) :=
      fun rr cc =>
        qEq_trans (matMul_assoc (2 * P) d_model d_model d_model (B.W_V h) (diagMat d_model g1.s1) (diagMat d_model g2.s1) rr cc)
          (matMul_congr (2 * P) d_model d_model (fun _ _ => qEq_refl _) (hdiag_mul d_model g1.s1 g2.s1) rr cc)
    have q3 := matMul_congr (2 * P) (2 * P) d_model (fun r c => qEq_refl ((freeGaugeComp g2 g1).M_vo h r c)) hA2 i j
    exact qEq_trans q1 (qEq_trans q2 q3)
  · -- 5. W_O
    intro r i j
    exact matMul_assoc d_model (2 * P) (2 * P) (2 * P) (B.W_O r) (g1.M_vo_inv (B.kvOf r)) (g2.M_vo_inv (B.kvOf r)) i j
  · -- 6. gamma2
    intro j
    exact qEq_symm (qMul_assoc (g2.s2_inv j) (g1.s2_inv j) (B.gamma2 j))
  · -- 7. W_gate
    intro i j
    exact qEq_trans (matMul_assoc d_ff d_model d_model d_model B.W_gate (diagMat d_model g1.s2) (diagMat d_model g2.s2) i j)
      (matMul_congr d_ff d_model d_model (fun _ _ => qEq_refl _) (hdiag_mul d_model g1.s2 g2.s2) i j)
  · -- 8. W_up
    intro i j
    let A := matMul d_ff d_model d_model B.W_up (diagMat d_model g1.s2)
    have p0 := matMul_assoc d_ff d_ff d_model d_model (diagMat d_ff g1.d_ff_inv) A (diagMat d_model g2.s2)
    have q1 := matMul_congr d_ff d_ff d_model (fun r c => qEq_refl (diagMat d_ff g2.d_ff_inv r c)) p0 i j
    have q2 := qEq_symm (matMul_assoc d_ff d_ff d_ff d_model (diagMat d_ff g2.d_ff_inv) (diagMat d_ff g1.d_ff_inv)
      (matMul d_ff d_model d_model A (diagMat d_model g2.s2)) i j)
    have hA2 : MatEq d_ff d_model
        (matMul d_ff d_model d_model A (diagMat d_model g2.s2))
        (matMul d_ff d_model d_model B.W_up (diagMat d_model (freeGaugeComp g2 g1).s2)) :=
      fun rr cc =>
        qEq_trans (matMul_assoc d_ff d_model d_model d_model B.W_up (diagMat d_model g1.s2) (diagMat d_model g2.s2) rr cc)
          (matMul_congr d_ff d_model d_model (fun _ _ => qEq_refl _) (hdiag_mul d_model g1.s2 g2.s2) rr cc)
    have q3 := matMul_congr d_ff d_ff d_model (hdiag_mul d_ff g2.d_ff_inv g1.d_ff_inv) hA2 i j
    exact qEq_trans q1 (qEq_trans q2 q3)
  · -- 9. W_down
    intro i j
    exact qEq_trans (matMul_assoc d_model d_ff d_ff d_ff B.W_down (diagMat d_ff g1.d_ff_s) (diagMat d_ff g2.d_ff_s) i j)
      (matMul_congr d_model d_ff d_ff (fun r c => qEq_refl (B.W_down r c)) (hdiag_mul d_ff g1.d_ff_s g2.d_ff_s) i j)

/-! ### Exact Closed-Form `D^*` Strict Dominance Inside `GL(d_h) = U_{d_h} * D^{-1}` Over `O(d_h)` -/

/-- Exact two-sided `V -> O` (and `Q <-> K`) quantization distortion functional:
    `Phi(d) = (sum_j a_j^2 * d_inv_j^2) * (sum_k b_k^2 * d_k^2)`,
    where `a_j^2 = sigma_j^{eff}` and `b_k^2 = w_{O,k}`.
    Modeling scope disclosure: inside `GL(d_h) = U_{d_h} * D^{-1}`, this functional isolates the
    diagonal scaling factor `D` relative to orthogonal `R_2 = U_{d_h} ∈ O(d_h)` (`d = 1`),
    assuming `U_{d_h}` is distortion-neutral on the isotropic post-scaled coordinates. -/
def voDistortion (n : Nat) (a b d d_inv : Fin n → QRat) : QRat :=
  qMul (sumFin n (fun j => qMul (qSq (a j)) (qSq (d_inv j))))
       (sumFin n (fun k => qMul (qSq (b k)) (qSq (d k))))

def voCauchyMin (n : Nat) (a b : Fin n → QRat) : QRat :=
  qSq (sumFin n (fun j => qMul (a j) (b j)))

/-- Exact Arbitrary-Dimension Lagrange / Cauchy-Schwarz Identity:
    `2 * (Phi(d) - (sum_j a_j * b_j)^2) = sum_j sum_k (a_j*d_inv_j * b_k*d_k - a_k*d_inv_k * b_j*d_j)^2`. -/
theorem vo_distortion_lagrange_identity (n : Nat) (a b d d_inv : Fin n → QRat)
    (hinv : ∀ j, qEq (qMul (d j) (d_inv j)) qOne) :
    qEq (qMul (qOfInt 2) (qSub (voDistortion n a b d d_inv) (voCauchyMin n a b)))
        (sumFin n (fun j => sumFin n (fun k =>
          qSq (qSub (qMul (qMul (a j) (d_inv j)) (qMul (b k) (d k)))
                    (qMul (qMul (a k) (d_inv k)) (qMul (b j) (d j))))))) := by
  let u : Fin n → QRat := fun j => qMul (a j) (d_inv j)
  let v : Fin n → QRat := fun k => qMul (b k) (d k)
  -- First note: u_j * v_j = a_j * b_j!
  have huv : ∀ j, qEq (qMul (u j) (v j)) (qMul (a j) (b j)) := by
    intro j
    have s1 := qMul_assoc (a j) (d_inv j) (qMul (b j) (d j))
    have s2 : qEq (qMul (d_inv j) (qMul (b j) (d j))) (b j) :=
      qEq_trans (qEq_symm (qMul_assoc (d_inv j) (b j) (d j)))
        (qEq_trans (qEq_mul_congr (qMul_comm (d_inv j) (b j)) (qEq_refl (d j)))
          (qEq_trans (qMul_assoc (b j) (d_inv j) (d j))
            (qEq_trans (qEq_mul_congr (qEq_refl (b j)) (qEq_trans (qMul_comm _ _) (hinv j)))
              (qMul_one (b j)))))
    exact qEq_trans s1 (qEq_mul_congr (qEq_refl (a j)) s2)
  have hu_sq : ∀ j, qEq (qSq (u j)) (qMul (qSq (a j)) (qSq (d_inv j))) := fun j =>
    qEq_trans (qMul_assoc (a j) (d_inv j) (qMul (a j) (d_inv j)))
      (qEq_trans (qEq_mul_congr (qEq_refl (a j))
        (qEq_trans (qEq_symm (qMul_assoc (d_inv j) (a j) (d_inv j)))
          (qEq_trans (qEq_mul_congr (qMul_comm (d_inv j) (a j)) (qEq_refl _))
            (qMul_assoc (a j) (d_inv j) (d_inv j)))))
        (qEq_symm (qMul_assoc (a j) (a j) (qSq (d_inv j)))))
  have hv_sq : ∀ k, qEq (qSq (v k)) (qMul (qSq (b k)) (qSq (d k))) := fun k =>
    qEq_trans (qMul_assoc (b k) (d k) (qMul (b k) (d k)))
      (qEq_trans (qEq_mul_congr (qEq_refl (b k))
        (qEq_trans (qEq_symm (qMul_assoc (d k) (b k) (d k)))
          (qEq_trans (qEq_mul_congr (qMul_comm (d k) (b k)) (qEq_refl _))
            (qMul_assoc (b k) (d k) (d k)))))
        (qEq_symm (qMul_assoc (b k) (b k) (qSq (d k)))))
  -- Expand each `(x - y)^2 = x^2 + y^2 - 2xy` directly in QRat:
  have hterm : ∀ x y : QRat,
      qEq (qSq (qSub x y)) (qSub (qAdd (qSq x) (qSq y)) (qMul (qOfInt 2) (qMul x y))) := by
    intro x y
    change ((x.num * y.den + (-y.num) * x.den) * (x.num * y.den + (-y.num) * x.den)) *
           ((x.den * x.den * (y.den * y.den)) * (1 * (x.den * y.den))) =
           ((x.num * x.num * (y.den * y.den) + y.num * y.num * (x.den * x.den)) * (1 * (x.den * y.den)) +
            (-(2 * (x.num * y.num))) * (x.den * x.den * (y.den * y.den))) *
           ((x.den * y.den) * (x.den * y.den))
    let X := x.num * y.den
    let Y := y.num * x.den
    let D := x.den * y.den
    rw [Int.one_mul, Int.neg_mul, Int.neg_mul]
    have hD2 : x.den * x.den * (y.den * y.den) = D * D := by
      show x.den * x.den * (y.den * y.den) = (x.den * y.den) * (x.den * y.den)
      rw [Int.mul_assoc, Int.mul_left_comm x.den y.den y.den, ← Int.mul_assoc]
    have hX2 : x.num * x.num * (y.den * y.den) = X * X := by
      show x.num * x.num * (y.den * y.den) = (x.num * y.den) * (x.num * y.den)
      rw [Int.mul_assoc, Int.mul_left_comm x.num y.den y.den, ← Int.mul_assoc]
    have hY2 : y.num * y.num * (x.den * x.den) = Y * Y := by
      show y.num * y.num * (x.den * x.den) = (y.num * x.den) * (y.num * x.den)
      rw [Int.mul_assoc, Int.mul_left_comm y.num x.den x.den, ← Int.mul_assoc]
    have hXY : x.num * y.num * D = X * Y := by
      show x.num * y.num * (x.den * y.den) = (x.num * y.den) * (y.num * x.den)
      rw [Int.mul_assoc, Int.mul_comm x.den y.den,
          Int.mul_left_comm y.num y.den x.den, ← Int.mul_assoc]
    rw [hD2, hX2, hY2]
    have h2xy : (2 * (x.num * y.num)) * (D * D) = (2 * (X * Y)) * D := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 (x.num * y.num) D, hXY]
    rw [h2xy]
    have hR : ((X * X + Y * Y) * D + -(2 * (X * Y) * D)) * (D * D) =
              ((X * X + Y * Y) - 2 * (X * Y)) * (D * D * D) := by
      rw [← Int.neg_mul, ← Int.add_mul, Int.mul_assoc, Int.mul_comm D (D * D)]
      rw [← Int.sub_eq_add_neg]
    rw [hR]
    have hL : (X + -Y) * (X + -Y) = (X * X + Y * Y) - 2 * (X * Y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_mul_neg,
          Int.mul_comm Y X]
      omega
    rw [hL]
  -- Double sum of `(u_j*v_k - u_k*v_j)^2`:
  --   Term A: sum_j sum_k (u_j*v_k)^2 = (sum_j u_j^2) * (sum_k v_k^2) = Phi
  --   Term B: sum_j sum_k (u_k*v_j)^2 = (sum_k u_k^2) * (sum_j v_j^2) = Phi
  --   Term C: sum_j sum_k 2*(u_j*v_k)*(u_k*v_j) = 2 * (sum_j u_j*v_j) * (sum_k u_k*v_k) = 2 * CauMin
  let SU := sumFin n (fun j => qSq (u j))
  let SV := sumFin n (fun k => qSq (v k))
  let SUV := sumFin n (fun j => qMul (u j) (v j))
  have hPhi_eq : qEq (voDistortion n a b d d_inv) (qMul SU SV) :=
    qEq_mul_congr (sumFin_congr n _ _ (fun j => qEq_symm (hu_sq j)))
                  (sumFin_congr n _ _ (fun k => qEq_symm (hv_sq k)))
  have hMin_eq : qEq (voCauchyMin n a b) (qSq SUV) :=
    qEq_mul_congr (sumFin_congr n _ _ (fun j => qEq_symm (huv j)))
                  (sumFin_congr n _ _ (fun j => qEq_symm (huv j)))
  have hSumA : qEq (sumFin n (fun j => sumFin n (fun k => qSq (qMul (u j) (v k))))) (qMul SU SV) := by
    have h1 : qEq (sumFin n (fun j => sumFin n (fun k => qSq (qMul (u j) (v k)))))
                  (sumFin n (fun j => qMul (qSq (u j)) SV)) := by
      apply sumFin_congr
      intro j
      have hsq : ∀ k, qEq (qSq (qMul (u j) (v k))) (qMul (qSq (u j)) (qSq (v k))) := fun k =>
        qEq_trans (qMul_assoc (u j) (v k) (qMul (u j) (v k)))
          (qEq_trans (qEq_mul_congr (qEq_refl (u j))
            (qEq_trans (qEq_symm (qMul_assoc (v k) (u j) (v k)))
              (qEq_trans (qEq_mul_congr (qMul_comm (v k) (u j)) (qEq_refl _))
                (qMul_assoc (u j) (v k) (v k)))))
            (qEq_symm (qMul_assoc (u j) (u j) (qSq (v k)))))
      exact qEq_trans (sumFin_congr n _ _ hsq) (sumFin_mul_left n (qSq (u j)) _)
    exact qEq_trans h1 (sumFin_mul_right n _ SV)
  have hSumB : qEq (sumFin n (fun j => sumFin n (fun k => qSq (qMul (u k) (v j))))) (qMul SU SV) :=
    qEq_trans (sumFin_swap n n (fun j k => qSq (qMul (u k) (v j)))) hSumA
  have hSumC : qEq (sumFin n (fun j => sumFin n (fun k =>
      qMul (qOfInt 2) (qMul (qMul (u j) (v k)) (qMul (u k) (v j))))))
      (qMul (qOfInt 2) (qSq SUV)) := by
    have h1 : qEq (sumFin n (fun j => sumFin n (fun k =>
        qMul (qOfInt 2) (qMul (qMul (u j) (v k)) (qMul (u k) (v j))))))
      (qMul (qOfInt 2) (sumFin n (fun j => sumFin n (fun k =>
        qMul (qMul (u j) (v j)) (qMul (u k) (v k)))))) := by
      have hinner : ∀ j k, qEq (qMul (qMul (u j) (v k)) (qMul (u k) (v j)))
                               (qMul (qMul (u j) (v j)) (qMul (u k) (v k))) := fun j k =>
        qEq_trans (qMul_assoc (u j) (v k) (qMul (u k) (v j)))
          (qEq_trans (qEq_mul_congr (qEq_refl (u j))
            (qEq_trans (qEq_symm (qMul_assoc (v k) (u k) (v j)))
              (qEq_trans (qEq_mul_congr (qMul_comm (v k) (u k)) (qEq_refl (v j)))
                (qEq_trans (qMul_assoc (u k) (v k) (v j))
                  (qEq_trans (qMul_comm (u k) (qMul (v k) (v j)))
                    (qEq_trans (qEq_mul_congr (qMul_comm (v k) (v j)) (qEq_refl (u k)))
                      (qEq_trans (qMul_assoc (v j) (v k) (u k))
                        (qEq_mul_congr (qEq_refl (v j)) (qMul_comm (v k) (u k))))))))))
            (qEq_symm (qMul_assoc (u j) (v j) (qMul (u k) (v k)))))
      have t1 := sumFin_congr n _ _ (fun j =>
        qEq_trans (sumFin_congr n _ _ (fun k => qEq_mul_congr (qEq_refl (qOfInt 2)) (hinner j k)))
          (sumFin_mul_left n (qOfInt 2) _))
      exact qEq_trans t1 (sumFin_mul_left n (qOfInt 2) _)
    have h2 : qEq (sumFin n (fun j => sumFin n (fun k => qMul (qMul (u j) (v j)) (qMul (u k) (v k)))))
                  (qSq SUV) :=
      qEq_trans (sumFin_congr n _ _ (fun j => sumFin_mul_left n (qMul (u j) (v j)) _))
        (sumFin_mul_right n _ SUV)
    exact qEq_trans h1 (qEq_mul_congr (qEq_refl (qOfInt 2)) h2)
  have hsum_neg : ∀ (m : Nat) (f : Fin m → QRat),
      qEq (sumFin m (fun i => qNeg (f i))) (qNeg (sumFin m f)) := by
    intro m f
    induction m with
    | zero => exact qEq_refl qZero
    | succ m ih =>
      have hna : ∀ x y : QRat, qEq (qAdd (qNeg x) (qNeg y)) (qNeg (qAdd x y)) := by
        intro x y
        change ((-x.num) * y.den + (-y.num) * x.den) * (x.den * y.den) =
               (-(x.num * y.den + y.num * x.den)) * (x.den * y.den)
        apply congrArg (fun t => t * (x.den * y.den))
        rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
      exact qEq_trans (qEq_add_congr (ih _) (qEq_refl _)) (hna _ _)
  have hRHS : qEq (sumFin n (fun j => sumFin n (fun k =>
        qSq (qSub (qMul (u j) (v k)) (qMul (u k) (v j))))))
      (qSub (qAdd (qMul SU SV) (qMul SU SV)) (qMul (qOfInt 2) (qSq SUV))) := by
    have h1 := sumFin_congr n _ _ (fun j => sumFin_congr n _ _ (fun k => hterm (qMul (u j) (v k)) (qMul (u k) (v j))))
    have h2 := sumFin_congr n _ _ (fun j => sumFin_add n
      (fun k => qAdd (qSq (qMul (u j) (v k))) (qSq (qMul (u k) (v j))))
      (fun k => qNeg (qMul (qOfInt 2) (qMul (qMul (u j) (v k)) (qMul (u k) (v j))))))
    have h3 := sumFin_add n
      (fun j => sumFin n (fun k => qAdd (qSq (qMul (u j) (v k))) (qSq (qMul (u k) (v j)))))
      (fun j => sumFin n (fun k => qNeg (qMul (qOfInt 2) (qMul (qMul (u j) (v k)) (qMul (u k) (v j))))))
    have hAB : qEq (sumFin n (fun j => sumFin n (fun k => qAdd (qSq (qMul (u j) (v k))) (qSq (qMul (u k) (v j))))))
                   (qAdd (qMul SU SV) (qMul SU SV)) :=
      qEq_trans (sumFin_congr n _ _ (fun j => sumFin_add n _ _))
        (qEq_trans (sumFin_add n _ _) (qEq_add_congr hSumA hSumB))
    have hCneg : qEq (sumFin n (fun j => sumFin n (fun k =>
        qNeg (qMul (qOfInt 2) (qMul (qMul (u j) (v k)) (qMul (u k) (v j)))))))
        (qNeg (qMul (qOfInt 2) (qSq SUV))) :=
      qEq_trans (sumFin_congr n _ _ (fun j => hsum_neg n _))
        (qEq_trans (hsum_neg n _) (qEq_neg_congr hSumC))
    exact qEq_trans h1 (qEq_trans h2 (qEq_trans h3 (qEq_add_congr hAB hCneg)))
  have h2x : ∀ x : QRat, qEq (qMul (qOfInt 2) x) (qAdd x x) := by
    intro x
    change (2 * x.num) * (x.den * x.den) = (x.num * x.den + x.num * x.den) * (1 * x.den)
    rw [Int.one_mul, Int.add_mul, Int.mul_assoc 2 x.num, Int.mul_assoc x.num x.den x.den]
    omega
  have hLHS : qEq (qMul (qOfInt 2) (qSub (voDistortion n a b d d_inv) (voCauchyMin n a b)))
                  (qSub (qAdd (qMul SU SV) (qMul SU SV)) (qMul (qOfInt 2) (qSq SUV))) :=
    qEq_trans (qEq_mul_congr (qEq_refl (qOfInt 2)) (qEq_sub_congr hPhi_eq hMin_eq))
      (qEq_trans (qMul_add (qOfInt 2) (qMul SU SV) (qNeg (qSq SUV)))
        (qEq_add_congr (h2x (qMul SU SV)) (qMul_neg (qOfInt 2) (qSq SUV))))
  exact qEq_trans hLHS (qEq_symm hRHS)

theorem vo_distortion_ge_min (n : Nat) (a b d d_inv : Fin n → QRat)
    (hinv : ∀ j, qEq (qMul (d j) (d_inv j)) qOne) :
    qLe (voCauchyMin n a b) (voDistortion n a b d d_inv) := by
  rw [qLe_iff_sub_nonneg]
  have hlag := vo_distortion_lagrange_identity n a b d d_inv hinv
  have hnn : qNonneg (sumFin n (fun j => sumFin n (fun k =>
      qSq (qSub (qMul (qMul (a j) (d_inv j)) (qMul (b k) (d k)))
                (qMul (qMul (a k) (d_inv k)) (qMul (b j) (d j))))))) :=
    sumFin_nonneg n _ (fun j => sumFin_nonneg n _ (fun k => qSq_nonneg _))
  have h2nn : qNonneg (qMul (qOfInt 2) (qSub (voDistortion n a b d d_inv) (voCauchyMin n a b))) :=
    (qNonneg_congr hlag).mpr hnn
  change 0 ≤ 2 * (qSub (voDistortion n a b d d_inv) (voCauchyMin n a b)).num at h2nn
  change 0 ≤ (qSub (voDistortion n a b d d_inv) (voCauchyMin n a b)).num
  omega

/-- Exact closed-form attainment at `d_j^* = s_j / r_j = sigma_j^{1/4} * w_{O,j}^{-1/4}`
    (represented constructively over exact `Q` via `s_j^2 = a_j`, `r_j^2 = b_j`). -/
theorem vo_distortion_attained_at_dstar (n : Nat) (s r : Fin n → QRat)
    (hs : ∀ j, ¬ qEq (s j) qZero) (hr : ∀ j, ¬ qEq (r j) qZero) :
    let a : Fin n → QRat := fun j => qSq (s j)
    let b : Fin n → QRat := fun j => qSq (r j)
    let dstar : Fin n → QRat := fun j => qMul (s j) (qInv (r j) (hr j))
    let dstar_inv : Fin n → QRat := fun j => qMul (r j) (qInv (s j) (hs j))
    (∀ j, qEq (qMul (dstar j) (dstar_inv j)) qOne) ∧
    qEq (voDistortion n a b dstar dstar_inv) (voCauchyMin n a b) := by
  intro a b dstar dstar_inv
  have hinv : ∀ j, qEq (qMul (dstar j) (dstar_inv j)) qOne := by
    intro j
    have s1 := qMul_assoc (s j) (qInv (r j) (hr j)) (qMul (r j) (qInv (s j) (hs j)))
    have s2 := qEq_mul_congr (qEq_refl (s j))
      (qEq_trans (qEq_symm (qMul_assoc (qInv (r j) (hr j)) (r j) (qInv (s j) (hs j))))
        (qEq_trans (qEq_mul_congr (qInv_mul_cancel (r j) (hr j)) (qEq_refl _)) (qOne_mul _)))
    exact qEq_trans s1 (qEq_trans s2 (qMul_inv_cancel (s j) (hs j)))
  refine ⟨hinv, ?_⟩
  have hterm1 : ∀ j, qEq (qMul (qSq (a j)) (qSq (dstar_inv j))) (qMul (a j) (b j)) := by
    intro j
    -- a_j^2 * (r_j * s_j^{-1})^2 = s_j^2 * s_j^2 * r_j^2 * (s_j^{-1})^2 = s_j^2 * r_j^2 = a_j * b_j!
    have hsq_inv : qEq (qSq (dstar_inv j)) (qMul (b j) (qSq (qInv (s j) (hs j)))) :=
      qEq_trans (qMul_assoc (r j) (qInv (s j) (hs j)) (qMul (r j) (qInv (s j) (hs j))))
        (qEq_trans (qEq_mul_congr (qEq_refl (r j))
          (qEq_trans (qEq_symm (qMul_assoc (qInv (s j) (hs j)) (r j) (qInv (s j) (hs j))))
            (qEq_trans (qEq_mul_congr (qMul_comm (qInv (s j) (hs j)) (r j)) (qEq_refl _))
              (qMul_assoc (r j) (qInv (s j) (hs j)) (qInv (s j) (hs j))))))
          (qEq_symm (qMul_assoc (r j) (r j) (qSq (qInv (s j) (hs j))))))
    have ha_cancel : qEq (qMul (a j) (qSq (qInv (s j) (hs j)))) qOne :=
      qEq_trans (qMul_assoc (s j) (s j) (qSq (qInv (s j) (hs j))))
        (qEq_trans (qEq_mul_congr (qEq_refl (s j))
          (qEq_trans (qEq_symm (qMul_assoc (s j) (qInv (s j) (hs j)) (qInv (s j) (hs j))))
            (qEq_trans (qEq_mul_congr (qMul_inv_cancel (s j) (hs j)) (qEq_refl _)) (qOne_mul _))))
          (qMul_inv_cancel (s j) (hs j)))
    exact qEq_trans (qEq_mul_congr (qEq_refl _) hsq_inv)
      (qEq_trans (qMul_assoc (a j) (a j) (qMul (b j) (qSq (qInv (s j) (hs j)))))
        (qEq_mul_congr (qEq_refl (a j))
          (qEq_trans (qEq_mul_congr (qEq_refl (a j)) (qMul_comm (b j) (qSq (qInv (s j) (hs j)))))
            (qEq_trans (qEq_symm (qMul_assoc (a j) (qSq (qInv (s j) (hs j))) (b j)))
              (qEq_trans (qEq_mul_congr ha_cancel (qEq_refl (b j))) (qOne_mul (b j)))))))
  have hterm2 : ∀ k, qEq (qMul (qSq (b k)) (qSq (dstar k))) (qMul (a k) (b k)) := by
    intro k
    have hsq_d : qEq (qSq (dstar k)) (qMul (a k) (qSq (qInv (r k) (hr k)))) :=
      qEq_trans (qMul_assoc (s k) (qInv (r k) (hr k)) (qMul (s k) (qInv (r k) (hr k))))
        (qEq_trans (qEq_mul_congr (qEq_refl (s k))
          (qEq_trans (qEq_symm (qMul_assoc (qInv (r k) (hr k)) (s k) (qInv (r k) (hr k))))
            (qEq_trans (qEq_mul_congr (qMul_comm (qInv (r k) (hr k)) (s k)) (qEq_refl _))
              (qMul_assoc (s k) (qInv (r k) (hr k)) (qInv (r k) (hr k))))))
          (qEq_symm (qMul_assoc (s k) (s k) (qSq (qInv (r k) (hr k))))))
    have hb_cancel : qEq (qMul (b k) (qSq (qInv (r k) (hr k)))) qOne :=
      qEq_trans (qMul_assoc (r k) (r k) (qSq (qInv (r k) (hr k))))
        (qEq_trans (qEq_mul_congr (qEq_refl (r k))
          (qEq_trans (qEq_symm (qMul_assoc (r k) (qInv (r k) (hr k)) (qInv (r k) (hr k))))
            (qEq_trans (qEq_mul_congr (qMul_inv_cancel (r k) (hr k)) (qEq_refl _)) (qOne_mul _))))
          (qMul_inv_cancel (r k) (hr k)))
    exact qEq_trans (qEq_mul_congr (qEq_refl _) hsq_d)
      (qEq_trans (qMul_assoc (b k) (b k) (qMul (a k) (qSq (qInv (r k) (hr k)))))
        (qEq_trans (qEq_mul_congr (qEq_refl (b k))
          (qEq_trans (qEq_mul_congr (qEq_refl (b k)) (qMul_comm (a k) (qSq (qInv (r k) (hr k)))))
            (qEq_trans (qEq_symm (qMul_assoc (b k) (qSq (qInv (r k) (hr k))) (a k)))
              (qEq_trans (qEq_mul_congr hb_cancel (qEq_refl (a k))) (qOne_mul (a k))))))
          (qMul_comm (b k) (a k))))
  exact qEq_mul_congr (sumFin_congr n _ _ hterm1) (sumFin_congr n _ _ hterm2)

/-- Non-proportionality witness `(j0, k0)` forces `j0 ≠ k0` and hence dimension `n ≥ 2`. -/
theorem vo_gl_nonprop_implies_dim_ge_two (n : Nat) (s r : Fin n → QRat)
    (j0 k0 : Fin n)
    (hnonprop : ¬ qEq (qMul (qSq (s j0)) (qSq (r k0))) (qMul (qSq (s k0)) (qSq (r j0)))) :
    2 ≤ n := by
  have hne : j0.val ≠ k0.val := by
    intro hval
    have hjk : j0 = k0 := Fin.ext hval
    subst hjk
    exact hnonprop (qEq_refl _)
  have hj := j0.isLt
  have hk := k0.isLt
  omega

/-- Strict Dominance Theorem: Inside `GL(d_h) = U_{d_h} * D^{-1}` (under orthogonal `U`-neutrality,
    with non-proportionality witness forcing `n ≥ 2` per `vo_gl_nonprop_implies_dim_ge_two`),
    closed-form `D^* = Sigma^{1/4} |W_O|^{-1/2}` STRICTLY DOMINATES orthogonal `R_2 = U_{d_h} ∈ O(d_h)`
    (`d = 1`) whenever `Sigma` and `w_O` are NOT proportional! -/
theorem vo_gl_strictly_dominates_orthogonal_r2 (n : Nat) (s r : Fin n → QRat)
    (hs : ∀ j, ¬ qEq (s j) qZero) (hr : ∀ j, ¬ qEq (r j) qZero)
    (j0 k0 : Fin n)
    (hnonprop : ¬ qEq (qMul (qSq (s j0)) (qSq (r k0))) (qMul (qSq (s k0)) (qSq (r j0)))) :
    let a : Fin n → QRat := fun j => qSq (s j)
    let b : Fin n → QRat := fun j => qSq (r j)
    let dstar : Fin n → QRat := fun j => qMul (s j) (qInv (r j) (hr j))
    let dstar_inv : Fin n → QRat := fun j => qMul (r j) (qInv (s j) (hs j))
    qLt (voDistortion n a b dstar dstar_inv)
        (voDistortion n a b (fun _ => qOne) (fun _ => qOne)) := by
  intro a b dstar dstar_inv
  have hmin := (vo_distortion_attained_at_dstar n s r hs hr).2
  have hlag := vo_distortion_lagrange_identity n a b (fun _ => qOne) (fun _ => qOne) (fun _ => qMul_one qOne)
  have hterm_pos : qPos (qSq (qSub (qMul (qMul (a j0) qOne) (qMul (b k0) qOne))
                                   (qMul (qMul (a k0) qOne) (qMul (b j0) qOne)))) := by
    apply qSq_pos_of_ne_zero
    intro hz
    have heq := (qEq_iff_sub_zero _ _).mpr hz
    have hl : qEq (qMul (qMul (a j0) qOne) (qMul (b k0) qOne)) (qMul (a j0) (b k0)) :=
      qEq_mul_congr (qMul_one _) (qMul_one _)
    have hr' : qEq (qMul (qMul (a k0) qOne) (qMul (b j0) qOne)) (qMul (a k0) (b j0)) :=
      qEq_mul_congr (qMul_one _) (qMul_one _)
    exact hnonprop (qEq_trans (qEq_symm hl) (qEq_trans heq hr'))
  have hsum_pos : qPos (sumFin n (fun j => sumFin n (fun k =>
      qSq (qSub (qMul (qMul (a j) qOne) (qMul (b k) qOne))
                (qMul (qMul (a k) qOne) (qMul (b j) qOne)))))) :=
    sumFin_pos_of_exists_pos n _
      (fun j => sumFin_nonneg n _ (fun k => qSq_nonneg _))
      j0
      (sumFin_pos_of_exists_pos n _ (fun k => qSq_nonneg _) k0 hterm_pos)
  have h2pos : qPos (qMul (qOfInt 2) (qSub (voDistortion n a b (fun _ => qOne) (fun _ => qOne))
                                           (voCauchyMin n a b))) :=
    (qPos_congr hlag).mpr hsum_pos
  have hsub_pos : qPos (qSub (voDistortion n a b (fun _ => qOne) (fun _ => qOne))
                             (voCauchyMin n a b)) := by
    change 0 < 2 * (qSub (voDistortion n a b (fun _ => qOne) (fun _ => qOne))
                         (voCauchyMin n a b)).num at h2pos
    change 0 < (qSub (voDistortion n a b (fun _ => qOne) (fun _ => qOne))
                     (voCauchyMin n a b)).num
    omega
  have hlt := (qLt_iff_sub_pos _ _).mpr hsub_pos
  exact (qLt_congr (qEq_symm hmin) (qEq_refl _)).mp hlt

/-- Concrete exact-`Q` witness: `sigma = (16, 1)`, `w_O = (1, 16)`, `d^* = (2, 1/2)` achieves
    `Phi(d^*) = 64 < 289 = Phi(1)` (`4.5156x` / `+6.55 dB` reduction over orthogonal `R_2`). -/
theorem vo_gl_dominance_exact_witness :
    let a : Fin 2 → QRat := fun j => if j.val = 0 then qOfInt 4 else qOne
    let b : Fin 2 → QRat := fun j => if j.val = 0 then qOne else qOfInt 4
    let dstar : Fin 2 → QRat := fun j => if j.val = 0 then qOfInt 2 else ⟨1, 2, by omega⟩
    let dstar_inv : Fin 2 → QRat := fun j => if j.val = 0 then ⟨1, 2, by omega⟩ else qOfInt 2
    qEq (voDistortion 2 a b dstar dstar_inv) (qOfInt 64) ∧
    qEq (voDistortion 2 a b (fun _ => qOne) (fun _ => qOne)) (qOfInt 289) ∧
    qLt (voDistortion 2 a b dstar dstar_inv)
        (voDistortion 2 a b (fun _ => qOne) (fun _ => qOne)) := by
  refine ⟨?_, ?_, ?_⟩
  · show _ = _; decide
  · show _ = _; decide
  · show _ < _; decide

/-- Exact `Q <-> K` RoPE-Plane `(C^*)^{P}` Scale Strict Dominance Over `SO(2)^{P}`:
    Setting `sqrtEK p = (sK p)^2 = E_{K,p}^{1/2}` and `sqrtEQ p = (sQ p)^2 = E_{Q,p}^{1/2}`
    (so `voDistortion` squares `sqrtEK`/`sqrtEQ` to the plane energies `E_{K,p}`/`E_{Q,p}`, with
    non-proportionality forcing `P ≥ 2`), choosing `r_p^* = sK p / sQ p = (E_{K,p} / E_{Q,p})^{1/4}`
    strictly beats `r_p = 1` (`SO(2)`) whenever plane energies `E_Q` and `E_K` are non-proportional! -/
theorem qk_rope_cstar_strictly_dominates_so2 (P : Nat) (sK sQ : Fin P → QRat)
    (hsK : ∀ p, ¬ qEq (sK p) qZero) (hsQ : ∀ p, ¬ qEq (sQ p) qZero)
    (p0 p1 : Fin P)
    (hnonprop : ¬ qEq (qMul (qSq (sK p0)) (qSq (sQ p1))) (qMul (qSq (sK p1)) (qSq (sQ p0)))) :
    let sqrtEK : Fin P → QRat := fun p => qSq (sK p)
    let sqrtEQ : Fin P → QRat := fun p => qSq (sQ p)
    let rstar : Fin P → QRat := fun p => qMul (sK p) (qInv (sQ p) (hsQ p))
    let rstar_inv : Fin P → QRat := fun p => qMul (sQ p) (qInv (sK p) (hsK p))
    qLt (voDistortion P sqrtEK sqrtEQ rstar rstar_inv)
        (voDistortion P sqrtEK sqrtEQ (fun _ => qOne) (fun _ => qOne)) :=
  vo_gl_strictly_dominates_orthogonal_r2 P sK sQ hsK hsQ p0 p1 hnonprop

end GaugeGroup
