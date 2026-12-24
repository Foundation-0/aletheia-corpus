/- Reading edition
Proves rational height bounds behave well under multiplication, addition, and finite sums,
and introduces tracked height predicates for rationals and matrices with step counters
closed under ring operations.
-/

import P.SpecialPoints.H.HermitianDataHeightBounds
import P.AdditionalResults.I.IteratedExponentialTowerCalculus

set_option autoImplicit false
namespace PureShimuraBounds2.B
open GrowthBounds (ScaleAtLeast65536 E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem heightAtMost_iff : HeightAtMost2 B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem heightAtMost_mono (h : HeightAtMost2 B q) (l : B ≤ B') : HeightAtMost2 B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem heightAtMost_of_int {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : HeightAtMost2 B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem abs_le_of_heightAtMost (h : HeightAtMost2 B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem heightAtMost_mul (h : HeightAtMost2 B p) (h' : HeightAtMost2 B' q) : HeightAtMost2 (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := heightAtMost_iff.1 h
  obtain ⟨b, e, b1, e0, e1, rfl⟩ := heightAtMost_iff.1 h'
  exact heightAtMost_iff.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 b1), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem heightAtMost_add (h : HeightAtMost2 B p) (h' : HeightAtMost2 B' q) : HeightAtMost2 (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := heightAtMost_iff.1 h
  obtain ⟨b, e, b1, e0, e1, rfl⟩ := heightAtMost_iff.1 h'
  refine heightAtMost_iff.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 b1)
theorem heightAtMost_sum {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, HeightAtMost2 B (f i)) : HeightAtMost2 ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact heightAtMost_add (h a) ih
def tracedHeight (j R : ℕ) (q : ℚ) : Prop := ∃ B, HeightAtMost2 B q ∧ Le j R B
def matrixTracedHeight {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, tracedHeight j R (A x y)
namespace tracedHeight
theorem pairSub (h : HeightAtMost2 B q) (l : B ≤ R) : tracedHeight j R q := ⟨B, h, .pairSub l⟩
theorem mono (h : tracedHeight j R q) (l : j ≤ k := by omega) : tracedHeight k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem outputMatrix (b : ScaleAtLeast65536 R) (h : tracedHeight j R q) : HeightAtMost2 (GrowthBounds.slotDegree j R) q := h.elim fun _ a => heightAtMost_mono a.1 (a.2 b)
theorem heightAtMost_E_succ (b : ScaleAtLeast65536 R) (h : tracedHeight j (E k R) q) (l : j ≤ 99 := by omega) : HeightAtMost2 (E (k + 1) R) q :=
  h.elim fun _ a => heightAtMost_mono a.1 (GrowthBounds.le_E_succ_of_Le b (a.2.mono l))
theorem mul (h : tracedHeight j R p) (h' : tracedHeight j R q) : tracedHeight (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, heightAtMost_mul a a', b.mul b'⟩
theorem add (h : tracedHeight j R p) (h' : tracedHeight j R q) : tracedHeight (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, heightAtMost_add a a', (b.mul b').add (b.mul b')⟩
theorem neg2 (h : tracedHeight j R q) : tracedHeight j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem sub2 (h : tracedHeight j R p) (h' : tracedHeight j R q) : tracedHeight (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.neg2
theorem ite6 (c : Prop) [Decidable c] (h : tracedHeight j R p) : tracedHeight j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .discriminant_estimates_le_bound⟩]
theorem one2 : tracedHeight j R 1 := ⟨1, ⟨by simp, by simp⟩, .discriminant_estimates_le_bound⟩
theorem sum2 {ι : Type} [Fintype ι] {f : ι → ℚ} (b : ScaleAtLeast65536 R) (c : Le j R (Fintype.card ι)) (h : ∀ i, tracedHeight j R (f i)) :
    tracedHeight (j + 3) R (∑ i, f i) := ⟨_, heightAtMost_sum _ fun i => (h i).outputMatrix b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end tracedHeight
namespace matrixTracedHeight
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : matrixTracedHeight j R A) (l : j ≤ k := by omega) : matrixTracedHeight k R A := fun x y => (h x y).mono l
theorem add (h : matrixTracedHeight j R A) (h' : matrixTracedHeight j R A') : matrixTracedHeight (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem sub2 (h : matrixTracedHeight j R A) (h' : matrixTracedHeight j R A') : matrixTracedHeight (j + 2) R (A - A') := fun x y => (h x y).sub2 (h' x y)
theorem smul (h : tracedHeight j R q) (h' : matrixTracedHeight j R A) : matrixTracedHeight (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem one2 [DecidableEq a] : matrixTracedHeight j R (1 : Matrix a a ℚ) := fun _ _ => tracedHeight.ite6 _ tracedHeight.one2
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : ScaleAtLeast65536 R) (l : Fintype.card b ≤ R) (h : matrixTracedHeight j R A) (h' : matrixTracedHeight j R C) :
    matrixTracedHeight (j + 4) R (A * C) := fun x y => tracedHeight.sum2 g (.pairSub l) fun i => (h x i).mul (h' i y)
theorem sum2 {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : ScaleAtLeast65536 R) (l : Fintype.card ι ≤ R) (h : ∀ i, matrixTracedHeight j R (f i)) :
    matrixTracedHeight (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact tracedHeight.sum2 g (.pairSub l) fun i => h i x y
end matrixTracedHeight

end PureShimuraBounds2.B
