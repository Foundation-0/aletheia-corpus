-- SPDX-License-Identifier: MIT
/-
Part B2: Exact finite-dimensional algebraic identities arising in the study of
gravity water waves (Zakharov 1968; Craig-Sulem 1993). Only algebraic kernels are
formalized; no harmonic analysis or PDE well-posedness statement is claimed.
Covers:
  * 3-wave algebra: Cauchy-Schwarz over Q, strict 3-wave non-resonance, the constant-1
    inequality in the regime r3 <= min(r1, r2), the 2 - sqrt(2) constant for the second
    regime, and a sharpness witness showing the constant-1 inequality fails outside its regime.
  * 4-wave algebra: an exact rational parameterization of a nontrivial resonance curve and
    a simple algebraic obstruction for three coincident frequencies.
  * Curved-bottom symbol algebra: the (V, B) bordered Schur inverse, the cleared symbols
    l, m and the identity g l + i xi . m = 0, simple null vanishing at zero output
    frequency, and the equality of two cleared cubic forms.
  * Formal Dirichlet-to-Neumann symbols G_1, G_2 (as algebraic expressions in free norm
    parameters): recursive-to-closed reduction, symmetry and gauge vanishing.
  * 2-jet polarization and the inertia of the cleared dispersion Hessian 2|xi|^2 I - 3 xi xi^T.
  * Scaling-exponent arithmetic Delta s = 1/4 - 1/p_u.
Pure-Init Lean 4.36.0, axioms strictly within [propext, Quot.sound].
-/

import Strike3.RatQ
import Strike3.TaylorJets

namespace Strike3.WaterWaveJets

open Strike3.RatQ

/-! ### Finite-Dimensional Vector Helpers over RatQ and Int -/

def dotQ (d : Nat) (u v : Nat → RatQ) : RatQ :=
  RatQ.sumNat d (fun i => u i * v i)

def normSqQ (d : Nat) (u : Nat → RatQ) : RatQ := dotQ d u u

def vecAddQ (u v : Nat → RatQ) : Nat → RatQ := fun i => u i + v i
def vecSubQ (u v : Nat → RatQ) : Nat → RatQ := fun i => u i - v i
def vecNegQ (u : Nat → RatQ) : Nat → RatQ := fun i => -u i
def vecScaleQ (c : RatQ) (u : Nat → RatQ) : Nat → RatQ := fun i => c * u i

theorem dotQ_comm (d : Nat) (u v : Nat → RatQ) : dotQ d u v = dotQ d v u :=
  RatQ.sumNat_congr (fun i _ => RatQ.mul_comm (u i) (v i))

theorem dotQ_add_left (d : Nat) (u v w : Nat → RatQ) :
    dotQ d (vecAddQ u v) w = dotQ d u w + dotQ d v w := by
  unfold dotQ vecAddQ
  rw [← RatQ.sumNat_add]
  exact RatQ.sumNat_congr (fun i _ => RatQ.add_mul (u i) (v i) (w i))

theorem dotQ_add_right (d : Nat) (u v w : Nat → RatQ) :
    dotQ d u (vecAddQ v w) = dotQ d u v + dotQ d u w := by
  rw [dotQ_comm, dotQ_add_left, dotQ_comm d v u, dotQ_comm d w u]

theorem dotQ_sub_right (d : Nat) (u v w : Nat → RatQ) :
    dotQ d u (vecSubQ v w) = dotQ d u v - dotQ d u w := by
  have h1 : dotQ d u (vecSubQ v w) + dotQ d u w = dotQ d u v := by
    rw [← dotQ_add_right]
    apply RatQ.sumNat_congr
    intro i _
    unfold vecAddQ vecSubQ
    rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
  rw [← h1, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]

theorem dotQ_scale_left (d : Nat) (c : RatQ) (u v : Nat → RatQ) :
    dotQ d (vecScaleQ c u) v = c * dotQ d u v := by
  unfold dotQ vecScaleQ
  rw [← RatQ.sumNat_mul_left]
  exact RatQ.sumNat_congr (fun i _ => RatQ.mul_assoc c (u i) (v i))

theorem dotQ_scale_right (d : Nat) (c : RatQ) (u v : Nat → RatQ) :
    dotQ d u (vecScaleQ c v) = c * dotQ d u v := by
  rw [dotQ_comm, dotQ_scale_left, dotQ_comm]

theorem normSqQ_nonneg (d : Nat) (u : Nat → RatQ) : 0 ≤ normSqQ d u :=
  RatQ.sumNat_nonneg (fun i _ => RatQ.sq_nonneg (u i))

theorem one_add_normSqQ_pos (d : Nat) (p : Nat → RatQ) : 0 < 1 + normSqQ d p := by
  have h := normSqQ_nonneg d p
  have h1 := RatQ.add_le_add_left h 1
  rw [RatQ.add_zero] at h1
  exact RatQ.lt_of_lt_of_le (by decide : (0 : RatQ) < 1) h1

/-! ### 3-Wave Non-Resonance, the Constant-1 Inequality and its Sharpness -/

/-- Exact all-dimension Lagrange identity over RatQ:
    sum_{i,j < d} (u_i v_j - u_j v_i)^2 = 2 * (|u|^2 |v|^2 - (u . v)^2). -/
private theorem lagrange_identity_Q (d : Nat) (u v : Nat → RatQ) :
    RatQ.sumNat d (fun i => RatQ.sumNat d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      RatQ.ofNat 2 * (normSqQ d u * normSqQ d v - dotQ d u v * dotQ d u v) := by
  have hexp : ∀ a b : RatQ, (a - b) * (a - b) = a * a + b * b - RatQ.ofNat 2 * (a * b) := by
    intro a b
    have h2 : RatQ.ofNat 2 * (a * b) = a * b + a * b := by
      have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
      rw [this, RatQ.add_mul, RatQ.one_mul]
    rw [h2, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm b a]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    ac_rfl
  have hterm : ∀ i j : Nat,
      (u i * v j - u j * v i) * (u i * v j - u j * v i) =
      (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) +
        (-(RatQ.ofNat 2 * ((u i * v i) * (u j * v j)))) := by
    intro i j
    rw [hexp (u i * v j) (u j * v i), RatQ.sub_eq_add_neg]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 2; ac_rfl
  have h1 : RatQ.sumNat d (fun i => RatQ.sumNat d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      RatQ.sumNat d (fun i =>
        RatQ.sumNat d (fun j => (u i * u i) * (v j * v j)) +
        RatQ.sumNat d (fun j => (u j * u j) * (v i * v i)) +
        RatQ.sumNat d (fun j => -(RatQ.ofNat 2 * ((u i * v i) * (u j * v j))))) := by
    apply RatQ.sumNat_congr
    intro i _
    rw [← RatQ.sumNat_add, ← RatQ.sumNat_add]
    exact RatQ.sumNat_congr (fun j _ => hterm i j)
  rw [h1, RatQ.sumNat_add, RatQ.sumNat_add]
  have hA : RatQ.sumNat d (fun i => RatQ.sumNat d (fun j => (u i * u i) * (v j * v j))) =
      normSqQ d u * normSqQ d v := by
    have hinner : ∀ i, RatQ.sumNat d (fun j => (u i * u i) * (v j * v j)) =
        (u i * u i) * normSqQ d v := fun i => RatQ.sumNat_mul_left d (u i * u i) (fun j => v j * v j)
    rw [RatQ.sumNat_congr (fun i _ => hinner i), RatQ.sumNat_mul_right]
    rfl
  have hB : RatQ.sumNat d (fun i => RatQ.sumNat d (fun j => (u j * u j) * (v i * v i))) =
      normSqQ d u * normSqQ d v := by
    have hinner : ∀ i, RatQ.sumNat d (fun j => (u j * u j) * (v i * v i)) =
        normSqQ d u * (v i * v i) := fun i => RatQ.sumNat_mul_right d (fun j => u j * u j) (v i * v i)
    rw [RatQ.sumNat_congr (fun i _ => hinner i), RatQ.sumNat_mul_left]
    rfl
  have hC : RatQ.sumNat d (fun i => RatQ.sumNat d (fun j => -(RatQ.ofNat 2 * ((u i * v i) * (u j * v j))))) =
      -(RatQ.ofNat 2 * (dotQ d u v * dotQ d u v)) := by
    have hneg : ∀ (n : Nat) (f : Nat → RatQ), RatQ.sumNat n (fun k => -(f k)) = -(RatQ.sumNat n f) := by
      intro n f
      induction n with
      | zero => exact RatQ.neg_zero.symm
      | succ k ih => rw [RatQ.sumNat_succ, RatQ.sumNat_succ, ih, RatQ.neg_add]
    have hinner : ∀ i, RatQ.sumNat d (fun j => -(RatQ.ofNat 2 * ((u i * v i) * (u j * v j)))) =
        -(RatQ.ofNat 2 * ((u i * v i) * dotQ d u v)) := by
      intro i
      rw [hneg, RatQ.sumNat_mul_left, RatQ.sumNat_mul_left]
      rfl
    rw [RatQ.sumNat_congr (fun i _ => hinner i), hneg, RatQ.sumNat_mul_left, RatQ.sumNat_mul_right]
    rfl
  rw [hA, hB, hC]
  have h2 : RatQ.ofNat 2 * (normSqQ d u * normSqQ d v) =
      normSqQ d u * normSqQ d v + normSqQ d u * normSqQ d v := by
    have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [this, RatQ.add_mul, RatQ.one_mul]
  rw [RatQ.mul_sub, h2, RatQ.sub_eq_add_neg]

/-- Exact all-dimension Cauchy-Schwarz inequality over RatQ: (u . v)^2 <= |u|^2 |v|^2. -/
theorem vec_cauchy_schwarz_sq (d : Nat) (u v : Nat → RatQ) :
    dotQ d u v * dotQ d u v ≤ normSqQ d u * normSqQ d v := by
  have hnonneg : 0 ≤ RatQ.sumNat d (fun i => RatQ.sumNat d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    RatQ.sumNat_nonneg (fun i _ => RatQ.sumNat_nonneg (fun j _ => RatQ.sq_nonneg _))
  rw [lagrange_identity_Q d u v] at hnonneg
  have h2pos : (0 : RatQ) < RatQ.ofNat 2 := RatQ.ofNat_pos (by decide)
  have hdiff : 0 ≤ normSqQ d u * normSqQ d v - dotQ d u v * dotQ d u v := by
    have := RatQ.mul_le_mul_of_nonneg_left hnonneg (RatQ.le_of_lt (RatQ.inv_pos h2pos))
    rw [RatQ.mul_zero, ← RatQ.mul_assoc, RatQ.inv_mul_cancel (RatQ.ne_of_gt h2pos), RatQ.one_mul] at this
    exact this
  exact RatQ.sub_nonneg_iff.mp hdiff

/-- Exact 3-wave strict non-resonance obstruction.
    For ANY positive r1, r2, r3 representing |xi_j|^{1/2} with triangle bound r3^2 <= r1^2 + r2^2,
    (r1 + r2)^2 - r3^2 >= 2 r1 r2 > 0, and therefore r1 + r2 > r3 strictly (even when collinear!). -/
theorem threeWave_nonresonance (r1 r2 r3 : RatQ)
    (h1 : 0 < r1) (h2 : 0 < r2) (h3 : 0 < r3)
    (htri : r3 * r3 ≤ r1 * r1 + r2 * r2) :
    RatQ.ofNat 2 * r1 * r2 ≤ (r1 + r2) * (r1 + r2) - r3 * r3 ∧ r3 < r1 + r2 := by
  have hexp : (r1 + r2) * (r1 + r2) = r1 * r1 + r2 * r2 + RatQ.ofNat 2 * r1 * r2 := by
    have h2eq : RatQ.ofNat 2 * r1 * r2 = r1 * r2 + r1 * r2 := by
      have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
      rw [this, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
    rw [h2eq, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm r2 r1]
    ac_rfl
  have hbound : RatQ.ofNat 2 * r1 * r2 ≤ (r1 + r2) * (r1 + r2) - r3 * r3 := by
    rw [hexp]
    have hsub : 0 ≤ r1 * r1 + r2 * r2 - r3 * r3 := RatQ.sub_nonneg_iff.mpr htri
    have hrearr : r1 * r1 + r2 * r2 + RatQ.ofNat 2 * r1 * r2 - r3 * r3 =
        (r1 * r1 + r2 * r2 - r3 * r3) + RatQ.ofNat 2 * r1 * r2 := by
      simp only [RatQ.sub_eq_add_neg]; ac_rfl
    rw [hrearr]
    have := RatQ.add_le_add_right hsub (RatQ.ofNat 2 * r1 * r2)
    rwa [RatQ.zero_add] at this
  have h2pos : 0 < RatQ.ofNat 2 * r1 * r2 :=
    RatQ.mul_pos (RatQ.mul_pos (RatQ.ofNat_pos (by decide)) h1) h2
  have hsq_lt : r3 * r3 < (r1 + r2) * (r1 + r2) :=
    RatQ.sub_pos_iff.mp (RatQ.lt_of_lt_of_le h2pos hbound)
  refine ⟨hbound, ?_⟩
  rcases RatQ.le_total (r1 + r2) r3 with hle | hge
  · have hpos12 : 0 < r1 + r2 := by
      have := RatQ.add_lt_add h1 h2; rwa [RatQ.add_zero] at this
    have hsq_ge : (r1 + r2) * (r1 + r2) ≤ r3 * r3 :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hle (RatQ.le_of_lt hpos12))
                    (RatQ.mul_le_mul_of_nonneg_right hle (RatQ.le_of_lt h3))
    exact absurd hsq_lt (RatQ.not_lt_of_le hsq_ge)
  · rw [RatQ.lt_iff_le_and_ne]
    refine ⟨hge, ?_⟩
    intro heq
    rw [heq] at hsq_lt
    exact RatQ.ne_of_lt hsq_lt rfl

/-- Constant-1 inequality in the regime r3 <= min(r1, r2):
    min(r1, r2) <= r1 + r2 - r3 (stated for each of r1, r2). -/
theorem threeWave_box_a_sharp (r1 r2 r3 : RatQ)
    (h3 : 0 < r3) (h31 : r3 ≤ r1) (h32 : r3 ≤ r2) :
    r1 ≤ r1 + r2 - r3 ∧ r2 ≤ r1 + r2 - r3 ∧ r1 + r2 - r3 < r1 + r2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := RatQ.sub_nonneg_iff.mpr h32
    have := RatQ.add_le_add_left h r1
    rw [RatQ.add_zero, RatQ.sub_eq_add_neg, ← RatQ.add_assoc] at this
    exact this
  · have h := RatQ.sub_nonneg_iff.mpr h31
    have := RatQ.add_le_add_left h r2
    rw [RatQ.add_zero, RatQ.sub_eq_add_neg, ← RatQ.add_assoc, RatQ.add_comm r2 r1] at this
    exact this
  · have hneg : -r3 < 0 := by
      have h' := RatQ.add_lt_add_right h3 (-r3)
      rwa [RatQ.zero_add, RatQ.add_neg_cancel] at h'
    have := RatQ.add_lt_add_left hneg (r1 + r2)
    rwa [RatQ.add_zero] at this

private theorem box_b_sq_identity (u r1 r2 : RatQ) :
    (u * r1 + r2) * (u * r1 + r2) - (r1 * r1 + r2 * r2) =
      r1 * (RatQ.ofNat 2 * u * (r2 - r1) + ((1 + u) * (1 + u) - RatQ.ofNat 2) * r1) := by
  have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
  have h1u : (1 + u) * (1 + u) - RatQ.ofNat 2 = u * u + RatQ.ofNat 2 * u - 1 := by
    rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.one_mul, RatQ.mul_one, h2, RatQ.add_mul, RatQ.one_mul]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
    have hperm : 1 + u + (u + u * u) + (-1 + -1) = (1 + -1) + (u * u + (u + u) + -1) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.zero_add]
  rw [h1u]
  have hinner : RatQ.ofNat 2 * u * (r2 - r1) + (u * u + RatQ.ofNat 2 * u - 1) * r1 =
      RatQ.ofNat 2 * u * r2 + (u * u - 1) * r1 := by
    rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.add_mul, RatQ.one_mul, RatQ.sub_mul, RatQ.one_mul]
    simp only [RatQ.sub_eq_add_neg]
    have hperm : RatQ.ofNat 2 * u * r2 + -(RatQ.ofNat 2 * u * r1) +
        (u * u * r1 + RatQ.ofNat 2 * u * r1 + -r1) =
        RatQ.ofNat 2 * u * r2 + (u * u * r1 + -r1) +
        (RatQ.ofNat 2 * u * r1 + -(RatQ.ofNat 2 * u * r1)) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
  rw [hinner]
  rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add, RatQ.sub_mul, RatQ.one_mul, RatQ.mul_sub]
  have h2t : r1 * (RatQ.ofNat 2 * u * r2) = u * r1 * r2 + r2 * (u * r1) := by
    rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.mul_add]
    congr 1 <;> ac_rfl
  have hu2 : r1 * (u * u * r1) = u * r1 * (u * r1) := by ac_rfl
  rw [h2t, hu2]
  simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
  have hperm : u * r1 * (u * r1) + u * r1 * r2 + (r2 * (u * r1) + r2 * r2) + (-(r1 * r1) + -(r2 * r2)) =
      (u * r1 * r2 + r2 * (u * r1) + (u * r1 * (u * r1) + -(r1 * r1))) + (r2 * r2 + -(r2 * r2)) := by ac_rfl
  rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]

/-- Rational form of the 2 - sqrt(2) constant in the second regime:
    for ANY rational c in (0, 1) with (2 - c)^2 >= 2 (e.g. c = 1/2 or c = 41/70),
    if 0 < r1 <= r2 and r3^2 <= r1^2 + r2^2, then c * r1 <= r1 + r2 - r3. -/
theorem threeWave_box_b_sharp_const (c r1 r2 r3 : RatQ)
    (hc1 : c < 1) (hc_sq : RatQ.ofNat 2 ≤ (RatQ.ofNat 2 - c) * (RatQ.ofNat 2 - c))
    (h1 : 0 < r1) (h12 : r1 ≤ r2) (h3 : 0 < r3)
    (htri : r3 * r3 ≤ r1 * r1 + r2 * r2) :
    c * r1 ≤ r1 + r2 - r3 := by
  have h1mc : 0 < 1 - c := RatQ.sub_pos_iff.mpr hc1
  have hlhs_pos : 0 < (1 - c) * r1 + r2 := by
    have ha := RatQ.mul_pos h1mc h1
    have hb := RatQ.lt_of_lt_of_le h1 h12
    have := RatQ.add_lt_add ha hb
    rwa [RatQ.add_zero] at this
  have h2c : 1 + (1 - c) = RatQ.ofNat 2 - c := by
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_assoc]
  have hdiff_nn : 0 ≤ ((1 - c) * r1 + r2) * ((1 - c) * r1 + r2) - (r1 * r1 + r2 * r2) := by
    rw [box_b_sq_identity (1 - c) r1 r2, h2c]
    apply RatQ.mul_nonneg (RatQ.le_of_lt h1)
    have hA : 0 ≤ RatQ.ofNat 2 * (1 - c) * (r2 - r1) :=
      RatQ.mul_nonneg (RatQ.mul_nonneg (RatQ.le_of_lt (RatQ.ofNat_pos (by decide))) (RatQ.le_of_lt h1mc))
        (RatQ.sub_nonneg_iff.mpr h12)
    have hB : 0 ≤ ((RatQ.ofNat 2 - c) * (RatQ.ofNat 2 - c) - RatQ.ofNat 2) * r1 :=
      RatQ.mul_nonneg (RatQ.sub_nonneg_iff.mpr hc_sq) (RatQ.le_of_lt h1)
    have := RatQ.add_le_add hA hB
    rwa [RatQ.add_zero] at this
  have hsq_ge : r3 * r3 ≤ ((1 - c) * r1 + r2) * ((1 - c) * r1 + r2) :=
    RatQ.le_trans htri (RatQ.sub_nonneg_iff.mp hdiff_nn)
  have hle : r3 ≤ (1 - c) * r1 + r2 := by
    rcases RatQ.le_total r3 ((1 - c) * r1 + r2) with hok | hbad
    · exact hok
    · have hlt_or : ((1 - c) * r1 + r2) * ((1 - c) * r1 + r2) ≤ r3 * r3 :=
        RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hbad (RatQ.le_of_lt hlhs_pos))
                      (RatQ.mul_le_mul_of_nonneg_right hbad (RatQ.le_of_lt h3))
      have heq_sq := RatQ.le_antisymm hsq_ge hlt_or
      let rhs := (1 - c) * r1 + r2
      have hsq_diff : ∀ a b : RatQ, (a - b) * (a + b) = a * a - b * b := by
        intro a b
        rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm b a]
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
        have hperm : a * a + a * b + (-(a * b) + -(b * b)) =
            (a * a + -(b * b)) + (a * b + -(a * b)) := by ac_rfl
        rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
      have hzero : (r3 - rhs) * (r3 + rhs) = 0 := by
        rw [hsq_diff r3 rhs, heq_sq, RatQ.sub_self]
      have hsum_pos : 0 < r3 + rhs := by
        have := RatQ.add_lt_add h3 hlhs_pos; rwa [RatQ.add_zero] at this
      have hdiff0 : r3 - rhs = 0 := by
        have := congrArg (fun z => z * RatQ.inv (r3 + rhs)) hzero
        rw [RatQ.zero_mul, RatQ.mul_assoc, RatQ.mul_inv_cancel (RatQ.ne_of_gt hsum_pos), RatQ.mul_one] at this
        exact this
      have heq : r3 = rhs := by
        have := congrArg (fun z => z + rhs) hdiff0
        rwa [RatQ.zero_add, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at this
      rw [heq]
      exact RatQ.le_refl _
  have hrearr : (1 - c) * r1 + r2 = r1 + r2 - c * r1 := by
    rw [RatQ.sub_mul, RatQ.one_mul]; simp only [RatQ.sub_eq_add_neg]; ac_rfl
  rw [hrearr] at hle
  have hadd := RatQ.add_le_add_right hle (c * r1 - r3)
  have hL : r3 + (c * r1 - r3) = c * r1 := by
    rw [RatQ.sub_eq_add_neg]
    have hperm : r3 + (c * r1 + -r3) = c * r1 + (r3 + -r3) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
  have hR : (r1 + r2 - c * r1) + (c * r1 - r3) = r1 + r2 - r3 := by
    simp only [RatQ.sub_eq_add_neg]
    have hperm : r1 + r2 + -(c * r1) + (c * r1 + -r3) = r1 + r2 + -r3 + (c * r1 + -(c * r1)) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
  rwa [hL, hR] at hadd

/-- Sharpness witness for the constant-1 inequality c * min(r1, r2) <= r1 + r2 - r3 with c = 1.
    The inequality holds whenever r3 <= min(r1, r2) (threeWave_box_a_sharp). At r1 = r2 = 1
    (e.g. xi_1 = xi_2 = (1, 0), xi_3 = (2, 0), so r3^2 = |xi_3| = 2) we leave that regime, and:
      (1) for every r3 > 0 with r3^2 > 1: r3 > 1 = min(1, 1), and 1 * 1 <= 1 + 1 - r3 FAILS;
      (2) the boundary is exact: for every 0 < r3 <= 1 the inequality holds;
      (3) the true value r3 = sqrt(2) is bracketed rationally by 7/5 < sqrt(2) < 10/7,
          and the inequality already fails at both brackets.
    This is a statement about the displayed inequality only; it does not formalize or refute
    any external lemma. -/
theorem threeWave_const_one_sharpness_witness :
    (∀ r3 : RatQ, 0 < r3 → (1 : RatQ) < r3 * r3 →
        (1 : RatQ) < r3 ∧ ¬ ((1 : RatQ) * 1 ≤ (1 + 1) - r3)) ∧
    (∀ r3 : RatQ, 0 < r3 → r3 ≤ 1 → (1 : RatQ) * 1 ≤ (1 + 1) - r3) ∧
    ((RatQ.mk 7 5) * (RatQ.mk 7 5) < RatQ.ofNat 2 ∧ (1 + 1) - RatQ.mk 7 5 < 1 * 1) ∧
    (RatQ.ofNat 2 < (RatQ.mk 10 7) * (RatQ.mk 10 7) ∧ (1 + 1) - RatQ.mk 10 7 < 1 * 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r3 hr3 hsq
    have hgt : (1 : RatQ) < r3 := by
      rcases RatQ.le_total r3 1 with hle | hge
      · have h1 := RatQ.mul_le_mul_of_nonneg_left hle (RatQ.le_of_lt hr3)
        rw [RatQ.mul_one] at h1
        exact absurd hsq (RatQ.not_lt_of_le (RatQ.le_trans h1 hle))
      · rw [RatQ.lt_iff_le_and_ne]
        refine ⟨hge, fun heq => ?_⟩
        rw [← heq] at hsq
        exact RatQ.ne_of_lt hsq rfl
    refine ⟨hgt, ?_⟩
    intro hclaim
    rw [RatQ.mul_one] at hclaim
    have hle1 : r3 ≤ 1 := by
      have h := RatQ.add_le_add_right hclaim r3
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at h
      have h' := RatQ.add_le_add_left h (-1)
      rw [← RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.zero_add,
          ← RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.zero_add] at h'
      exact h'
    exact RatQ.not_lt_of_le hle1 hgt
  · intro r3 hr3 hle
    rw [RatQ.mul_one]
    exact (threeWave_box_a_sharp 1 1 r3 hr3 hle hle).1
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-! ### 4-Wave Resonance Curve and a Three-Coincident Obstruction -/

/-- Exact rational parameterization of the 1D nontrivial 4-wave resonance curve R_nt:
    for ALL gamma, delta > 0, both frequency resonance xi1 - xi2 + xi3 - xi4 = 0
    and dispersion resonance w1 - w2 + w3 - w4 = 0 hold identically in RatQ! -/
theorem fourWave_Rnt_exact (g d : RatQ) (hg : 0 < g) (hd : 0 < d) :
    let s := g + d
    let w1 := g
    let w2 := (g * d) / s
    let w3 := d
    let w4 := (g * g + g * d + d * d) / s
    let xi1 := g * g
    let xi2 := -((g * d) * (g * d)) / (s * s)
    let xi3 := d * d
    let xi4 := ((g * g + g * d + d * d) * (g * g + g * d + d * d)) / (s * s)
    (xi1 - xi2 + xi3 - xi4 = 0) ∧
    (w1 - w2 + w3 - w4 = 0) ∧
    (0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4) ∧
    (w1 * w1 = xi1 ∧ w2 * w2 = -xi2 ∧ w3 * w3 = xi3 ∧ w4 * w4 = xi4) := by
  intro s w1 w2 w3 w4 xi1 xi2 xi3 xi4
  have hs_pos : 0 < s := by
    have := RatQ.add_lt_add hg hd; rwa [RatQ.add_zero] at this
  have hs_ne : s ≠ 0 := RatQ.ne_of_gt hs_pos
  have hs2_pos : 0 < s * s := RatQ.mul_pos hs_pos hs_pos
  have hs2_ne : s * s ≠ 0 := RatQ.ne_of_gt hs2_pos
  have hnum_pos : 0 < g * g + g * d + d * d := by
    have h1 := RatQ.mul_pos hg hg
    have h2 := RatQ.mul_pos hg hd
    have h3 := RatQ.mul_pos hd hd
    have h12 : 0 < g * g + g * d := by have := RatQ.add_lt_add h1 h2; rwa [RatQ.add_zero] at this
    have := RatQ.add_lt_add h12 h3; rwa [RatQ.add_zero] at this
  have hw2_sq : w2 * w2 = ((g * d) * (g * d)) / (s * s) :=
    RatQ.div_mul_div (g * d) s (g * d) s hs_ne hs_ne
  have hw4_sq : w4 * w4 = ((g * g + g * d + d * d) * (g * g + g * d + d * d)) / (s * s) :=
    RatQ.div_mul_div _ s _ s hs_ne hs_ne
  have hw_eq : w1 - w2 + w3 - w4 = 0 := by
    have hs_eq : w1 + w3 = (s * s) / s := (RatQ.mul_div_cancel hs_ne).symm
    have hrearr : w1 - w2 + w3 - w4 = (w1 + w3) - (w2 + w4) := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
    rw [hrearr, hs_eq]
    change (s * s) / s - ((g * d) / s + (g * g + g * d + d * d) / s) = 0
    rw [RatQ.div_add_div_same, RatQ.div_sub_div_same]
    have hnum0 : s * s - (g * d + (g * g + g * d + d * d)) = 0 := by
      change (g + d) * (g + d) - (g * d + (g * g + g * d + d * d)) = 0
      have hss : (g + d) * (g + d) = g * d + (g * g + g * d + d * d) := by
        rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm d g]; ac_rfl
      rw [hss, RatQ.sub_self]
    rw [hnum0, RatQ.zero_div]
  have hxi_eq : xi1 - xi2 + xi3 - xi4 = 0 := by
    have hneg2 : -xi2 = ((g * d) * (g * d)) / (s * s) := by
      change -((-(g * d * (g * d))) * RatQ.inv (s * s)) = (g * d * (g * d)) * RatQ.inv (s * s)
      rw [RatQ.neg_mul, RatQ.neg_neg]
    have hrearr : xi1 - xi2 + xi3 - xi4 = (xi1 + xi3) + (-xi2) - xi4 := by
      simp only [RatQ.sub_eq_add_neg]; ac_rfl
    rw [hrearr, hneg2]
    have h13 : xi1 + xi3 = ((g * g + d * d) * (s * s)) / (s * s) :=
      (RatQ.mul_div_cancel hs2_ne).symm
    rw [h13]
    change ((g * g + d * d) * (s * s)) / (s * s) + ((g * d) * (g * d)) / (s * s) -
      ((g * g + g * d + d * d) * (g * g + g * d + d * d)) / (s * s) = 0
    rw [RatQ.div_add_div_same, RatQ.div_sub_div_same]
    have hnum_poly : ∀ A B : RatQ, A * (A + (B + B)) + B * B - (A + B) * (A + B) = 0 := by
      intro A B
      have heq : A * (A + (B + B)) + B * B = (A + B) * (A + B) := by
        rw [RatQ.mul_add, RatQ.mul_add, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm B A]
        ac_rfl
      rw [heq, RatQ.sub_self]
    have hs2_AB : s * s = (g * g + d * d) + (g * d + g * d) := by
      change (g + d) * (g + d) = (g * g + d * d) + (g * d + g * d)
      rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm d g]; ac_rfl
    have hmid_AB : g * g + g * d + d * d = (g * g + d * d) + g * d := by ac_rfl
    rw [hs2_AB, hmid_AB, hnum_poly (g * g + d * d) (g * d), RatQ.zero_div]
  refine ⟨hxi_eq, hw_eq, ⟨hg, RatQ.div_pos (RatQ.mul_pos hg hd) hs_pos, hd, RatQ.div_pos hnum_pos hs_pos⟩,
    ⟨rfl, ?_, rfl, hw4_sq⟩⟩
  rw [hw2_sq]
  change (g * d * (g * d)) * RatQ.inv (s * s) = -((-(g * d * (g * d))) * RatQ.inv (s * s))
  rw [RatQ.neg_mul, RatQ.neg_neg]

/-- Elementary algebraic obstruction used for three coincident frequencies r = r = r:
    for every r > 0, 3 r^2 != (3 r)^2 (because 3 != 9) and r != -r.
    This is only the scalar kernel of the obstruction; no resonance analysis is formalized. -/
theorem fourWave_three_coincident_obstruction (r : RatQ) (hr : 0 < r) :
    RatQ.ofNat 3 * (r * r) ≠ (RatQ.ofNat 3 * r) * (RatQ.ofNat 3 * r) ∧ r ≠ -r := by
  constructor
  · intro heq
    have hr2_pos : 0 < r * r := RatQ.mul_pos hr hr
    have hrhs : (RatQ.ofNat 3 * r) * (RatQ.ofNat 3 * r) = RatQ.ofNat 9 * (r * r) := by
      have h9 : RatQ.ofNat 3 * RatQ.ofNat 3 = RatQ.ofNat 9 := by decide
      calc (RatQ.ofNat 3 * r) * (RatQ.ofNat 3 * r)
          = (RatQ.ofNat 3 * RatQ.ofNat 3) * (r * r) := by ac_rfl
        _ = RatQ.ofNat 9 * (r * r) := by rw [h9]
    rw [hrhs] at heq
    have hlt : RatQ.ofNat 3 * (r * r) < RatQ.ofNat 9 * (r * r) :=
      RatQ.mul_lt_mul_of_pos_right (by decide : RatQ.ofNat 3 < RatQ.ofNat 9) hr2_pos
    exact RatQ.ne_of_lt hlt heq
  · intro heq
    have hneg : -r < 0 := by
      have := RatQ.add_lt_add_right hr (-r)
      rwa [RatQ.zero_add, RatQ.add_neg_cancel] at this
    exact RatQ.ne_of_gt (RatQ.lt_trans hneg hr) heq

/-! ### Curved-Bottom Symbol Algebra: (V, B) Schur Inverse, l and m, Null Vanishing, Cubic Forms -/

/-- Exact Gaussian rationals Q(i) = RatQ x RatQ for principal symbol algebra. -/
abbrev GaussQ := RatQ × RatQ

def gadd (a b : GaussQ) : GaussQ := (a.1 + b.1, a.2 + b.2)
def gsub (a b : GaussQ) : GaussQ := (a.1 - b.1, a.2 - b.2)
def gmul (a b : GaussQ) : GaussQ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gconj (a : GaussQ) : GaussQ := (a.1, -a.2)
def gnormSq (a : GaussQ) : RatQ := a.1 * a.1 + a.2 * a.2

/-- Exact all-dimension block inverse of the (d+1)x(d+1) skew-bordered (V, B) Schur system:
      V + B * p = gradPsi,   B - V . p = Gpsi
    with Schur determinant Delta = 1 + |p|^2 > 0. -/
theorem vb_schur_inverse_exact (d : Nat) (p gradPsi : Nat → RatQ) (Gpsi : RatQ) :
    let delta := 1 + normSqQ d p
    let B := (Gpsi + dotQ d p gradPsi) / delta
    let V := fun i => (delta * gradPsi i - (Gpsi + dotQ d p gradPsi) * p i) / delta
    (∀ i, V i + B * p i = gradPsi i) ∧ (B - dotQ d V p = Gpsi) := by
  intro delta B V
  have hd_pos : 0 < delta := one_add_normSqQ_pos d p
  have hd_ne : delta ≠ 0 := RatQ.ne_of_gt hd_pos
  constructor
  · intro i
    change (delta * gradPsi i - (Gpsi + dotQ d p gradPsi) * p i) / delta +
      ((Gpsi + dotQ d p gradPsi) / delta) * p i = gradPsi i
    rw [RatQ.div_mul_eq_mul_div, RatQ.div_add_div_same]
    rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
    rw [RatQ.mul_comm delta (gradPsi i), RatQ.mul_div_cancel hd_ne]
  · have hVdot : dotQ d V p =
        (delta * dotQ d p gradPsi - (Gpsi + dotQ d p gradPsi) * normSqQ d p) / delta := by
      unfold dotQ
      have hterm : ∀ i, V i * p i =
          (delta * (p i * gradPsi i) - (Gpsi + dotQ d p gradPsi) * (p i * p i)) * RatQ.inv delta := by
        intro i
        change ((delta * gradPsi i - (Gpsi + dotQ d p gradPsi) * p i) * RatQ.inv delta) * p i = _
        rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv delta) (p i), ← RatQ.mul_assoc]
        congr 1
        rw [RatQ.sub_mul]
        congr 1 <;> ac_rfl
      rw [RatQ.sumNat_congr (fun i _ => hterm i), RatQ.sumNat_mul_right]
      change RatQ.sumNat d (fun i => delta * (p i * gradPsi i) +
        (-((Gpsi + dotQ d p gradPsi) * (p i * p i)))) / delta = _
      rw [RatQ.sumNat_add, RatQ.sumNat_mul_left]
      have hneg : RatQ.sumNat d (fun i => -((Gpsi + dotQ d p gradPsi) * (p i * p i))) =
          -((Gpsi + dotQ d p gradPsi) * normSqQ d p) := by
        have h1 : ∀ (n : Nat) (f : Nat → RatQ), RatQ.sumNat n (fun k => -(f k)) = -(RatQ.sumNat n f) := by
          intro n f
          induction n with
          | zero => exact RatQ.neg_zero.symm
          | succ k ih => rw [RatQ.sumNat_succ, RatQ.sumNat_succ, ih, RatQ.neg_add]
        rw [h1, RatQ.sumNat_mul_left]
        rfl
      rw [hneg]
      rfl
    rw [hVdot]
    change (Gpsi + dotQ d p gradPsi) / delta -
      (delta * dotQ d p gradPsi - (Gpsi + dotQ d p gradPsi) * normSqQ d p) / delta = Gpsi
    rw [RatQ.div_sub_div_same]
    have hnum : (Gpsi + dotQ d p gradPsi) -
        (delta * dotQ d p gradPsi - (Gpsi + dotQ d p gradPsi) * normSqQ d p) = Gpsi * delta := by
      change (Gpsi + dotQ d p gradPsi) -
        ((1 + normSqQ d p) * dotQ d p gradPsi - (Gpsi + dotQ d p gradPsi) * normSqQ d p) =
        Gpsi * (1 + normSqQ d p)
      rw [RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.mul_add, RatQ.mul_one]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      rw [RatQ.mul_comm (normSqQ d p) (dotQ d p gradPsi)]
      have hperm : Gpsi + dotQ d p gradPsi +
          (-dotQ d p gradPsi + -(dotQ d p gradPsi * normSqQ d p) +
            (Gpsi * normSqQ d p + dotQ d p gradPsi * normSqQ d p)) =
          (Gpsi + Gpsi * normSqQ d p) +
          (dotQ d p gradPsi + -dotQ d p gradPsi) +
          (dotQ d p gradPsi * normSqQ d p + -(dotQ d p gradPsi * normSqQ d p)) := by ac_rfl
      rw [hperm, RatQ.add_neg_cancel, RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_zero]
    rw [hnum, RatQ.mul_div_cancel hd_ne]

/-- Cleared symbol (1 + |p|^2) * l(xi) = g(xi) + i (p . xi) in GaussQ. -/
def clearedL (d : Nat) (p xi : Nat → RatQ) (gXi : RatQ) : GaussQ :=
  (gXi, dotQ d p xi)

/-- Real part of the cleared vector symbol (1 + |p|^2) * m(xi): the vector -g(xi) p. -/
def clearedMRe (p : Nat → RatQ) (gXi : RatQ) : Nat → RatQ :=
  vecScaleQ (-gXi) p

/-- Imaginary part of the cleared vector symbol (1 + |p|^2) * m(xi):
    the vector (1 + |p|^2) xi - (p . xi) p. -/
def clearedMIm (d : Nat) (p xi : Nat → RatQ) : Nat → RatQ :=
  vecSubQ (vecScaleQ (1 + normSqQ d p) xi) (vecScaleQ (dotQ d p xi) p)

/-- The pairing g(K) l(v) + i K . m(v), cleared by (1 + |p|^2), computed from clearedL,
    clearedMRe and clearedMIm:
      g(K) (g(v) + i p.v) + i (K.Mre + i K.Mim)
        = (g(K) g(v) - K.Mim) + i (g(K) p.v + K.Mre). -/
def clearedLvsM (d : Nat) (p K v : Nat → RatQ) (gK gv : RatQ) : GaussQ :=
  (gK * (clearedL d p v gv).1 - dotQ d K (clearedMIm d p v),
   gK * (clearedL d p v gv).2 + dotQ d K (clearedMRe p gv))

/-- Expanded cleared bilinear pairing (1 + |p|^2) * (g(K) l(v) + i K . m(v)) in GaussQ. -/
def clearedBilinear (d : Nat) (p K v : Nat → RatQ) (gK gv : RatQ) : GaussQ :=
  (gK * gv - (1 + normSqQ d p) * dotQ d K v + dotQ d p K * dotQ d p v,
   gK * dotQ d p v - gv * dotQ d p K)

/-- The pairing built from the symbols l, m equals its expanded form, for all K, v. -/
theorem clearedLvsM_eq_bilinear (d : Nat) (p K v : Nat → RatQ) (gK gv : RatQ) :
    clearedLvsM d p K v gK gv = clearedBilinear d p K v gK gv := by
  unfold clearedLvsM clearedBilinear clearedL clearedMIm clearedMRe
  have hIm : dotQ d K (vecSubQ (vecScaleQ (1 + normSqQ d p) v) (vecScaleQ (dotQ d p v) p)) =
      (1 + normSqQ d p) * dotQ d K v - dotQ d p K * dotQ d p v := by
    rw [dotQ_sub_right, dotQ_scale_right, dotQ_scale_right, dotQ_comm d K p, RatQ.mul_comm (dotQ d p v)]
  have hRe : dotQ d K (vecScaleQ (-gv) p) = -(gv * dotQ d p K) := by
    rw [dotQ_scale_right, dotQ_comm d K p, RatQ.neg_mul]
  rw [hIm, hRe]
  refine Prod.ext ?_ ?_
  · show gK * gv - ((1 + normSqQ d p) * dotQ d K v - dotQ d p K * dotQ d p v) =
      gK * gv - (1 + normSqQ d p) * dotQ d K v + dotQ d p K * dotQ d p v
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_assoc]
  · show gK * dotQ d p v + -(gv * dotQ d p K) = gK * dotQ d p v - gv * dotQ d p K
    rfl

/-- Curved LvsM identity (1 + |p|^2)(g l + i xi . m) = 0 at K = v = xi, computed from the
    symbols l, m through dotQ / vecSubQ / vecScaleQ, together with the angle-independent
    modulus |(1 + |p|^2) l(xi)|^2 = (1 + |p|^2) |xi|^2. Requires only the dispersion relation
    g(xi)^2 = (1 + |p|^2)|xi|^2 - (p . xi)^2. -/
theorem curved_LvsM_and_l_modulus (d : Nat) (p xi : Nat → RatQ) (gXi : RatQ)
    (hg : gXi * gXi = (1 + normSqQ d p) * normSqQ d xi - dotQ d p xi * dotQ d p xi) :
    clearedLvsM d p xi xi gXi gXi = (0, 0) ∧
    gnormSq (clearedL d p xi gXi) = (1 + normSqQ d p) * normSqQ d xi := by
  constructor
  · unfold clearedLvsM clearedL clearedMIm clearedMRe
    refine Prod.ext ?_ ?_
    · show gXi * gXi - dotQ d xi (vecSubQ (vecScaleQ (1 + normSqQ d p) xi)
          (vecScaleQ (dotQ d p xi) p)) = 0
      rw [dotQ_sub_right, dotQ_scale_right, dotQ_scale_right, dotQ_comm d xi p]
      show gXi * gXi - ((1 + normSqQ d p) * normSqQ d xi - dotQ d p xi * dotQ d p xi) = 0
      rw [hg, RatQ.sub_self]
    · show gXi * dotQ d p xi + dotQ d xi (vecScaleQ (-gXi) p) = 0
      rw [dotQ_scale_right, dotQ_comm d xi p, RatQ.neg_mul, RatQ.add_neg_cancel]
  · unfold gnormSq clearedL
    change gXi * gXi + dotQ d p xi * dotQ d p xi = (1 + normSqQ d p) * normSqQ d xi
    rw [hg, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]

private theorem dotQ_zero_vec (d : Nat) (u z : Nat → RatQ) (hz : ∀ i, z i = 0) :
    dotQ d u z = 0 := by
  unfold dotQ
  rw [RatQ.sumNat_congr (fun i _ => by rw [hz i, RatQ.mul_zero]), RatQ.sumNat_const, RatQ.mul_zero]

private theorem eq_zero_of_mul_self_eq_zero {x : RatQ} (h : x * x = 0) : x = 0 := by
  match (inferInstance : Decidable (x = 0)) with
  | isTrue heq => exact heq
  | isFalse hne => exact absurd h (RatQ.ne_of_gt (RatQ.sq_pos hne))

/-- Simple null vanishing at zero output frequency: for the output wavevector
    K = xi + (-xi) of the pair (xi, -xi), any symbol value gK obeying the dispersion relation
    at K is forced to be 0, and the cleared pairing B_p(K, v) vanishes for every input v, gv. -/
theorem n2_simple_null_vanishing (d : Nat) (p xi v : Nat → RatQ) (gK gv : RatQ)
    (hgK : gK * gK = (1 + normSqQ d p) * normSqQ d (vecAddQ xi (vecNegQ xi)) -
        dotQ d p (vecAddQ xi (vecNegQ xi)) * dotQ d p (vecAddQ xi (vecNegQ xi))) :
    gK = 0 ∧ clearedBilinear d p (vecAddQ xi (vecNegQ xi)) v gK gv = (0, 0) := by
  have hK : ∀ i, vecAddQ xi (vecNegQ xi) i = 0 := fun i => RatQ.add_neg_cancel (xi i)
  have hpK : dotQ d p (vecAddQ xi (vecNegQ xi)) = 0 := dotQ_zero_vec d p _ hK
  have hKK : normSqQ d (vecAddQ xi (vecNegQ xi)) = 0 := dotQ_zero_vec d _ _ hK
  have hKv : dotQ d (vecAddQ xi (vecNegQ xi)) v = 0 := by
    rw [dotQ_comm]; exact dotQ_zero_vec d v _ hK
  have hg0 : gK = 0 := by
    apply eq_zero_of_mul_self_eq_zero
    rw [hgK, hKK, hpK, RatQ.mul_zero, RatQ.mul_zero, RatQ.sub_self]
  refine ⟨hg0, ?_⟩
  unfold clearedBilinear
  rw [hg0, hKv, hpK]
  refine Prod.ext ?_ ?_
  · show 0 * gv - (1 + normSqQ d p) * 0 + 0 * dotQ d p v = 0
    rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.zero_mul, RatQ.sub_self, RatQ.add_zero]
  · show 0 * dotQ d p v - gv * 0 = 0
    rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.sub_self]

/-- Cleared cubic Form 1 (symmetrized in k1, k2, with the common factor l(k3)/2 removed):
    B_p(K, k1+k3) + B_p(K, k2+k3) - B_p(K, k3). -/
def clearedN3Form1 (d : Nat) (p k1 k2 k3 : Nat → RatQ) (gK g13 g23 g3 : RatQ) : GaussQ :=
  let K := vecAddQ (vecAddQ k1 k2) k3
  gsub (gadd (clearedBilinear d p K (vecAddQ k1 k3) gK g13)
             (clearedBilinear d p K (vecAddQ k2 k3) gK g23))
       (clearedBilinear d p K k3 gK g3)

/-- Cleared cubic Form 2 (symmetrized in k1, k2, with the common factor l(k3)/2 removed):
    conj(clearedL(K)) * (g(k1+k3) + g(k2+k3) - g(k3) - g(K)). -/
def clearedN3Form2 (d : Nat) (p k1 k2 k3 : Nat → RatQ) (gK g13 g23 g3 : RatQ) : GaussQ :=
  let K := vecAddQ (vecAddQ k1 k2) k3
  let s := g13 + g23 - g3 - gK
  gmul (gconj (clearedL d p K gK)) (s, 0)

/-- Algebraic equality of the two cleared cubic forms, valid in every dimension d for all
    slopes p, wavevectors k1, k2, k3 and arbitrary scalar symbols g13, g23, g3, using only
    the dispersion identity gK^2 = (1+|p|^2)|K|^2 - (p . K)^2 at K = k1 + k2 + k3. -/
theorem n3_eta_two_form_equivalence (d : Nat) (p k1 k2 k3 : Nat → RatQ)
    (gK g13 g23 g3 : RatQ)
    (hgK : let K := vecAddQ (vecAddQ k1 k2) k3
           gK * gK = (1 + normSqQ d p) * normSqQ d K - dotQ d p K * dotQ d p K) :
    clearedN3Form1 d p k1 k2 k3 gK g13 g23 g3 =
      clearedN3Form2 d p k1 k2 k3 gK g13 g23 g3 := by
  let K := vecAddQ (vecAddQ k1 k2) k3
  have hv_dot_K : dotQ d K (vecAddQ k1 k3) + dotQ d K (vecAddQ k2 k3) - dotQ d K k3 = normSqQ d K := by
    rw [dotQ_add_right, dotQ_add_right]
    have hK : normSqQ d K = dotQ d K k1 + dotQ d K k2 + dotQ d K k3 := by
      unfold normSqQ
      change dotQ d K (vecAddQ (vecAddQ k1 k2) k3) = _
      rw [dotQ_add_right, dotQ_add_right]
    rw [hK, RatQ.sub_eq_add_neg]
    have hperm : dotQ d K k1 + dotQ d K k3 + (dotQ d K k2 + dotQ d K k3) + -dotQ d K k3 =
        (dotQ d K k1 + dotQ d K k2 + dotQ d K k3) + (dotQ d K k3 + -dotQ d K k3) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
  have hv_dot_p : dotQ d p (vecAddQ k1 k3) + dotQ d p (vecAddQ k2 k3) - dotQ d p k3 = dotQ d p K := by
    rw [dotQ_add_right, dotQ_add_right]
    have hK : dotQ d p K = dotQ d p k1 + dotQ d p k2 + dotQ d p k3 := by
      change dotQ d p (vecAddQ (vecAddQ k1 k2) k3) = _
      rw [dotQ_add_right, dotQ_add_right]
    rw [hK, RatQ.sub_eq_add_neg]
    have hperm : dotQ d p k1 + dotQ d p k3 + (dotQ d p k2 + dotQ d p k3) + -dotQ d p k3 =
        (dotQ d p k1 + dotQ d p k2 + dotQ d p k3) + (dotQ d p k3 + -dotQ d p k3) := by ac_rfl
    rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]
  unfold clearedN3Form1 clearedN3Form2 clearedBilinear clearedL gadd gsub gmul gconj
  refine Prod.ext ?_ ?_
  · change (gK * g13 - (1 + normSqQ d p) * dotQ d K (vecAddQ k1 k3) + dotQ d p K * dotQ d p (vecAddQ k1 k3)) +
           (gK * g23 - (1 + normSqQ d p) * dotQ d K (vecAddQ k2 k3) + dotQ d p K * dotQ d p (vecAddQ k2 k3)) -
           (gK * g3 - (1 + normSqQ d p) * dotQ d K k3 + dotQ d p K * dotQ d p k3) =
           gK * (g13 + g23 - g3 - gK) - (-dotQ d p K) * 0
    rw [RatQ.mul_zero, RatQ.sub_eq_add_neg _ 0, RatQ.neg_zero, RatQ.add_zero]
    have hregroup : ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 : RatQ,
        (a1 - b1 + c1) + (a2 - b2 + c2) - (a3 - b3 + c3) =
        (a1 + a2 - a3) - (b1 + b2 - b3) + (c1 + c2 - c3) := by
      intro a1 b1 c1 a2 b2 c2 a3 b3 c3
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      ac_rfl
    rw [hregroup]
    have hA : gK * g13 + gK * g23 - gK * g3 = gK * (g13 + g23 - g3) := by
      rw [RatQ.mul_sub, RatQ.mul_add]
    have hB : (1 + normSqQ d p) * dotQ d K (vecAddQ k1 k3) +
        (1 + normSqQ d p) * dotQ d K (vecAddQ k2 k3) - (1 + normSqQ d p) * dotQ d K k3 =
        (1 + normSqQ d p) * normSqQ d K := by
      rw [← RatQ.mul_add, ← RatQ.mul_sub, hv_dot_K]
    have hC : dotQ d p K * dotQ d p (vecAddQ k1 k3) +
        dotQ d p K * dotQ d p (vecAddQ k2 k3) - dotQ d p K * dotQ d p k3 =
        dotQ d p K * dotQ d p K := by
      rw [← RatQ.mul_add, ← RatQ.mul_sub, hv_dot_p]
    rw [hA, hB, hC]
    have hcomb : gK * (g13 + g23 - g3) - (1 + normSqQ d p) * normSqQ d K + dotQ d p K * dotQ d p K =
        gK * (g13 + g23 - g3) - ((1 + normSqQ d p) * normSqQ d K - dotQ d p K * dotQ d p K) := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
    rw [hcomb, ← hgK, ← RatQ.mul_sub]
  · change (gK * dotQ d p (vecAddQ k1 k3) - g13 * dotQ d p K) +
           (gK * dotQ d p (vecAddQ k2 k3) - g23 * dotQ d p K) -
           (gK * dotQ d p k3 - g3 * dotQ d p K) =
           gK * 0 + (-dotQ d p K) * (g13 + g23 - g3 - gK)
    rw [RatQ.mul_zero, RatQ.zero_add]
    have hregroup2 : ∀ a1 b1 a2 b2 a3 b3 : RatQ,
        (a1 - b1) + (a2 - b2) - (a3 - b3) = (a1 + a2 - a3) - (b1 + b2 - b3) := by
      intro a1 b1 a2 b2 a3 b3
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
    rw [hregroup2]
    have hA : gK * dotQ d p (vecAddQ k1 k3) + gK * dotQ d p (vecAddQ k2 k3) - gK * dotQ d p k3 =
        gK * dotQ d p K := by
      rw [← RatQ.mul_add, ← RatQ.mul_sub, hv_dot_p]
    have hB : g13 * dotQ d p K + g23 * dotQ d p K - g3 * dotQ d p K =
        (g13 + g23 - g3) * dotQ d p K := by
      rw [RatQ.sub_mul, RatQ.add_mul]
    rw [hA, hB, ← RatQ.sub_mul, RatQ.mul_comm (-dotQ d p K), RatQ.mul_neg, ← RatQ.neg_mul]
    congr 1
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl

/-! ### Formal Dirichlet-to-Neumann Symbols G_1, G_2 as Algebraic Expressions -/

/-- First-order symbol expression G_1(zeta, xi) = -|zeta||xi| + zeta . xi, where the norms
    |zeta|, |xi| are passed as free rational parameters normZeta, normXi. -/
def g1Sym (d : Nat) (zeta xi : Nat → RatQ) (normZeta normXi : RatQ) : RatQ :=
  -(normZeta * normXi) + dotQ d zeta xi

/-- Symmetry of the G_1 expression under swapping (zeta, |zeta|) with (xi, |xi|).
    The norm arguments are unconstrained, so this is an algebraic kernel identity
    (commutativity of the product and of the dot product), not a statement about a
    constrained norm or an operator adjoint. -/
theorem g1Sym_self_adjoint (d : Nat) (zeta xi : Nat → RatQ) (normZeta normXi : RatQ) :
    g1Sym d zeta xi normZeta normXi = g1Sym d xi zeta normXi normZeta := by
  unfold g1Sym
  rw [RatQ.mul_comm normZeta normXi, dotQ_comm]

/-- Gauge vanishing of the G_1 expression on the diagonal, given |xi|^2 = xi . xi. -/
theorem g1Sym_vertical_shift_zero (d : Nat) (xi : Nat → RatQ) (normXi : RatQ)
    (hnorm : normXi * normXi = normSqQ d xi) :
    g1Sym d xi xi normXi normXi = 0 := by
  unfold g1Sym
  change -(normXi * normXi) + normSqQ d xi = 0
  rw [hnorm, RatQ.neg_add_cancel]

/-- Symmetrized second-order expression in the recursive shape G_2 = -G_1 U_1 - G_0 U_2 + R_2
    at zeta = xi + q1 + q2. This expression is taken as a definition; its derivation from the
    Dirichlet-to-Neumann expansion is not formalized here. -/
def g2SymRec (d : Nat) (q1 q2 xi : Nat → RatQ) (normZeta norm1 norm2 normXi : RatQ) : RatQ :=
  let zeta := vecAddQ (vecAddQ xi q1) q2
  let half := RatQ.mk 1 2
  (-(half * (g1Sym d zeta (vecAddQ xi q2) normZeta norm2 * normXi +
             g1Sym d zeta (vecAddQ xi q1) normZeta norm1 * normXi)) -
    half * (normZeta * (normXi * normXi))) +
    half * (dotQ d zeta xi * normXi)

/-- Closed-form second-order expression (norms are free rational parameters):
    G_2 = (1/2)|zeta|(|xi+q1| + |xi+q2|)|xi| - (1/2)(|zeta||xi|^2 + |zeta|^2|xi|). -/
def g2SymClosed (normZeta norm1 norm2 normXi : RatQ) : RatQ :=
  let half := RatQ.mk 1 2
  half * (normZeta * (norm1 + norm2) * normXi) -
    half * (normZeta * (normXi * normXi) + (normZeta * normZeta) * normXi)

/-- Algebraic equality of the recursive-shape and closed-form G_2 expressions in every
    dimension d, using only |zeta|^2 = zeta . zeta at zeta = xi + q1 + q2. -/
theorem g2SymRec_eq_closed (d : Nat) (q1 q2 xi : Nat → RatQ)
    (normZeta norm1 norm2 normXi : RatQ)
    (hnormZ : normZeta * normZeta = normSqQ d (vecAddQ (vecAddQ xi q1) q2)) :
    g2SymRec d q1 q2 xi normZeta norm1 norm2 normXi =
      g2SymClosed normZeta norm1 norm2 normXi := by
  let zeta := vecAddQ (vecAddQ xi q1) q2
  have hdot_sum : dotQ d zeta (vecAddQ xi q2) + dotQ d zeta (vecAddQ xi q1) =
      dotQ d zeta xi + normSqQ d zeta := by
    rw [dotQ_add_right, dotQ_add_right]
    have hzeta : normSqQ d zeta = dotQ d zeta xi + dotQ d zeta q1 + dotQ d zeta q2 := by
      unfold normSqQ
      change dotQ d zeta (vecAddQ (vecAddQ xi q1) q2) = _
      rw [dotQ_add_right, dotQ_add_right]
    rw [hzeta]; ac_rfl
  unfold g2SymRec g2SymClosed g1Sym
  let half := RatQ.mk 1 2
  change -(half * ((-(normZeta * norm2) + dotQ d zeta (vecAddQ xi q2)) * normXi +
                   (-(normZeta * norm1) + dotQ d zeta (vecAddQ xi q1)) * normXi)) -
         half * (normZeta * (normXi * normXi)) +
         half * (dotQ d zeta xi * normXi) =
         half * (normZeta * (norm1 + norm2) * normXi) -
         half * (normZeta * (normXi * normXi) + normZeta * normZeta * normXi)
  rw [← RatQ.add_mul]
  have hinner : -(normZeta * norm2) + dotQ d zeta (vecAddQ xi q2) +
      (-(normZeta * norm1) + dotQ d zeta (vecAddQ xi q1)) =
      -(normZeta * (norm1 + norm2)) + (dotQ d zeta xi + normZeta * normZeta) := by
    have hperm : -(normZeta * norm2) + dotQ d zeta (vecAddQ xi q2) +
        (-(normZeta * norm1) + dotQ d zeta (vecAddQ xi q1)) =
        (-(normZeta * norm1) + -(normZeta * norm2)) +
        (dotQ d zeta (vecAddQ xi q2) + dotQ d zeta (vecAddQ xi q1)) := by ac_rfl
    rw [hperm, hdot_sum, ← hnormZ, ← RatQ.neg_add, ← RatQ.mul_add]
  rw [hinner, RatQ.add_mul, RatQ.neg_mul, RatQ.mul_add, RatQ.mul_neg, RatQ.neg_add, RatQ.neg_neg]
  rw [RatQ.add_mul (dotQ d zeta xi) (normZeta * normZeta) normXi, RatQ.mul_add half, RatQ.neg_add]
  simp only [RatQ.sub_eq_add_neg, RatQ.mul_add half, RatQ.neg_add]
  have hperm : half * (normZeta * (norm1 + norm2) * normXi) +
      (-(half * (dotQ d zeta xi * normXi)) + -(half * (normZeta * normZeta * normXi))) +
      -(half * (normZeta * (normXi * normXi))) + half * (dotQ d zeta xi * normXi) =
      (half * (normZeta * (norm1 + norm2) * normXi) +
        (-(half * (normZeta * (normXi * normXi))) + -(half * (normZeta * normZeta * normXi)))) +
      (half * (dotQ d zeta xi * normXi) + -(half * (dotQ d zeta xi * normXi))) := by ac_rfl
  rw [hperm, RatQ.add_neg_cancel, RatQ.add_zero]

/-- Algebraic symmetry of the closed-form G_2 expression under (|zeta|, |xi+q1|, |xi+q2|, |xi|)
    -> (|xi|, |xi+q2|, |xi+q1|, |zeta|), and its vanishing when all four norm parameters are
    equal. The norm parameters are unconstrained, so this is a polynomial identity, not a
    statement about a constrained norm or an operator adjoint. -/
theorem g2SymClosed_self_adjoint_and_gauge (normZeta norm1 norm2 normXi : RatQ) :
    g2SymClosed normZeta norm1 norm2 normXi = g2SymClosed normXi norm2 norm1 normZeta ∧
    g2SymClosed normXi normXi normXi normXi = 0 := by
  constructor
  · unfold g2SymClosed
    have h1 : normZeta * (norm1 + norm2) * normXi = normXi * (norm2 + norm1) * normZeta := by
      rw [RatQ.add_comm norm1 norm2]; ac_rfl
    have h2 : normZeta * (normXi * normXi) + normZeta * normZeta * normXi =
        normXi * (normZeta * normZeta) + normXi * normXi * normZeta := by
      have ha : normZeta * (normXi * normXi) = normXi * normXi * normZeta := by ac_rfl
      have hb : normZeta * normZeta * normXi = normXi * (normZeta * normZeta) := by ac_rfl
      rw [ha, hb, RatQ.add_comm]
    rw [h1, h2]
  · unfold g2SymClosed
    have hsame : normXi * (normXi + normXi) * normXi =
        normXi * (normXi * normXi) + normXi * normXi * normXi := by
      rw [RatQ.mul_add, RatQ.add_mul]
      congr 1
      · ac_rfl
    rw [hsame, RatQ.sub_self]

/-! ### 2-Jet Polarization and the Inertia of the Cleared Dispersion Hessian over Z -/

def sumNatZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNatZ n f + f n

theorem sumNatZ_zero (f : Nat → Int) : sumNatZ 0 f = 0 := rfl
theorem sumNatZ_succ (n : Nat) (f : Nat → Int) : sumNatZ (n + 1) f = sumNatZ n f + f n := rfl

def dotZ (d : Nat) (u v : Nat → Int) : Int :=
  sumNatZ d (fun i => u i * v i)

def normSqZ (d : Nat) (u : Nat → Int) : Int := dotZ d u u

def vecAddZ (u v : Nat → Int) : Nat → Int := fun i => u i + v i

def bilFormZ (d : Nat) (H : Nat → Nat → Int) (u v : Nat → Int) : Int :=
  sumNatZ d (fun i => sumNatZ d (fun j => u i * (H i j * v j)))

def quadZ (d : Nat) (H : Nat → Nat → Int) (c : Nat → Int) (k0 : Int) (x : Nat → Int) : Int :=
  bilFormZ d H x x + dotZ d c x + k0

def delta4Z (f : (Nat → Int) → Int) (x1 x2 x3 x4 : Nat → Int) : Int :=
  f x1 - f x2 + f x3 - f x4

private theorem sumNatZ_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    sumNatZ n f = sumNatZ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNatZ_succ, sumNatZ_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private theorem sumNatZ_add (n : Nat) (f g : Nat → Int) :
    sumNatZ n (fun k => f k + g k) = sumNatZ n f + sumNatZ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNatZ_succ, sumNatZ_succ, sumNatZ_succ, ih]
    omega

private theorem sumNatZ_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumNatZ m (fun i => sumNatZ n (fun j => f i j)) =
      sumNatZ n (fun j => sumNatZ m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumNatZ_zero]
    induction n with
    | zero => rfl
    | succ k ihk => rw [sumNatZ_succ, ← ihk, sumNatZ_zero]; omega
  | succ p ihp =>
    rw [sumNatZ_succ, ihp, ← sumNatZ_add]
    exact sumNatZ_congr (fun j _ => (sumNatZ_succ p (fun i => f i j)).symm)

private theorem dotZ_add_right (d : Nat) (c u v : Nat → Int) :
    dotZ d c (vecAddZ u v) = dotZ d c u + dotZ d c v := by
  unfold dotZ vecAddZ
  rw [← sumNatZ_add]
  exact sumNatZ_congr (fun i _ => Int.mul_add (c i) (u i) (v i))

private theorem bilFormZ_add_left (d : Nat) (H : Nat → Nat → Int) (u1 u2 v : Nat → Int) :
    bilFormZ d H (vecAddZ u1 u2) v = bilFormZ d H u1 v + bilFormZ d H u2 v := by
  unfold bilFormZ vecAddZ
  rw [← sumNatZ_add]
  apply sumNatZ_congr
  intro i _
  rw [← sumNatZ_add]
  exact sumNatZ_congr (fun j _ => Int.add_mul (u1 i) (u2 i) (H i j * v j))

private theorem bilFormZ_add_right (d : Nat) (H : Nat → Nat → Int) (u v1 v2 : Nat → Int) :
    bilFormZ d H u (vecAddZ v1 v2) = bilFormZ d H u v1 + bilFormZ d H u v2 := by
  unfold bilFormZ vecAddZ
  rw [← sumNatZ_add]
  apply sumNatZ_congr
  intro i _
  rw [← sumNatZ_add]
  exact sumNatZ_congr (fun j _ => by rw [Int.mul_add, Int.mul_add])

private theorem bilFormZ_symm (d : Nat) (H : Nat → Nat → Int)
    (hH : ∀ i j, H i j = H j i) (u v : Nat → Int) :
    bilFormZ d H u v = bilFormZ d H v u := by
  unfold bilFormZ
  rw [sumNatZ_swap d d]
  apply sumNatZ_congr
  intro j _
  apply sumNatZ_congr
  intro i _
  rw [hH i j]
  simp only [Int.mul_comm, Int.mul_left_comm]

/-- Exact all-dimension 2-jet double-null polarization identity over Z:
    for ANY symmetric H and affine part (c, k0),
    Delta^4 Q(xi + a, xi, xi + b, xi + a + b) = -2 * (a^T H b) identically! -/
theorem double_null_2jet_polarization (d : Nat) (H : Nat → Nat → Int)
    (hH : ∀ i j, H i j = H j i) (c : Nat → Int) (k0 : Int)
    (xi a b : Nat → Int) :
    delta4Z (quadZ d H c k0) (vecAddZ xi a) xi (vecAddZ xi b) (vecAddZ (vecAddZ xi a) b) =
      -2 * bilFormZ d H a b := by
  unfold delta4Z quadZ
  simp only [bilFormZ_add_left, bilFormZ_add_right, dotZ_add_right]
  rw [bilFormZ_symm d H hH b a, bilFormZ_symm d H hH a xi, bilFormZ_symm d H hH b xi]
  omega

/-- Cleared dispersion Hessian bilinear form H_disp(xi; v, w) = 2|xi|^2 (v . w) - 3 (xi . v)(xi . w) over Z. -/
def dispHessFormZ (d : Nat) (xi v w : Nat → Int) : Int :=
  2 * normSqZ d xi * dotZ d v w - 3 * dotZ d xi v * dotZ d xi w

/-- Explicit tangent vector t_k = xi_0 e_k - xi_k e_0 (for 1 <= k < d), orthogonal to xi. -/
def tanBasis (xi : Nat → Int) (k : Nat) : Nat → Int :=
  fun i => (if i = k then xi 0 else 0) + (if i = 0 then -xi k else 0)

private theorem sumNatZ_mul_indicator (n j : Nat) (f : Nat → Int) (c : Int) (hj : j < n) :
    sumNatZ n (fun i => f i * (if i = j then c else 0)) = f j * c := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumNatZ_succ]
    by_cases hjm : j = m
    · subst hjm
      have hz : sumNatZ j (fun i => f i * (if i = j then c else 0)) = 0 := by
        have : ∀ n', n' ≤ j → sumNatZ n' (fun i => f i * (if i = j then c else 0)) = 0 := by
          intro n' hn'
          induction n' with
          | zero => rfl
          | succ q ihq =>
            rw [sumNatZ_succ, ihq (by omega)]
            have hq : q ≠ j := by omega
            simp [hq]
        exact this j (Nat.le_refl j)
      rw [hz]
      simp
    · have hjm' : j < m := by omega
      rw [ih hjm']
      have hmj : m ≠ j := fun h => hjm h.symm
      simp [hmj]

private theorem dotZ_tanBasis (d : Nat) (u xi : Nat → Int) (k : Nat) (hk1 : 1 ≤ k) (hkd : k < d) :
    dotZ d u (tanBasis xi k) = u k * xi 0 + u 0 * (-xi k) := by
  unfold dotZ tanBasis
  rw [sumNatZ_congr (fun i _ => Int.mul_add (u i) _ _), sumNatZ_add,
      sumNatZ_mul_indicator d k u (xi 0) hkd, sumNatZ_mul_indicator d 0 u (-xi k) (by omega)]

private theorem sumNatZ_neg (n : Nat) (f : Nat → Int) :
    sumNatZ n (fun k => -f k) = -sumNatZ n f := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumNatZ_succ, sumNatZ_succ, ih]; omega

private theorem dotZ_head_tail (m : Nat) (u v : Nat → Int) :
    dotZ (m + 1) u v = u 0 * v 0 + sumNatZ m (fun k => u (k + 1) * v (k + 1)) := by
  induction m with
  | zero =>
    unfold dotZ
    rw [sumNatZ_succ, sumNatZ_zero, sumNatZ_zero]
    omega
  | succ m ih =>
    unfold dotZ
    rw [sumNatZ_succ, ← dotZ, ih, sumNatZ_succ]
    omega

private theorem int_mul_self_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne hx with hneg | hpos
  · exact Int.mul_pos_of_neg_of_neg hneg hneg
  · exact Int.mul_pos hpos hpos

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hneg | hz | hpos
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hneg hneg)
  · rw [hz]; decide
  · exact Int.le_of_lt (Int.mul_pos hpos hpos)

/-- Inertia of the cleared dispersion Hessian H_disp(xi) = 2|xi|^2 I_d - 3 xi xi^T over Z:
    (1) the radial direction is negative: H(xi; xi, xi) = -|xi|^4 < 0;
    (2) on the orthogonal complement xi^perp the form is 2|xi|^2 |v|^2, hence positive definite,
        and xi^perp is H-orthogonal to xi: H(xi; xi, v) = 0 for all v perp xi;
    (3) when xi_0 != 0, the explicit vectors t_k = xi_0 e_k - xi_k e_0 (1 <= k < d) lie in
        xi^perp, have |t_k|^2 = xi_0^2 + xi_k^2 > 0, satisfy H(xi; t_k, t_k) > 0, and are in
        echelon form (t_k has coordinate xi_0 != 0 at index k and 0 at every other index
        j >= 1);
    (4) when xi_0 != 0, the echelon vectors t_1, ..., t_{d-1} are Z-linearly independent:
        any integer combination vanishing on all coordinates i < d has all coefficients 0
        (evaluate at the echelon coordinate i = k and cancel xi_0 != 0);
    (5) cleared spanning of xi^perp: every integer vector v with xi . v = 0 satisfies
        xi_0 * v_i = sum_{k=1}^{d-1} v_k * (t_k)_i on all coordinates i < d, i.e. v is a
        rational linear combination of the t_k (divide by xi_0 != 0).
    Together (1)-(5) formalize the full signature (d - 1 positive, 0 zero, 1 negative):
    one negative radial direction, positive definiteness on xi^perp, and d - 1 independent
    echelon vectors spanning xi^perp over Q. No linear-algebra step is left unproved. -/
theorem dispersion_hessian_signature (d : Nat) (xi : Nat → Int) (hxi : 0 < normSqZ d xi) :
    (dispHessFormZ d xi xi xi = -(normSqZ d xi * normSqZ d xi) ∧ dispHessFormZ d xi xi xi < 0) ∧
    (∀ v : Nat → Int, dotZ d xi v = 0 →
      dispHessFormZ d xi v v = 2 * normSqZ d xi * normSqZ d v ∧
      (0 < normSqZ d v → 0 < dispHessFormZ d xi v v) ∧
      dispHessFormZ d xi xi v = 0) ∧
    (xi 0 ≠ 0 → ∀ k : Nat, 1 ≤ k → k < d →
      dotZ d xi (tanBasis xi k) = 0 ∧
      normSqZ d (tanBasis xi k) = xi 0 * xi 0 + xi k * xi k ∧
      0 < normSqZ d (tanBasis xi k) ∧
      0 < dispHessFormZ d xi (tanBasis xi k) (tanBasis xi k) ∧
      dispHessFormZ d xi xi (tanBasis xi k) = 0 ∧
      tanBasis xi k k = xi 0 ∧
      (∀ j : Nat, 1 ≤ j → j ≠ k → tanBasis xi k j = 0)) ∧
    (xi 0 ≠ 0 → ∀ c : Nat → Int,
      (∀ i : Nat, i < d → sumNatZ (d - 1) (fun k => c k * tanBasis xi (k + 1) i) = 0) →
      ∀ k : Nat, k < d - 1 → c k = 0) ∧
    (∀ v : Nat → Int, dotZ d xi v = 0 →
      ∀ i : Nat, i < d →
        xi 0 * v i = sumNatZ (d - 1) (fun k => v (k + 1) * tanBasis xi (k + 1) i)) := by
  have hperp : ∀ v : Nat → Int, dotZ d xi v = 0 →
      dispHessFormZ d xi v v = 2 * normSqZ d xi * normSqZ d v ∧
      (0 < normSqZ d v → 0 < dispHessFormZ d xi v v) ∧
      dispHessFormZ d xi xi v = 0 := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · unfold dispHessFormZ normSqZ
      rw [hv, Int.mul_zero]
      omega
    · intro hvpos
      unfold dispHessFormZ normSqZ at *
      rw [hv, Int.mul_zero]
      have h1 : 0 < 2 * dotZ d xi xi * dotZ d v v := Int.mul_pos (by omega) hvpos
      omega
    · unfold dispHessFormZ
      rw [hv, Int.mul_zero]
      omega
  refine ⟨?_, hperp, ?_, ?_, ?_⟩
  · unfold dispHessFormZ normSqZ
    have hsq_pos : 0 < dotZ d xi xi * dotZ d xi xi := Int.mul_pos hxi hxi
    constructor
    · simp only [Int.mul_assoc]; omega
    · simp only [Int.mul_assoc]; omega
  · intro h0 k hk1 hkd
    have hk0 : k ≠ 0 := by omega
    have horth : dotZ d xi (tanBasis xi k) = 0 := by
      rw [dotZ_tanBasis d xi xi k hk1 hkd, Int.mul_neg, Int.mul_comm (xi k) (xi 0)]
      omega
    have hnorm : normSqZ d (tanBasis xi k) = xi 0 * xi 0 + xi k * xi k := by
      unfold normSqZ
      rw [dotZ_tanBasis d (tanBasis xi k) xi k hk1 hkd]
      unfold tanBasis
      have h0k : (0 : Nat) ≠ k := fun h => hk0 h.symm
      simp only [hk0, h0k, ite_true, ite_false, Int.add_zero, Int.zero_add]
      rw [Int.neg_mul_neg]
    have hpos : 0 < normSqZ d (tanBasis xi k) := by
      rw [hnorm]
      have h1 := int_mul_self_pos h0
      have h2 := int_mul_self_nonneg (xi k)
      omega
    have hH := hperp (tanBasis xi k) horth
    refine ⟨horth, hnorm, hpos, hH.2.1 hpos, hH.2.2, ?_, ?_⟩
    · unfold tanBasis; simp [hk0]
    · intro j hj1 hjk
      have hj0 : j ≠ 0 := by omega
      unfold tanBasis; simp [hjk, hj0]
  · intro h0 c hc k hk
    have hkd : k + 1 < d := by omega
    have heval := hc (k + 1) hkd
    have hterm : ∀ j : Nat, j < d - 1 → tanBasis xi (j + 1) (k + 1) = if j = k then xi 0 else 0 := by
      intro j _
      unfold tanBasis
      have hne : ¬(k + 1 = 0) := by omega
      rw [ite_eq_right hne, Int.add_zero]
      by_cases hjk : j = k
      · have hpos : k + 1 = j + 1 := by omega
        rw [ite_eq_left hpos, ite_eq_left hjk]
      · have hneg : ¬(k + 1 = j + 1) := by omega
        rw [ite_eq_right hneg, ite_eq_right hjk]
    have hsum : sumNatZ (d - 1) (fun j => c j * tanBasis xi (j + 1) (k + 1)) = c k * xi 0 := by
      have hc' : sumNatZ (d - 1) (fun j => c j * tanBasis xi (j + 1) (k + 1)) =
          sumNatZ (d - 1) (fun j => c j * (if j = k then xi 0 else 0)) :=
        sumNatZ_congr (fun j hj => by rw [hterm j hj])
      rw [hc', sumNatZ_mul_indicator (d - 1) k c (xi 0) hk]
    rw [hsum] at heval
    rcases Int.mul_eq_zero.1 heval with h | h
    · exact h
    · exact (h0 h).elim
  · intro v hv i hi
    cases d with
    | zero => omega
    | succ m =>
      change xi 0 * v i = sumNatZ m (fun k => v (k + 1) * tanBasis xi (k + 1) i)
      by_cases hi0 : i = 0
      · subst hi0
        have hterm0 : ∀ k : Nat, k < m → tanBasis xi (k + 1) 0 = -xi (k + 1) := by
          intro k _
          unfold tanBasis
          have hne : ¬(0 = k + 1) := by omega
          rw [ite_eq_right hne, ite_eq_left (by rfl), Int.zero_add]
        have hsum0 : sumNatZ m (fun k => v (k + 1) * tanBasis xi (k + 1) 0) =
            -sumNatZ m (fun k => v (k + 1) * xi (k + 1)) := by
          have hc : sumNatZ m (fun k => v (k + 1) * tanBasis xi (k + 1) 0) =
              sumNatZ m (fun k => -(v (k + 1) * xi (k + 1))) :=
            sumNatZ_congr (fun k hk => by rw [hterm0 k hk, Int.mul_neg])
          rw [hc, sumNatZ_neg]
        rw [hsum0]
        have hv' := hv
        rw [dotZ_head_tail m xi v] at hv'
        have hcomm : sumNatZ m (fun k => xi (k + 1) * v (k + 1)) =
            sumNatZ m (fun k => v (k + 1) * xi (k + 1)) :=
          sumNatZ_congr (fun k _ => Int.mul_comm _ _)
        rw [hcomm] at hv'
        omega
      · have him : i - 1 < m := by omega
        have hterm : ∀ k : Nat, k < m → tanBasis xi (k + 1) i = if k = i - 1 then xi 0 else 0 := by
          intro k _
          unfold tanBasis
          rw [ite_eq_right hi0, Int.add_zero]
          by_cases hki : k = i - 1
          · have hpos : i = k + 1 := by omega
            rw [ite_eq_left hpos, ite_eq_left hki]
          · have hneg : ¬(i = k + 1) := by omega
            rw [ite_eq_right hneg, ite_eq_right hki]
        have hsum : sumNatZ m (fun k => v (k + 1) * tanBasis xi (k + 1) i) = v i * xi 0 := by
          have hc : sumNatZ m (fun k => v (k + 1) * tanBasis xi (k + 1) i) =
              sumNatZ m (fun k => v (k + 1) * (if k = i - 1 then xi 0 else 0)) :=
            sumNatZ_congr (fun k hk => by rw [hterm k hk])
          rw [hc, sumNatZ_mul_indicator m (i - 1) (fun k => v (k + 1)) (xi 0) him]
          have hidx : i - 1 + 1 = i := by omega
          rw [hidx]
        rw [hsum, Int.mul_comm]

/-! ### Scaling-Exponent and Interpolation Threshold Arithmetic over RatQ -/

def criticalSobolev (d : Nat) : RatQ := RatQ.ofNat d / RatQ.ofNat 2 + 1
def interpGamma (d : Nat) (pu : RatQ) : RatQ := RatQ.ofNat d / RatQ.ofNat 4 - 1 / (RatQ.ofNat 2 * pu)
def residualDeltaS (d : Nat) (pu : RatQ) : RatQ :=
  (RatQ.mk 5 2 - RatQ.ofNat 2 * criticalSobolev d + RatQ.ofNat 4 * interpGamma d pu) / RatQ.ofNat 2

def bernsteinCritP (d : Nat) : RatQ :=
  (RatQ.ofNat 4 * RatQ.ofNat d) / (RatQ.ofNat 2 * RatQ.ofNat d - RatQ.ofNat 3)

/-- Dimension-independent cancellation Delta s(d, p_u) = 1/4 - 1/p_u for ALL d and ALL p_u != 0. -/
theorem scaling_deltaS_dim_independent (d : Nat) (pu : RatQ) (hpu : pu ≠ 0) :
    residualDeltaS d pu = RatQ.mk 1 4 - 1 / pu := by
  have h2ne : RatQ.ofNat 2 ≠ 0 := by decide
  have h4ne : RatQ.ofNat 4 ≠ 0 := by decide
  unfold residualDeltaS criticalSobolev interpGamma
  have hA : RatQ.ofNat 2 * (RatQ.ofNat d / RatQ.ofNat 2 + 1) = RatQ.ofNat d + RatQ.ofNat 2 := by
    rw [RatQ.mul_add, RatQ.mul_one, RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat 2),
        RatQ.mul_div_cancel h2ne]
  have hB : RatQ.ofNat 4 * (RatQ.ofNat d / RatQ.ofNat 4 - 1 / (RatQ.ofNat 2 * pu)) =
      RatQ.ofNat d - RatQ.ofNat 2 / pu := by
    rw [RatQ.mul_sub, RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat 4) (RatQ.ofNat d),
        RatQ.mul_div_cancel h4ne]
    congr 1
    have h4eq : RatQ.ofNat 4 = RatQ.ofNat 2 * RatQ.ofNat 2 := by decide
    rw [h4eq, RatQ.mul_div_assoc, RatQ.mul_one]
    rw [← RatQ.div_mul_div (RatQ.ofNat 2) (RatQ.ofNat 2) (RatQ.ofNat 2) pu h2ne hpu,
        RatQ.div_self h2ne, RatQ.one_mul]
  rw [hA, hB]
  have hnum : RatQ.mk 5 2 - (RatQ.ofNat d + RatQ.ofNat 2) + (RatQ.ofNat d - RatQ.ofNat 2 / pu) =
      RatQ.mk 1 2 - RatQ.ofNat 2 / pu := by
    have h52 : RatQ.mk 5 2 + -RatQ.ofNat 2 = RatQ.mk 1 2 := by decide
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
    have hperm : RatQ.mk 5 2 + (-RatQ.ofNat d + -RatQ.ofNat 2) + (RatQ.ofNat d + -(RatQ.ofNat 2 / pu)) =
        (RatQ.mk 5 2 + -RatQ.ofNat 2) + -(RatQ.ofNat 2 / pu) + (RatQ.ofNat d + -RatQ.ofNat d) := by ac_rfl
    rw [hperm, h52, RatQ.add_neg_cancel, RatQ.add_zero]
  rw [hnum, ← RatQ.div_sub_div_same]
  have h14 : RatQ.mk 1 2 / RatQ.ofNat 2 = RatQ.mk 1 4 := by decide
  rw [h14]
  congr 1
  change (RatQ.ofNat 2 * RatQ.inv pu) * RatQ.inv (RatQ.ofNat 2) = 1 * RatQ.inv pu
  have hperm : RatQ.ofNat 2 * RatQ.inv pu * RatQ.inv (RatQ.ofNat 2) =
      (RatQ.ofNat 2 * RatQ.inv (RatQ.ofNat 2)) * RatQ.inv pu := by ac_rfl
  rw [hperm, RatQ.mul_inv_cancel h2ne]

/-- Exact threshold values for n=3 (d=2: Delta s = 1/12, p_crit = 8),
    n=4 (d=3: s_c = 5/2, p_crit = 4), and n >= 5 (d >= 4: p_crit <= 16/5 < 4, Delta s(d, 4) = 0). -/
theorem scaling_thresholds_exact :
    (criticalSobolev 2 = RatQ.ofNat 2 ∧ bernsteinCritP 2 = RatQ.ofNat 8 ∧
      residualDeltaS 2 (RatQ.ofNat 6) = RatQ.mk 1 12) ∧
    (criticalSobolev 3 = RatQ.mk 5 2 ∧ bernsteinCritP 3 = RatQ.ofNat 4) ∧
    (∀ d : Nat, 4 ≤ d → bernsteinCritP d ≤ RatQ.mk 16 5 ∧ residualDeltaS d (RatQ.ofNat 4) = 0) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide⟩, ?_⟩
  · rw [scaling_deltaS_dim_independent 2 (RatQ.ofNat 6) (by decide)]
    decide
  · intro d hd
    constructor
    · unfold bernsteinCritP
      have hden_pos : (0 : RatQ) < RatQ.ofNat 2 * RatQ.ofNat d - RatQ.ofNat 3 := by
        have h1 : RatQ.ofNat 8 ≤ RatQ.ofNat 2 * RatQ.ofNat d := by
          rw [← RatQ.ofNat_mul]
          exact RatQ.ofNat_le_ofNat (by omega)
        exact RatQ.sub_pos_iff.mpr (RatQ.lt_of_lt_of_le (by decide : RatQ.ofNat 3 < RatQ.ofNat 8) h1)
      rw [RatQ.div_le_iff hden_pos]
      have h5pos : (0 : RatQ) < RatQ.ofNat 5 := RatQ.ofNat_pos (by decide)
      have h16_5 : RatQ.mk 16 5 = RatQ.ofNat 16 / RatQ.ofNat 5 := by decide
      rw [h16_5, RatQ.div_mul_eq_mul_div, RatQ.le_div_iff h5pos]
      have hL : RatQ.ofNat 4 * RatQ.ofNat d * RatQ.ofNat 5 = RatQ.ofNat (20 * d) := by
        calc RatQ.ofNat 4 * RatQ.ofNat d * RatQ.ofNat 5
            = (RatQ.ofNat 4 * RatQ.ofNat 5) * RatQ.ofNat d := by ac_rfl
          _ = RatQ.ofNat (4 * 5) * RatQ.ofNat d := by rw [← RatQ.ofNat_mul]
          _ = RatQ.ofNat (20 * d) := by rw [← RatQ.ofNat_mul]
      have hR : RatQ.ofNat 16 * (RatQ.ofNat 2 * RatQ.ofNat d - RatQ.ofNat 3) =
          RatQ.ofNat (32 * d) - RatQ.ofNat 48 := by
        rw [RatQ.mul_sub, ← RatQ.mul_assoc, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      rw [hL, hR]
      have hadd := RatQ.ofNat_le_ofNat (show 20 * d + 48 ≤ 32 * d by omega)
      rw [RatQ.ofNat_add] at hadd
      have hsub := RatQ.add_le_add_right hadd (-RatQ.ofNat 48)
      rwa [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at hsub
    · rw [scaling_deltaS_dim_independent d (RatQ.ofNat 4) (by decide)]
      decide

end Strike3.WaterWaveJets
