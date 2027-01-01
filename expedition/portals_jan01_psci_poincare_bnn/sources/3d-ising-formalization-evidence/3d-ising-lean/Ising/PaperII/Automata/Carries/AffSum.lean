import Ising.PaperII.Automata.Carries.Carry
import Ising.PaperII.Automata.Carries.Sum

/-!
# Bounded affine summation

Stage AM, part 4: `manuscript/cubic_ising_ams.tex`, Theorem `mod:thm-affine-sums`
(tex 2676-2754). The bounded-sum construction of `CubAMSum.lean` applied with the carry
recognizer of an affine relation (`CubAMCarry.lean`) as selector system.

For a weight system `sysw` (states `Sw`) and an affine relation `S` on `ℕ^{1+d}`:
* `cubAM_affT sysw S b` is the transfer matrix `T_b` of the product system on
  `Q = Sw × cubAM_RelState S`, and `cubAM_affV sysw S` the column vector `v` (weight output in an
  accepting state, `0` in a rejecting state);
* `cubAM_affSumSys sysw S a` (row vectors `Q → R`, digit `b` acting by `u ↦ u T_b`, output
  `u T_0^a v`) started at `cubAM_affSumInit sw S` produces
  `n ↦ f(n) = ∑_{x : (n, x) ∈ S} w(n, x)` (`cubAM_affSum_gen`); it has
  `|R|^{|Sw| · cubAM_relCard S}` states (`cubAM_affSumSys_card`).
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v

/-- The transfer matrix `T_b(q, q') = #{η ∈ {0,1}^d : δ(q, (b, η)) = q'}` of the product of the
weight system `sysw` and the carry recognizer of the affine relation `S` (paper, tex 2704-2711). -/
def cubAM_affT {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (S : cubAM_AffRel (d + 1)) (b : Fin 2) :
    Matrix (Sw × cubAM_RelState S) (Sw × cubAM_RelState S) R :=
  cubAM_transfer R (cubAM_jointSys sysw (cubAM_relSys S)).trans b

/-- The column vector `v`: the weight output in an accepting joint state and `0` in a rejecting
one (paper, tex 2701-2703). -/
def cubAM_affV {d : ℕ} {Sw : Type u} {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (S : cubAM_AffRel (d + 1)) :
    Sw × cubAM_RelState S → R :=
  (cubAM_jointSys sysw (cubAM_relSys S)).out

/-- The bounded affine summation system (paper, tex 2696-2754): row vectors over the joint states
of the weight system and the recognizer of `S`, the digit `b` of `n` acting by `u ↦ u T_b`, and
output `u T_0^a v`. -/
def cubAM_affSumSys {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (d + 1) Sw R) (S : cubAM_AffRel (d + 1)) (a : ℕ) :
    cubAL_StateSys 1 (Sw × cubAM_RelState S → R) R :=
  cubAM_sumSys sysw (cubAM_relSys S) a

/-- The initial row vector `u` of the bounded affine summation system: one at the initial joint
state, zero elsewhere. -/
def cubAM_affSumInit {d : ℕ} {Sw : Type u} [DecidableEq Sw] {R : Type v} [CommSemiring R]
    (sw : Sw) (S : cubAM_AffRel (d + 1)) : Sw × cubAM_RelState S → R :=
  cubAM_sumInit sw (cubAM_relInit S)

/-- The bounded affine sum `f(n) = ∑_{x : (n, x) ∈ S} w(n, x)` (paper, tex 2690-2693). -/
noncomputable def cubAM_affSum {d : ℕ} {R : Type v} [AddCommMonoid R] (S : cubAM_AffRel (d + 1))
    (w : (Fin (d + 1) → ℕ) → R) (n : ℕ) : R :=
  cubAM_fibreSum (cubAM_Holds S) w n

/-- The bounded affine sum is the `finsum` over the fibre `{x ∈ ℕ^d : (n, x) ∈ S}`. -/
theorem cubAM_affSum_def {d : ℕ} {R : Type v} [AddCommMonoid R] (S : cubAM_AffRel (d + 1))
    (w : (Fin (d + 1) → ℕ) → R) (n : ℕ) :
    cubAM_affSum S w n = ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.cons n x)}, w (Fin.cons n x) :=
  rfl

/-- Bounded affine summation, explicit system: if `sysw` produces `w` from `sw`, the fibres of the
affine relation `S` satisfy `x_i ≤ C (n + 1)` and `C < 2^a`, then the bounded affine summation
system produces `n ↦ ∑_{x : (n, x) ∈ S} w(n, x)` from the initial row vector, for every word
length containing the binary expansion of `n`. -/
theorem cubAM_affSum_gen {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (a : ℕ)
    (ha : C < 2 ^ a) :
    cubAL_Gen (cubAM_affSumSys sysw S a) (cubAM_affSumInit sw S)
      (cubAL_ofSeq (cubAM_affSum S w)) :=
  cubAM_sumSys_gen sysw sw hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC a ha

/-- The matrix-word formula `f(n) = u T_{b_0} ⋯ T_{b_{ℓ(n)-1}} T_0^a v` for a bounded affine sum,
with `ℓ(n)` the binary length of `n` (`ℓ(0) = 0`) and `b_i` its binary digits (paper,
eq. `mod:eq-weighted-word`). -/
theorem cubAM_affSum_eq_word {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (a : ℕ)
    (ha : C < 2 ^ a) (n : ℕ) :
    cubAM_affSum S w n =
      cubAM_affSumInit sw S ⬝ᵥ
        (((List.ofFn fun i : Fin (Nat.size n) ↦ cubAM_affT sysw S (cubAM_bit n i)).prod *
          cubAM_affT sysw S 0 ^ a) *ᵥ cubAM_affV sysw S) :=
  cubAM_fibreSum_eq_word sysw sw hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC
    a ha n

/-- The sections `n ↦ f(2^e n + r)`, `0 ≤ r < 2^e`, of a bounded affine sum are computed by the
same system from the row vectors `u_r = u T_{r_0} ⋯ T_{r_{e-1}}` (paper, tex 2738-2745). -/
theorem cubAM_affSum_section {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (a : ℕ)
    (ha : C < 2 ^ a) (e r : ℕ) (hr : r < 2 ^ e) (ℓ n : ℕ) (hn : n < 2 ^ ℓ) :
    cubAM_affSum S w (2 ^ e * n + r) =
      (cubAM_affSumSys sysw S a).out
        (cubAL_run (cubAM_affSumSys sysw S a).trans ℓ (fun _ ↦ n)
          (cubAM_affSumInit sw S ᵥ*
            (List.ofFn fun i : Fin e ↦ cubAM_affT sysw S (cubAM_bit r i)).prod)) :=
  cubAM_fibreSum_section sysw sw hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC
    a ha e r hr ℓ n hn

/-- The bounded affine summation system has `|R|^{|Sw| · cubAM_relCard S}` states. -/
theorem cubAM_affSumSys_card {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [Fintype R] (S : cubAM_AffRel (d + 1)) :
    Fintype.card (Sw × cubAM_RelState S → R) =
      Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) := by
  rw [cubAM_sumSys_card, cubAM_card_relState]

/-- Bounded affine summation, kernel level, explicit weight system: the bounded affine sum has a
finite binary kernel with at most `|R|^{|Sw| · cubAM_relCard S}` elements. -/
theorem cubAM_affSum_isAuto_of_gen {d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw]
    {R : Type v} [CommSemiring R] [Fintype R] (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw)
    {w : (Fin (d + 1) → ℕ) → R} (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) :
    cubAL_IsAuto (cubAL_ofSeq (cubAM_affSum S w)) ∧
      (cubAL_kernel (cubAL_ofSeq (cubAM_affSum S w))).ncard ≤
        Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) := by
  have h := cubAM_fibreSum_isAuto_of_gen sysw sw hw (cubAM_relSys S) (cubAM_relInit S)
    (cubAM_relSys_gen S) C hC
  rw [cubAM_card_relState] at h
  exact h

/-- Bounded affine summation for an automatic weight: if `w` has a finite binary kernel and the
fibres of the affine relation `S` satisfy `x_i ≤ C (n + 1)`, then the bounded affine sum has a
finite binary kernel with at most `|R|^{|K₂(w)| · cubAM_relCard S}` elements. -/
theorem cubAM_affSum_isAuto {d : ℕ} {R : Type v} [CommSemiring R] [Fintype R]
    {w : (Fin (d + 1) → ℕ) → R} (hw : cubAL_IsAuto w) (S : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) :
    cubAL_IsAuto (cubAL_ofSeq (cubAM_affSum S w)) ∧
      (cubAL_kernel (cubAL_ofSeq (cubAM_affSum S w))).ncard ≤
        Fintype.card R ^ ((cubAL_kernel w).ncard * cubAM_relCard S) := by
  have h := cubAM_fibreSum_isAuto hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC
  rw [cubAM_card_relState] at h
  exact h

end Ising3D
