import Ising.PaperII.Automata.AffineSums.Sum

/-!
# Bounded affine summation with several retained indices

Stage ExAD, part 2: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
tex 4085: "the bounded affine summation theorem `mod:thm-affine-sums` holds also with several
retained indices `n = (n_1, …, n_b)` and fiber bound `C (1 + ∑_i n_i)`". The bounded-sum
construction of `ExADSum.lean` applied with the carry recognizer of an affine relation
(`CubAMCarry.lean`) as selector system.

For a weight system `sysw` (states `Sw`) and an affine relation `S` on `ℕ^{b+d}` (tuples
`Fin.append n x`, `n ∈ ℕ^b` retained, `x ∈ ℕ^d` summed):
* `exAD_affSum S w n = ∑_{x : (n, x) ∈ S} w(n, x)` (`exAD_affSum_def`);
* `exAD_affT sysw S ε` is the transfer matrix `T_ε` (`ε ∈ {0,1}^b`) of the product system on
  `Q = Sw × cubAM_RelState S`, and `exAD_affV sysw S` the column vector `v`;
* `exAD_affSumSys sysw S a` (row vectors `Q → R`, digit vector `ε` acting by `u ↦ u T_ε`,
  output `u T_0^a v`) started at `exAD_affSumInit sw S` produces `n ↦ exAD_affSum S w n` as an
  array on `ℕ^b` (`exAD_affSum_gen`), as soon as `C (b + 1) < 2^a`; it has
  `|R|^{|Sw| · cubAM_relCard S}` states (`exAD_affSumSys_card`);
* `exAD_affSumReachSys sysw sw S a`: its restriction to the orbit of the initial row vector,
  which is moreover zero-digit padding-invariant (`exAD_affSumReachSys_spec`);
* `exAD_affSum_isAuto_of_gen`, `exAD_affSum_isAuto`: the finite joint binary kernel;
* `exAD_affSum_one`: for one retained index the sum is the library `cubAM_affSum`.
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v

/-- The transfer matrix `T_ε(q, q') = #{η ∈ {0,1}^d : δ(q, (ε, η)) = q'}` of the product of the
weight system `sysw` and the carry recognizer of the affine relation `S`, for the retained digit
vector `ε ∈ {0,1}^b` (paper, tex 4085). -/
def exAD_affT {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (S : cubAM_AffRel (b + d))
    (ε : Fin b → Fin 2) : Matrix (Sw × cubAM_RelState S) (Sw × cubAM_RelState S) R :=
  exAD_transfer R (cubAM_jointSys sysw (cubAM_relSys S)).trans ε

/-- The column vector `v`: the weight output in an accepting joint state and `0` in a rejecting
one. -/
def exAD_affV {D : ℕ} {Sw : Type u} {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys D Sw R) (S : cubAM_AffRel D) : Sw × cubAM_RelState S → R :=
  (cubAM_jointSys sysw (cubAM_relSys S)).out

/-- The bounded affine summation system with several retained indices (paper, tex 4085): row
vectors over the joint states of the weight system and the recognizer of `S`, the digit vector
`ε` of `n` acting by `u ↦ u T_ε`, and output `u T_0^a v`. -/
def exAD_affSumSys {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (S : cubAM_AffRel (b + d)) (a : ℕ) :
    cubAL_StateSys b (Sw × cubAM_RelState S → R) R :=
  exAD_sumSys sysw (cubAM_relSys S) a

/-- The initial row vector `u` of the bounded affine summation system: one at the initial joint
state, zero elsewhere. -/
def exAD_affSumInit {D : ℕ} {Sw : Type u} [DecidableEq Sw] {R : Type v} [CommSemiring R]
    (sw : Sw) (S : cubAM_AffRel D) : Sw × cubAM_RelState S → R :=
  cubAM_sumInit sw (cubAM_relInit S)

/-- The bounded affine sum with several retained indices,
`f(n) = ∑_{x : (n, x) ∈ S} w(n, x)` for `n ∈ ℕ^b` (paper, tex 4085). -/
noncomputable def exAD_affSum {b d : ℕ} {R : Type v} [AddCommMonoid R]
    (S : cubAM_AffRel (b + d)) (w : (Fin (b + d) → ℕ) → R) (n : Fin b → ℕ) : R :=
  exAD_fibreSum (cubAM_Holds S) w n

/-- The bounded affine sum is the `finsum` over the fibre `{x ∈ ℕ^d : (n, x) ∈ S}`. -/
theorem exAD_affSum_def {b d : ℕ} {R : Type v} [AddCommMonoid R] (S : cubAM_AffRel (b + d))
    (w : (Fin (b + d) → ℕ) → R) (n : Fin b → ℕ) :
    exAD_affSum S w n =
      ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.append n x)}, w (Fin.append n x) :=
  rfl

/-- Bounded affine summation with several retained indices, explicit system: if `sysw` produces
`w` from `sw`, the fibres of the affine relation `S` satisfy `x_i ≤ C (1 + ∑_j n_j)` and
`C (b + 1) < 2^a`, then the bounded affine summation system produces
`n ↦ ∑_{x : (n, x) ∈ S} w(n, x)` from the initial row vector, for every common word length
containing the binary expansions of the `n_j`. -/
theorem exAD_affSum_gen {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_affSumSys sysw S a) (exAD_affSumInit sw S) (exAD_affSum S w) :=
  exAD_sumSys_gen sysw sw hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC a ha

/-- The weighted-word formula `f(n) = u T_{ε_0} ⋯ T_{ε_{ℓ-1}} T_0^a v` for a bounded affine sum
with several retained indices, at every common word length `ℓ` containing the binary expansions
of the `n_j`; `ε_i` are the digit vectors of `n` (paper, tex 4085). -/
theorem exAD_affSum_eq_word {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) (ℓ : ℕ) (n : Fin b → ℕ) (hn : ∀ j, n j < 2 ^ ℓ) :
    exAD_affSum S w n =
      exAD_affSumInit sw S ⬝ᵥ
        (((List.ofFn fun i : Fin ℓ ↦ exAD_affT sysw S (cubAM_word ℓ n i)).prod *
          exAD_affT sysw S (0 : Fin b → Fin 2) ^ a) *ᵥ exAD_affV sysw S) :=
  exAD_fibreSum_eq_word sysw sw hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC
    a ha ℓ n hn

/-- The sections `n ↦ f(2^e n + r)`, `r ∈ {0, …, 2^e - 1}^b`, of a bounded affine sum with
several retained indices are computed by the same system from the row vectors
`u_r = u T_{ρ_0} ⋯ T_{ρ_{e-1}}`, the orbit of the initial row vector under the `2^b` matrices
(paper, tex 4085). -/
theorem exAD_affSum_section {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) (e : ℕ) (r : Fin b → ℕ) (hr : ∀ j, r j < 2 ^ e) (ℓ : ℕ)
    (n : Fin b → ℕ) (hn : ∀ j, n j < 2 ^ ℓ) :
    exAD_affSum S w (fun j ↦ 2 ^ e * n j + r j) =
      (exAD_affSumSys sysw S a).out
        (cubAL_run (exAD_affSumSys sysw S a).trans ℓ n
          (exAD_affSumInit sw S ᵥ*
            (List.ofFn fun i : Fin e ↦ exAD_affT sysw S (cubAM_word e r i)).prod)) :=
  exAD_fibreSum_section sysw sw hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC
    a ha e r hr ℓ n hn

/-- The bounded affine summation system has `|R|^{|Sw| · cubAM_relCard S}` states. -/
theorem exAD_affSumSys_card {D : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [Fintype R] (S : cubAM_AffRel D) :
    Fintype.card (Sw × cubAM_RelState S → R) =
      Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) := by
  rw [cubAM_sumSys_card, cubAM_card_relState]

/-- Bounded affine summation with several retained indices, kernel level, explicit weight
system: the sum has a finite joint binary kernel with at most `|R|^{|Sw| · cubAM_relCard S}`
elements. -/
theorem exAD_affSum_isAuto_of_gen {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw]
    {R : Type v} [CommSemiring R] [Fintype R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw)
    {w : (Fin (b + d) → ℕ) → R} (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j)) :
    cubAL_IsAuto (exAD_affSum S w) ∧
      (cubAL_kernel (exAD_affSum S w)).ncard ≤
        Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) := by
  have h := exAD_fibreSum_isAuto_of_gen sysw sw hw (cubAM_relSys S) (cubAM_relInit S)
    (cubAM_relSys_gen S) C hC
  rw [cubAM_card_relState] at h
  exact h

/-- Bounded affine summation with several retained indices for an automatic weight: if `w` has a
finite binary kernel and the fibres of the affine relation `S` satisfy
`x_i ≤ C (1 + ∑_j n_j)`, then the sum has a finite joint binary kernel with at most
`|R|^{|K₂(w)| · cubAM_relCard S}` elements. -/
theorem exAD_affSum_isAuto {b d : ℕ} {R : Type v} [CommSemiring R] [Fintype R]
    {w : (Fin (b + d) → ℕ) → R} (hw : cubAL_IsAuto w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j)) :
    cubAL_IsAuto (exAD_affSum S w) ∧
      (cubAL_kernel (exAD_affSum S w)).ncard ≤
        Fintype.card R ^ ((cubAL_kernel w).ncard * cubAM_relCard S) := by
  have h := exAD_fibreSum_isAuto hw (cubAM_relSys S) (cubAM_relInit S) (cubAM_relSys_gen S) C hC
  rw [cubAM_card_relState] at h
  exact h

/-! ### The padding-invariant explicit system -/

/-- The state set of the padding-invariant bounded affine summation system: the row vectors in
the orbit of the initial row vector under the `2^b` transfer matrices. -/
abbrev exAD_AffSumReach {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) (S : cubAM_AffRel (b + d))
    (a : ℕ) : Type (max u v) :=
  exAD_SumReach sysw sw (cubAM_relSys S) (cubAM_relInit S) a

/-- The padding-invariant bounded affine summation system: `exAD_affSumSys` restricted to the
orbit of the initial row vector. -/
def exAD_affSumReachSys {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) (S : cubAM_AffRel (b + d))
    (a : ℕ) : cubAL_StateSys b (exAD_AffSumReach sysw sw S a) R :=
  exAD_sumReachSys sysw sw (cubAM_relSys S) (cubAM_relInit S) a

/-- The initial state of the padding-invariant bounded affine summation system. -/
def exAD_affSumReachInit {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw] {R : Type v}
    [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) (S : cubAM_AffRel (b + d))
    (a : ℕ) : exAD_AffSumReach sysw sw S a :=
  exAD_sumReachInit sysw sw (cubAM_relSys S) (cubAM_relInit S) a

/-- The padding-invariant explicit system for a bounded affine sum with several retained
indices: under the hypotheses of `exAD_affSum_gen` with a finite output ring,
`exAD_affSumReachSys` produces the sum, satisfies `out (trans 0 s) = out s` for every state, and
has at most `|R|^{|Sw| · cubAM_relCard S}` states. -/
theorem exAD_affSumReachSys_spec {b d : ℕ} {Sw : Type u} [Fintype Sw] [DecidableEq Sw]
    {R : Type v} [CommSemiring R] [Fintype R] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw)
    {w : (Fin (b + d) → ℕ) → R} (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_affSumReachSys sysw sw S a) (exAD_affSumReachInit sysw sw S a)
        (exAD_affSum S w) ∧
      cubAL_PadInv (exAD_affSumReachSys sysw sw S a) ∧
      Nat.card (exAD_AffSumReach sysw sw S a) ≤
        Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) := by
  have h := exAD_sumReachSys_spec sysw sw hw (cubAM_relSys S) (cubAM_relInit S)
    (cubAM_relSys_gen S) C hC a ha
  rw [cubAM_card_relState] at h
  exact h

/-! ### One retained index: the library sum -/

/-- The index map identifying `(n, x) ∈ ℕ^{1+d}` written `Fin.cons n x` (library convention)
with `Fin.append (fun _ ↦ n) x`. -/
def exAD_consIdx (d : ℕ) : Fin (1 + d) → Fin (d + 1) :=
  Fin.addCases (fun _ ↦ 0) fun i ↦ i.succ

/-- Reading `Fin.cons n x` through `exAD_consIdx` gives `Fin.append (fun _ ↦ n) x`. -/
theorem exAD_cons_consIdx {d : ℕ} (n : ℕ) (x : Fin d → ℕ) :
    (fun k ↦ (Fin.cons n x : Fin (d + 1) → ℕ) (exAD_consIdx d k)) =
      Fin.append (fun _ : Fin 1 ↦ n) x := by
  funext k
  induction k using Fin.addCases with
  | left j => simp [exAD_consIdx]
  | right j => simp [exAD_consIdx]

/-- Consistency with the library (one retained index, `b = 1`): for an affine relation `S` and a
weight `w` on `ℕ^{1+d}` (tuples `Fin.append (fun _ ↦ n) x`), the sum of this file at the single
retained index `n` is the bounded affine sum `cubAM_affSum` of `CubAMAffSum.lean` (tuples
`Fin.cons n x`) of the relation and the weight transported along `exAD_consIdx`. -/
theorem exAD_affSum_one {d : ℕ} {R : Type v} [AddCommMonoid R] (S : cubAM_AffRel (1 + d))
    (w : (Fin (1 + d) → ℕ) → R) (n : ℕ) :
    exAD_affSum S w (fun _ : Fin 1 ↦ n) =
      cubAM_affSum
        (cubAM_relComap (fun k : Fin (1 + d) ↦ exAD_consIdx d k) S)
        (fun m ↦ w fun k ↦ m (exAD_consIdx d k)) n := by
  simp only [exAD_affSum, exAD_fibreSum, cubAM_affSum, cubAM_fibreSum, cubAM_holds_relComap,
    exAD_cons_consIdx]

end Ising3D
