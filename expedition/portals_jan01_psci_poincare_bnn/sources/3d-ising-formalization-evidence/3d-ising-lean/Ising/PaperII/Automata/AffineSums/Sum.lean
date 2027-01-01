import Ising.PaperII.Automata.Carries.Main
import Ising.PaperII.Automata.Energy.Sys

/-!
# Bounded fibre sums with several retained indices

Stage ExAD, part 1: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
tex 4085, the extension of the bounded affine summation theorem `mod:thm-affine-sums` to several
retained indices `n = (n_1, …, n_b)`, for an arbitrary finite selector system. The one-index
construction is `CubAMSum.lean`; here the retained digit is a digit vector `ε ∈ {0,1}^b`.

Index tuples of `ℕ^{b+d}` are written `Fin.append n x` with `n : Fin b → ℕ` (the retained
indices) and `x : Fin d → ℕ` (the summed indices). Let `sysw` be a finite system producing a
weight `w : ℕ^{b+d} → R` and `sysS` a finite system with Boolean output producing the truth
values of a predicate `P` on `ℕ^{b+d}`.

* `exAD_fibreSum P w n = ∑ᶠ x ∈ {x | P (n, x)}, w (n, x)` is the fibre sum `f(n)`.
* `exAD_len n`: the common binary length of the retained indices (`exAD_len_le_iff`).
* `exAD_transfer R δ ε`: one transfer matrix for each retained digit vector `ε ∈ {0,1}^b`,
  `T_ε(q, q') = #{η ∈ {0,1}^d : δ(q, (ε, η)) = q'}`, a count reduced to `R`.
* `exAD_rowSys δ v a`: the row-vector system on `ℕ^b`: states are row vectors `u : Q → R`, the
  digit vector `ε` acts by `u ↦ u T_ε`, and the output is `u T_0^a v`.
* `exAD_sumSys sysw sysS a` with initial row `cubAM_sumInit sw sr` produces `n ↦ f(n)`
  (`exAD_sumSys_gen`) as soon as `C (b + 1) < 2^a` for a fibre bound `x_i ≤ C (1 + ∑_j n_j)`;
  this includes the weighted-word formula `f(n) = u T_{ε_0} ⋯ T_{ε_{ℓ-1}} T_0^a v` for every
  common word length `ℓ` (`exAD_fibreSum_eq_word`), i.e. its invariance under zero padding, and
  the sections `n ↦ f(2^e n + r)` from the orbit of the initial row vector
  (`exAD_fibreSum_section`).
* `exAD_fibreSum_isAuto_of_gen`, `exAD_fibreSum_isAuto`: the finite joint binary kernel, with at
  most `|R|^{|Q|}` elements.
* `exAD_sumReachSys`: the subsystem of the row vectors in the orbit of the initial one; it
  produces `f`, is zero-digit padding-invariant and has at most `|R|^{|Q|}` states
  (`exAD_sumReachSys_spec`; the generic statement for any finite system is
  `exAD_reachSys_spec`).
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v w

/-! ### Digits of appended index tuples -/

/-- The least significant digit vector of `(n, x)` is `(n mod 2, x mod 2)`. -/
theorem exAD_digit_append {b d : ℕ} (n : Fin b → ℕ) (x : Fin d → ℕ) :
    cubAL_digit (Fin.append n x) = Fin.append (cubAL_digit n) (cubAL_digit x) := by
  funext i
  induction i using Fin.addCases with
  | left j => simp [cubAL_digit]
  | right j => simp [cubAL_digit]

/-- Removing the least significant digit vector of `(n, x)` gives `(⌊n/2⌋, ⌊x/2⌋)`. -/
theorem exAD_half_append {b d : ℕ} (n : Fin b → ℕ) (x : Fin d → ℕ) :
    cubAL_half (Fin.append n x) = Fin.append (cubAL_half n) (cubAL_half x) := by
  funext i
  induction i using Fin.addCases with
  | left j => simp [cubAL_half]
  | right j => simp [cubAL_half]

/-- The common binary length of the retained indices: the largest binary length `Nat.size (n j)`
(zero when there is no index or all indices vanish). -/
def exAD_len {b : ℕ} (n : Fin b → ℕ) : ℕ :=
  Finset.univ.sup fun j ↦ Nat.size (n j)

/-- A word length `ℓ` is at least the common binary length exactly when it contains the binary
expansions of all indices, `n_j < 2^ℓ`. -/
theorem exAD_len_le_iff {b : ℕ} (n : Fin b → ℕ) (ℓ : ℕ) :
    exAD_len n ≤ ℓ ↔ ∀ j, n j < 2 ^ ℓ := by
  simp only [exAD_len, Finset.sup_le_iff, Finset.mem_univ, true_implies, Nat.size_le]

/-- The common binary length contains the binary expansions of all indices. -/
theorem exAD_lt_two_pow_len {b : ℕ} (n : Fin b → ℕ) (j : Fin b) : n j < 2 ^ exAD_len n :=
  (exAD_len_le_iff n _).1 le_rfl j

/-- The total of indices below `2^ℓ` satisfies `1 + ∑_j n_j ≤ (b + 1) 2^ℓ`. -/
theorem exAD_one_add_sum_le {b : ℕ} (n : Fin b → ℕ) (ℓ : ℕ) (hn : ∀ j, n j < 2 ^ ℓ) :
    1 + ∑ j, n j ≤ (b + 1) * 2 ^ ℓ := by
  have h1 : ∑ j, n j ≤ ∑ _j : Fin b, 2 ^ ℓ := Finset.sum_le_sum fun j _ ↦ (hn j).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  nlinarith

/-! ### Transfer matrices -/

/-- The transfer matrix of a deterministic transition `δ` on digit vectors of `ℕ^{b+d}` for the
digit vector `ε ∈ {0,1}^b` of the retained indices:
`T_ε(q, q') = #{η ∈ {0,1}^d : δ(q, (ε, η)) = q'}`, the integer count reduced to `R` (paper,
tex 4085: one matrix `T_ε` for each retained digit vector). -/
def exAD_transfer {b d : ℕ} {Q : Type u} [DecidableEq Q] (R : Type v) [Semiring R]
    (δ : (Fin (b + d) → Fin 2) → Q → Q) (ε : Fin b → Fin 2) : Matrix Q Q R :=
  fun q q' ↦ ((Finset.univ.filter fun η : Fin d → Fin 2 ↦ δ (Fin.append ε η) q = q').card : R)

/-- Multiplication by `T_ε` sums over the next digits of the summed indices while fixing the
next digit vector of the retained indices: `(T_ε g)(q) = ∑_η g(δ(q, (ε, η)))`. -/
theorem exAD_transfer_mulVec {b d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (b + d) → Fin 2) → Q → Q) (ε : Fin b → Fin 2) (g : Q → R)
    (q : Q) :
    (exAD_transfer R δ ε *ᵥ g) q = ∑ η : Fin d → Fin 2, g (δ (Fin.append ε η) q) := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun η : Fin d → Fin 2 ↦ δ (Fin.append ε η) q) g]
  simp only [mulVec, dotProduct, exAD_transfer, Finset.sum_const, nsmul_eq_mul]

/-! ### The row-vector system -/

/-- The row-vector system of a deterministic transition `δ` on `ℕ^{b+d}` with output vector `v`
and `a` final padding digits: the states are the row vectors `u : Q → R`, the digit vector `ε`
of the retained indices acts by `u ↦ u T_ε`, and the output of `u` is `u T_0^a v`. -/
def exAD_rowSys {b d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v} [CommSemiring R]
    (δ : (Fin (b + d) → Fin 2) → Q → Q) (v : Q → R) (a : ℕ) : cubAL_StateSys b (Q → R) R where
  trans ε u := u ᵥ* exAD_transfer R δ ε
  out u := u ⬝ᵥ (exAD_transfer R δ (0 : Fin b → Fin 2) ^ a *ᵥ v)

/-- Expansion of the matrix product: after reading `L` digit vectors of `n` from the row vector
`u`, pairing with a column vector `g` sums `g` over the states reached by all summed tuples
`x ∈ {0, …, 2^L - 1}^d`. -/
theorem exAD_rowSys_run_dot {b d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (b + d) → Fin 2) → Q → Q) (v : Q → R) (a L : ℕ)
    (n : Fin b → ℕ) (u g : Q → R) :
    cubAL_run (exAD_rowSys δ v a).trans L n u ⬝ᵥ g =
      ∑ q, u q * ∑ x ∈ cubAM_box d L, g (cubAL_run δ L (Fin.append n x) q) := by
  induction L generalizing n u with
  | zero =>
    have hbox : cubAM_box d 0 = {fun _ ↦ 0} := by
      ext x
      simp only [cubAM_mem_box, pow_zero, Nat.lt_one_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    simp [hbox, cubAL_run, dotProduct]
  | succ L ih =>
    change cubAL_run (exAD_rowSys δ v a).trans L (cubAL_half n)
      (u ᵥ* exAD_transfer R δ (cubAL_digit n)) ⬝ᵥ g = _
    rw [ih]
    have key : ∀ q, ∑ x ∈ cubAM_box d (L + 1), g (cubAL_run δ (L + 1) (Fin.append n x) q) =
        (exAD_transfer R δ (cubAL_digit n) *ᵥ
          fun q' ↦ ∑ x ∈ cubAM_box d L, g (cubAL_run δ L (Fin.append (cubAL_half n) x) q')) q := by
      intro q
      rw [exAD_transfer_mulVec, cubAM_sum_box_succ]
      refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [cubAL_run, exAD_half_append, exAD_digit_append, cubAL_half_two_mul_add,
        cubAL_digit_two_mul_add]
    simp only [key]
    exact (dotProduct_mulVec u _ _).symm

/-- Reading `L` digit vectors `ε_0, …, ε_{L-1}` of `n` multiplies the row vector by
`T_{ε_0} ⋯ T_{ε_{L-1}}` (`cubAM_word L n` lists the digit vectors of `n`). -/
theorem exAD_rowSys_run_eq_prod {b d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (b + d) → Fin 2) → Q → Q) (v : Q → R) (a L : ℕ)
    (n : Fin b → ℕ) (u : Q → R) :
    cubAL_run (exAD_rowSys δ v a).trans L n u =
      u ᵥ* (List.ofFn fun i : Fin L ↦ exAD_transfer R δ (cubAM_word L n i)).prod := by
  induction L generalizing n u with
  | zero => simp [cubAL_run]
  | succ L ih =>
    change cubAL_run (exAD_rowSys δ v a).trans L (cubAL_half n)
      (u ᵥ* exAD_transfer R δ (cubAL_digit n)) = _
    rw [ih, vecMul_vecMul, List.ofFn_succ, List.prod_cons]
    simp only [cubAM_word_succ_zero, cubAM_word_succ_succ]

/-- The word of the zero tuple consists of zero digit vectors. -/
theorem exAD_word_zero {b : ℕ} (a : ℕ) (i : Fin a) :
    cubAM_word a (fun _ : Fin b ↦ 0) i = 0 := by
  funext j
  exact Fin.ext (by simp [cubAM_word, cubAL_digit])

/-- The output of the row-vector system after reading the `ℓ` digit vectors of `n` (all
`n_j < 2^ℓ`) from the row vector `u` sums the output vector `v` over the states reached by all
summed tuples in the box `{0, …, 2^{ℓ+a} - 1}^d`: the `a` padding factors `T_0` read `a` zero
digit vectors of the retained indices. -/
theorem exAD_row_out_run {b d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (b + d) → Fin 2) → Q → Q) (v : Q → R) (a ℓ : ℕ)
    (n : Fin b → ℕ) (hn : ∀ j, n j < 2 ^ ℓ) (u : Q → R) :
    (exAD_rowSys δ v a).out (cubAL_run (exAD_rowSys δ v a).trans ℓ n u) =
      ∑ q, u q * ∑ x ∈ cubAM_box d (ℓ + a), v (cubAL_run δ (ℓ + a) (Fin.append n x) q) := by
  have hpow : ∀ s : Q → R, s ᵥ* exAD_transfer R δ (0 : Fin b → Fin 2) ^ a =
      cubAL_run (exAD_rowSys δ v a).trans a (fun _ ↦ 0) s := by
    intro s
    rw [exAD_rowSys_run_eq_prod]
    congr 1
    simp only [exAD_word_zero, List.ofFn_const, List.prod_replicate]
  have hdiv : (fun j ↦ n j / 2 ^ ℓ) = fun _ ↦ 0 :=
    funext fun j ↦ Nat.div_eq_of_lt (hn j)
  rw [← exAD_rowSys_run_dot δ v a (ℓ + a) n u v, cubAL_run_add _ ℓ a, hdiv, ← hpow]
  exact dotProduct_mulVec _ _ _

/-! ### The fibre sum and the bounded-sum system -/

/-- The bounded fibre sum with several retained indices,
`f(n) = ∑_{x : P(n, x)} w(n, x)` for `n ∈ ℕ^b`, the sum over the summed indices `x ∈ ℕ^d`
(paper, tex 4085); a `finsum`, which is the sum over the fibre whenever the fibre is finite. -/
noncomputable def exAD_fibreSum {b d : ℕ} {R : Type v} [AddCommMonoid R]
    (P : (Fin (b + d) → ℕ) → Prop) (w : (Fin (b + d) → ℕ) → R) (n : Fin b → ℕ) : R :=
  ∑ᶠ x ∈ {x : Fin d → ℕ | P (Fin.append n x)}, w (Fin.append n x)

/-- If the fibre of `n` lies in the box `{0, …, 2^L - 1}^d`, the fibre sum is the box sum of the
weights of the selected tuples. -/
theorem exAD_fibreSum_eq_box {b d : ℕ} {R : Type v} [AddCommMonoid R]
    (P : (Fin (b + d) → ℕ) → Prop) [DecidablePred P] (w : (Fin (b + d) → ℕ) → R)
    (n : Fin b → ℕ) (L : ℕ) (h : ∀ x : Fin d → ℕ, P (Fin.append n x) → ∀ i, x i < 2 ^ L) :
    exAD_fibreSum P w n =
      ∑ x ∈ cubAM_box d L, if P (Fin.append n x) then w (Fin.append n x) else 0 := by
  have hset : {x : Fin d → ℕ | P (Fin.append n x)} =
      ↑((cubAM_box d L).filter fun x ↦ P (Fin.append n x)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, cubAM_mem_box]
    exact ⟨fun hx ↦ ⟨h x hx, hx⟩, fun hx ↦ hx.2⟩
  rw [exAD_fibreSum, hset, finsum_mem_coe_finset, Finset.sum_filter]

/-- The bounded-sum system with several retained indices: the row-vector system of the joint
system of the weight system and the selector system, with output vector the joint output and `a`
final padding digits. -/
def exAD_sumSys {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw] [Fintype Sr]
    [DecidableEq Sr] {R : Type v} [CommSemiring R] (sysw : cubAL_StateSys (b + d) Sw R)
    (sysS : cubAL_StateSys (b + d) Sr Bool) (a : ℕ) : cubAL_StateSys b (Sw × Sr → R) R :=
  exAD_rowSys (cubAM_jointSys sysw sysS).trans (cubAM_jointSys sysw sysS).out a

/-- Under the fibre bound `x_i ≤ C (1 + ∑_j n_j)` and `C (b + 1) < 2^a`, the fibre of a tuple
`n` with all `n_j < 2^ℓ` lies in the box `{0, …, 2^{ℓ+a} - 1}^d` (paper, tex 4085: common binary
length `ℓ` and extra padding `a` with `2^a > C (b + 1)`). -/
theorem exAD_fibre_lt_box {b d : ℕ} {P : (Fin (b + d) → ℕ) → Prop} (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) (ℓ : ℕ) (n : Fin b → ℕ) (hn : ∀ j, n j < 2 ^ ℓ)
    (x : Fin d → ℕ) (hx : P (Fin.append n x)) (i : Fin d) : x i < 2 ^ (ℓ + a) := by
  calc x i ≤ C * (1 + ∑ j, n j) := hC n x hx i
    _ ≤ C * ((b + 1) * 2 ^ ℓ) := Nat.mul_le_mul_left C (exAD_one_add_sum_le n ℓ hn)
    _ = C * (b + 1) * 2 ^ ℓ := (mul_assoc _ _ _).symm
    _ < 2 ^ a * 2 ^ ℓ := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = 2 ^ (ℓ + a) := by rw [pow_add, mul_comm]

/-- Bounded summation with several retained indices, system level (paper, tex 4085). Let `sysw`
produce `w` from `sw` and the selector system `sysS` produce the truth values of `P` from `sr`.
If every `(n, x)` with `P (n, x)` has `x_i ≤ C (1 + ∑_j n_j)` and `C (b + 1) < 2^a`, then the
bounded-sum system produces `n ↦ f(n) = ∑_{x : P(n, x)} w(n, x)` from the initial row vector,
for every common word length containing the binary expansions of the `n_j` (the weighted-word
formula `f(n) = u T_{ε_0} ⋯ T_{ε_{ℓ-1}} T_0^a v` and its invariance under zero padding). -/
theorem exAD_sumSys_gen {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (b + d) Sr Bool) (sr : Sr)
    {P : (Fin (b + d) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_sumSys sysw sysS a) (cubAM_sumInit sw sr) (exAD_fibreSum P w) := by
  intro ℓ n hn
  have hbig : ∀ x ∈ cubAM_box d (ℓ + a), ∀ i,
      (Fin.append n x : Fin (b + d) → ℕ) i < 2 ^ (ℓ + a) := by
    intro x hx i
    rw [cubAM_mem_box] at hx
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact lt_of_lt_of_le (hn j) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right ℓ a))
    | right j =>
      rw [Fin.append_right]
      exact hx j
  have hfib : ∀ x : Fin d → ℕ, P (Fin.append n x) → ∀ i, x i < 2 ^ (ℓ + a) :=
    fun x hx i ↦ exAD_fibre_lt_box C hC a ha ℓ n hn x hx i
  rw [exAD_sumSys, exAD_row_out_run _ _ a ℓ n hn, exAD_fibreSum_eq_box P w n (ℓ + a) hfib,
    Fintype.sum_eq_single (sw, sr)]
  · simp only [cubAM_sumInit, Pi.single_eq_same, one_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [cubAM_jointSys, cubAL_pairSys_run]
    simp only [cubAL_pairSys]
    rw [hw _ _ (hbig x hx), hS _ _ (hbig x hx)]
    simp only [decide_eq_true_eq]
  · intro q hq
    simp [cubAM_sumInit, Pi.single_eq_of_ne hq]

/-- The weighted-word formula with several retained indices (paper, tex 4085): with
`T_ε = exAD_transfer R δ ε` for the joint transition `δ`, `v` the joint output, `u` the initial
row vector, and `ε_0, …, ε_{ℓ-1}` the digit vectors of `n` at ANY common word length `ℓ`
containing the binary expansions of the `n_j` (invariance under extra zero padding),
`f(n) = u T_{ε_0} ⋯ T_{ε_{ℓ-1}} T_0^a v`. -/
theorem exAD_fibreSum_eq_word {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw]
    [DecidableEq Sw] [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (b + d) Sr Bool) (sr : Sr)
    {P : (Fin (b + d) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) (ℓ : ℕ) (n : Fin b → ℕ) (hn : ∀ j, n j < 2 ^ ℓ) :
    exAD_fibreSum P w n =
      cubAM_sumInit sw sr ⬝ᵥ
        (((List.ofFn fun i : Fin ℓ ↦
            exAD_transfer R (cubAM_jointSys sysw sysS).trans (cubAM_word ℓ n i)).prod *
          exAD_transfer R (cubAM_jointSys sysw sysS).trans (0 : Fin b → Fin 2) ^ a) *ᵥ
          (cubAM_jointSys sysw sysS).out) := by
  have h := exAD_sumSys_gen sysw sw hw sysS sr hS C hC a ha ℓ n hn
  rw [exAD_sumSys] at h
  change (exAD_rowSys _ _ a).out
    (cubAL_run (exAD_rowSys _ _ a).trans ℓ n _) = exAD_fibreSum P w n at h
  rw [← h, exAD_rowSys_run_eq_prod]
  change (_ ᵥ* _) ⬝ᵥ (_ *ᵥ _) = _
  rw [← dotProduct_mulVec, mulVec_mulVec]

/-- The sections of the fibre sum (paper, tex 4085: the orbit of the initial row vector under
the `2^b` matrices constructs the joint kernel): for `e ≥ 0` and `r ∈ {0, …, 2^e - 1}^b`,
`n ↦ f(2^e n + r)` is computed by the same system from the row vector
`u_r = u T_{ρ_0} ⋯ T_{ρ_{e-1}}` (`ρ_i` the digit vectors of `r`), for every common word length
containing the binary expansions of the `n_j`. -/
theorem exAD_fibreSum_section {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw]
    [DecidableEq Sw] [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (b + d) Sr Bool) (sr : Sr)
    {P : (Fin (b + d) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) (e : ℕ) (r : Fin b → ℕ) (hr : ∀ j, r j < 2 ^ e) (ℓ : ℕ)
    (n : Fin b → ℕ) (hn : ∀ j, n j < 2 ^ ℓ) :
    exAD_fibreSum P w (fun j ↦ 2 ^ e * n j + r j) =
      (exAD_sumSys sysw sysS a).out
        (cubAL_run (exAD_sumSys sysw sysS a).trans ℓ n
          (cubAM_sumInit sw sr ᵥ*
            (List.ofFn fun i : Fin e ↦
              exAD_transfer R (cubAM_jointSys sysw sysS).trans (cubAM_word e r i)).prod)) := by
  have hlt : ∀ j, 2 ^ e * n j + r j < 2 ^ (e + ℓ) := by
    intro j
    have h1 := hr j
    have h2 := hn j
    calc 2 ^ e * n j + r j < 2 ^ e * (n j + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ 2 ^ e * 2 ^ ℓ := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (e + ℓ) := (pow_add _ _ _).symm
  have h := exAD_sumSys_gen sysw sw hw sysS sr hS C hC a ha (e + ℓ)
    (fun j ↦ 2 ^ e * n j + r j) hlt
  rw [cubAL_run_shift (exAD_sumSys sysw sysS a).trans e ℓ n r hr (cubAM_sumInit sw sr)] at h
  have hr2 : cubAL_run (exAD_sumSys sysw sysS a).trans e r (cubAM_sumInit sw sr) =
      cubAM_sumInit sw sr ᵥ* (List.ofFn fun i : Fin e ↦
        exAD_transfer R (cubAM_jointSys sysw sysS).trans (cubAM_word e r i)).prod :=
    exAD_rowSys_run_eq_prod _ _ a e r _
  rw [← hr2]
  exact h.symm

/-- Bounded summation with several retained indices, kernel level: under the hypotheses of
`exAD_sumSys_gen` with a finite output ring, the fibre sum has a finite joint binary kernel with
at most `|R|^{|Sw| |Sr|}` elements. -/
theorem exAD_fibreSum_isAuto_of_gen {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw]
    [DecidableEq Sw] [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R] [Fintype R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (b + d) Sr Bool) (sr : Sr)
    {P : (Fin (b + d) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j)) :
    cubAL_IsAuto (exAD_fibreSum P w) ∧
      (cubAL_kernel (exAD_fibreSum P w)).ncard ≤
        Fintype.card R ^ (Fintype.card Sw * Fintype.card Sr) := by
  have hg := exAD_sumSys_gen sysw sw hw sysS sr hS C hC (C * (b + 1)) Nat.lt_two_pow_self
  refine ⟨cubAL_isAuto_of_gen _ _ hg, ?_⟩
  have h := cubAL_kernel_ncard_le _ _ hg
  rwa [Nat.card_eq_fintype_card, cubAM_sumSys_card] at h

/-- Bounded summation with several retained indices for an automatic weight: if `w` has a finite
binary kernel, the selector system `sysS` is finite and produces the truth values of `P`, and
the fibres satisfy `x_i ≤ C (1 + ∑_j n_j)`, then the fibre sum has a finite joint binary kernel
with at most `|R|^{|K₂(w)| |Sr|}` elements (the weight system is the kernel system of `w`). -/
theorem exAD_fibreSum_isAuto {b d : ℕ} {Sr : Type w} [Fintype Sr] [DecidableEq Sr] {R : Type v}
    [CommSemiring R] [Fintype R] {w : (Fin (b + d) → ℕ) → R} (hw : cubAL_IsAuto w)
    (sysS : cubAL_StateSys (b + d) Sr Bool) (sr : Sr) {P : (Fin (b + d) → ℕ) → Prop}
    [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j)) :
    cubAL_IsAuto (exAD_fibreSum P w) ∧
      (cubAL_kernel (exAD_fibreSum P w)).ncard ≤
        Fintype.card R ^ ((cubAL_kernel w).ncard * Fintype.card Sr) := by
  classical
  have : Fintype ↥(cubAL_kernel w) := hw.fintype
  obtain ⟨h1, h2⟩ := exAD_fibreSum_isAuto_of_gen (w := w) (cubAL_kernelSys w)
    ⟨w, cubAL_self_mem_kernel w⟩ (cubAL_kernelSys_gen w _) sysS sr hS C hC
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-! ### The padding-invariant subsystem of reachable row vectors -/

/-- Deleting unreachable states gives a padding-invariant system (generic form, for the
effectivity convention of the campaign): if a finite system `sys` produces `f` from `s₀`, the
subsystem `cubAO_reachSys sys s₀` of the states reachable from `s₀` produces `f`, satisfies
`out (trans 0 s) = out s` for every state, and has at most as many states as `sys`. -/
theorem exAD_reachSys_spec {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s₀ f) :
    cubAL_Gen (cubAO_reachSys sys s₀) (cubAO_reachInit sys s₀) f ∧
      cubAL_PadInv (cubAO_reachSys sys s₀) ∧ Nat.card (cubAO_Reach sys s₀) ≤ Nat.card S :=
  ⟨cubAO_reachSys_gen sys s₀ hf, cubAO_reachSys_padInv sys s₀ hf, cubAO_Reach_card_le sys s₀⟩

/-- The row vectors in the orbit of the initial row vector under the `2^b` transfer matrices
(the reachable states of the bounded-sum system, `cubAO_Reach`). -/
abbrev exAD_SumReach {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) (sysS : cubAL_StateSys (b + d) Sr Bool)
    (sr : Sr) (a : ℕ) : Type (max u v w) :=
  cubAO_Reach (exAD_sumSys sysw sysS a) (cubAM_sumInit sw sr)

/-- The bounded-sum system restricted to the orbit of the initial row vector. -/
def exAD_sumReachSys {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) (sysS : cubAL_StateSys (b + d) Sr Bool)
    (sr : Sr) (a : ℕ) : cubAL_StateSys b (exAD_SumReach sysw sw sysS sr a) R :=
  cubAO_reachSys (exAD_sumSys sysw sysS a) (cubAM_sumInit sw sr)

/-- The initial row vector as a state of the restricted system. -/
def exAD_sumReachInit {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) (sysS : cubAL_StateSys (b + d) Sr Bool)
    (sr : Sr) (a : ℕ) : exAD_SumReach sysw sw sysS sr a :=
  cubAO_reachInit (exAD_sumSys sysw sysS a) (cubAM_sumInit sw sr)

/-- The restricted bounded-sum system produces the fibre sum, is zero-digit padding-invariant
(`out (trans 0 s) = out s` for every state: every reachable row vector represents a binary
section of the fibre sum), and has at most `|R|^{|Sw| |Sr|}` states. -/
theorem exAD_sumReachSys_spec {b d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw]
    [DecidableEq Sw] [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R] [Fintype R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (b + d) Sr Bool) (sr : Sr)
    {P : (Fin (b + d) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), P (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_sumReachSys sysw sw sysS sr a) (exAD_sumReachInit sysw sw sysS sr a)
        (exAD_fibreSum P w) ∧
      cubAL_PadInv (exAD_sumReachSys sysw sw sysS sr a) ∧
      Nat.card (exAD_SumReach sysw sw sysS sr a) ≤
        Fintype.card R ^ (Fintype.card Sw * Fintype.card Sr) := by
  have hg := exAD_sumSys_gen sysw sw hw sysS sr hS C hC a ha
  refine ⟨cubAO_reachSys_gen _ _ hg, cubAO_reachSys_padInv _ _ hg, ?_⟩
  have h := cubAO_Reach_card_le (exAD_sumSys sysw sysS a) (cubAM_sumInit sw sr)
  rwa [Nat.card_eq_fintype_card (α := Sw × Sr → R), cubAM_sumSys_card] at h

end Ising3D
