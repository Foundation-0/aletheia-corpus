import Ising.PaperII.Automata.TransitionSystems.SysOps

/-!
# Bounded fibre sums: transfer matrices and the row-vector system

Stage AM, part 3: the construction in the proof of Theorem `mod:thm-affine-sums`
(`manuscript/cubic_ising_ams.tex`, tex 2676-2754), for an arbitrary finite selector system.

Index tuples of `ℕ^{1+d}` are written `Fin.cons n x` with `n : ℕ` (the main index) and
`x : Fin d → ℕ` (the auxiliary indices). Let `sysw` be a finite system producing a weight
`w : ℕ^{1+d} → R` and `sysS` a finite system with Boolean output producing the truth values of a
predicate `P` on `ℕ^{1+d}`.

* `cubAM_fibreSum P w n = ∑ᶠ x ∈ {x | P (n, x)}, w (n, x)` is the fibre sum `f(n)`.
* `cubAM_jointSys sysw sysS`: the product system; its output is the weight output in an
  accepting state and `0` in a rejecting state (the column vector `v`).
* `cubAM_transfer R δ b`: the transfer matrix `T_b(q, q') = #{η ∈ {0,1}^d : δ(q, (b, η)) = q'}`,
  a count reduced to `R`.
* `cubAM_rowSys δ v a`: the row-vector system on `ℕ^1`: states are row vectors `u : Q → R`, the
  digit `b` acts by `u ↦ u T_b`, and the output is `u T_0^a v`.
* `cubAM_sumSys sysw sysS a` with initial row `cubAM_sumInit sw sr` (the indicator of the initial
  joint state) produces `n ↦ f(n)` (`cubAM_sumSys_gen`) as soon as `C < 2^a` for a fibre bound
  `x_i ≤ C (n + 1)`; this includes the matrix-word formula
  `f(n) = u T_{b_0} ⋯ T_{b_{ℓ(n)-1}} T_0^a v` (`cubAM_fibreSum_eq_word`) and its zero-extension
  invariance.
* `cubAM_fibreSum_isAuto_of_gen`, `cubAM_fibreSum_isAuto`: the finite binary kernel, with at most
  `|R|^{|Q|}` elements.
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v w

/-! ### Boxes and digits of index tuples -/

/-- The box `{0, …, 2^L - 1}^d` of the index tuples whose entries fit in `L` binary digits. -/
def cubAM_box (d L : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (2 ^ L)

/-- Membership in the box `{0, …, 2^L - 1}^d`. -/
theorem cubAM_mem_box {d L : ℕ} {x : Fin d → ℕ} : x ∈ cubAM_box d L ↔ ∀ i, x i < 2 ^ L := by
  simp [cubAM_box, Fintype.mem_piFinset]

/-- Splitting the box `{0, …, 2^{L+1} - 1}^d` by the least significant digit vector:
`x = 2y + η` with `η ∈ {0,1}^d` and `y` in the box `{0, …, 2^L - 1}^d`. -/
theorem cubAM_sum_box_succ {d L : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin d → ℕ) → M) :
    ∑ x ∈ cubAM_box d (L + 1), F x =
      ∑ η : Fin d → Fin 2, ∑ y ∈ cubAM_box d L, F (fun i ↦ 2 * y i + (η i : ℕ)) := by
  rw [← Finset.sum_product (s := Finset.univ) (t := cubAM_box d L)
    (f := fun p : (Fin d → Fin 2) × (Fin d → ℕ) ↦ F (fun i ↦ 2 * p.2 i + (p.1 i : ℕ)))]
  refine Finset.sum_nbij' (fun x ↦ (cubAL_digit x, cubAL_half x))
    (fun p i ↦ 2 * p.2 i + (p.1 i : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_univ, true_and, cubAM_mem_box] at hx ⊢
    intro i
    have := hx i
    simp only [cubAL_half, pow_succ] at this ⊢
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, cubAM_mem_box] at hp ⊢
    intro i
    have h1 := hp i
    have h2 := (p.1 i).isLt
    rw [pow_succ]
    omega
  · intro x _
    exact cubAL_two_mul_half_add_digit x
  · intro p _
    exact Prod.ext (cubAL_digit_two_mul_add p.2 p.1) (cubAL_half_two_mul_add p.2 p.1)
  · intro x _
    simp only
    rw [cubAL_two_mul_half_add_digit]

/-- The least significant binary digit `n mod 2` of a natural number, as an element of `Fin 2`. -/
def cubAM_lowBit (n : ℕ) : Fin 2 :=
  ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The binary digit `b_i = ⌊n / 2^i⌋ mod 2` of a natural number. -/
def cubAM_bit (n : ℕ) (i : ℕ) : Fin 2 :=
  cubAM_lowBit (n / 2 ^ i)

/-- The least significant digit vector of `(n, x)` is `(n mod 2, x mod 2)`. -/
theorem cubAM_digit_cons {d : ℕ} (n : ℕ) (x : Fin d → ℕ) :
    cubAL_digit (Fin.cons n x : Fin (d + 1) → ℕ) = Fin.cons (cubAM_lowBit n) (cubAL_digit x) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [cubAL_digit, cubAM_lowBit]
  · simp [cubAL_digit]

/-- Removing the least significant digit vector of `(n, x)` gives `(⌊n/2⌋, ⌊x/2⌋)`. -/
theorem cubAM_half_cons {d : ℕ} (n : ℕ) (x : Fin d → ℕ) :
    cubAL_half (Fin.cons n x : Fin (d + 1) → ℕ) = Fin.cons (n / 2) (cubAL_half x) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [cubAL_half]
  · simp [cubAL_half]

/-! ### Transfer matrices -/

/-- The transfer matrix of a deterministic transition `δ` on digit vectors of `ℕ^{1+d}` for the
digit `b` of the main index: `T_b(q, q') = #{η ∈ {0,1}^d : δ(q, (b, η)) = q'}`, the integer count
reduced to `R` (paper, proof of Theorem `mod:thm-affine-sums`, tex 2704-2711). -/
def cubAM_transfer {d : ℕ} {Q : Type u} [DecidableEq Q] (R : Type v) [Semiring R]
    (δ : (Fin (d + 1) → Fin 2) → Q → Q) (b : Fin 2) : Matrix Q Q R :=
  fun q q' ↦ ((Finset.univ.filter fun η : Fin d → Fin 2 ↦ δ (Fin.cons b η) q = q').card : R)

/-- Multiplication by `T_b` sums over the next digits of the auxiliary indices while fixing the
next digit of the main index: `(T_b g)(q) = ∑_η g(δ(q, (b, η)))`. -/
theorem cubAM_transfer_mulVec {d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (d + 1) → Fin 2) → Q → Q) (b : Fin 2) (g : Q → R) (q : Q) :
    (cubAM_transfer R δ b *ᵥ g) q = ∑ η : Fin d → Fin 2, g (δ (Fin.cons b η) q) := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun η : Fin d → Fin 2 ↦ δ (Fin.cons b η) q) g]
  simp only [mulVec, dotProduct, cubAM_transfer, Finset.sum_const, nsmul_eq_mul]

/-! ### The row-vector system -/

/-- The row-vector system of a deterministic transition `δ` on `ℕ^{1+d}` with output vector `v`
and `a` final padding digits: the states are the row vectors `u : Q → R`, the digit `b` of the
main index acts by `u ↦ u T_b`, and the output of `u` is `u T_0^a v` (paper, tex 2745-2753). -/
def cubAM_rowSys {d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v} [CommSemiring R]
    (δ : (Fin (d + 1) → Fin 2) → Q → Q) (v : Q → R) (a : ℕ) : cubAL_StateSys 1 (Q → R) R where
  trans ε u := u ᵥ* cubAM_transfer R δ (ε 0)
  out u := u ⬝ᵥ (cubAM_transfer R δ 0 ^ a *ᵥ v)

/-- Expansion of the matrix product: after reading `L` digits of `n` from the row vector `u`,
pairing with a column vector `g` sums `g` over the states reached by all auxiliary tuples
`x ∈ {0, …, 2^L - 1}^d` (paper, tex 2723-2731). -/
theorem cubAM_rowSys_run_dot {d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (d + 1) → Fin 2) → Q → Q) (v : Q → R) (a L n : ℕ)
    (u g : Q → R) :
    cubAL_run (cubAM_rowSys δ v a).trans L (fun _ ↦ n) u ⬝ᵥ g =
      ∑ q, u q * ∑ x ∈ cubAM_box d L, g (cubAL_run δ L (Fin.cons n x) q) := by
  induction L generalizing n u with
  | zero =>
    have hbox : cubAM_box d 0 = {fun _ ↦ 0} := by
      ext x
      simp only [cubAM_mem_box, pow_zero, Nat.lt_one_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
    simp [hbox, cubAL_run, dotProduct]
  | succ L ih =>
    change cubAL_run (cubAM_rowSys δ v a).trans L (fun _ ↦ n / 2)
      (u ᵥ* cubAM_transfer R δ (cubAM_lowBit n)) ⬝ᵥ g = _
    rw [ih]
    have key : ∀ q, ∑ x ∈ cubAM_box d (L + 1), g (cubAL_run δ (L + 1) (Fin.cons n x) q) =
        (cubAM_transfer R δ (cubAM_lowBit n) *ᵥ
          fun q' ↦ ∑ x ∈ cubAM_box d L, g (cubAL_run δ L (Fin.cons (n / 2) x) q')) q := by
      intro q
      rw [cubAM_transfer_mulVec, cubAM_sum_box_succ]
      refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [cubAL_run, cubAM_half_cons, cubAM_digit_cons, cubAL_half_two_mul_add,
        cubAL_digit_two_mul_add]
    simp only [key]
    exact (dotProduct_mulVec u _ _).symm

/-- Reading `L` digits `b_0, …, b_{L-1}` of `n` multiplies the row vector by
`T_{b_0} ⋯ T_{b_{L-1}}`. -/
theorem cubAM_rowSys_run_eq_prod {d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (d + 1) → Fin 2) → Q → Q) (v : Q → R) (a L n : ℕ) (u : Q → R) :
    cubAL_run (cubAM_rowSys δ v a).trans L (fun _ ↦ n) u =
      u ᵥ* (List.ofFn fun i : Fin L ↦ cubAM_transfer R δ (cubAM_bit n i)).prod := by
  induction L generalizing n u with
  | zero => simp [cubAL_run]
  | succ L ih =>
    change cubAL_run (cubAM_rowSys δ v a).trans L (fun _ ↦ n / 2)
      (u ᵥ* cubAM_transfer R δ (cubAM_lowBit n)) = _
    rw [ih, vecMul_vecMul, List.ofFn_succ, List.prod_cons]
    have h0 : cubAM_bit n ((0 : Fin (L + 1)) : ℕ) = cubAM_lowBit n := by
      simp [cubAM_bit]
    have hs : ∀ i : Fin L, cubAM_bit n ((i.succ : Fin (L + 1)) : ℕ) = cubAM_bit (n / 2) i := by
      intro i
      simp only [cubAM_bit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    simp only [h0, hs]

/-- The output of the row-vector system after reading the `ℓ` digits of `n < 2^ℓ` from the row
vector `u` sums the output vector `v` over the states reached by all auxiliary tuples in the box
`{0, …, 2^{ℓ+a} - 1}^d`: the `a` padding factors `T_0` read `a` zero digits of the main index. -/
theorem cubAM_row_out_run {d : ℕ} {Q : Type u} [Fintype Q] [DecidableEq Q] {R : Type v}
    [CommSemiring R] (δ : (Fin (d + 1) → Fin 2) → Q → Q) (v : Q → R) (a ℓ n : ℕ)
    (hn : n < 2 ^ ℓ) (u : Q → R) :
    (cubAM_rowSys δ v a).out (cubAL_run (cubAM_rowSys δ v a).trans ℓ (fun _ ↦ n) u) =
      ∑ q, u q * ∑ x ∈ cubAM_box d (ℓ + a), v (cubAL_run δ (ℓ + a) (Fin.cons n x) q) := by
  have hpow : ∀ s : Q → R, s ᵥ* cubAM_transfer R δ 0 ^ a =
      cubAL_run (cubAM_rowSys δ v a).trans a (fun _ ↦ 0) s := by
    intro s
    rw [cubAM_rowSys_run_eq_prod]
    congr 1
    have hb : ∀ i : Fin a, cubAM_bit 0 i = 0 := fun i ↦ Fin.ext (by simp [cubAM_bit, cubAM_lowBit])
    simp only [hb, List.ofFn_const, List.prod_replicate]
  rw [← cubAM_rowSys_run_dot δ v a (ℓ + a) n u v, cubAL_run_add _ ℓ a, Nat.div_eq_of_lt hn,
    ← hpow]
  exact dotProduct_mulVec _ _ _

/-! ### The joint system and the fibre sum -/

/-- The product of a weight system and a selector system: both read the same digit vector; the
output is the weight output in an accepting state and `0` in a rejecting state (paper, tex
2700-2703). -/
def cubAM_jointSys {d : ℕ} {Sw : Type u} {Sr : Type w} {R : Type v} [Zero R]
    (sysw : cubAL_StateSys d Sw R) (sysS : cubAL_StateSys d Sr Bool) :
    cubAL_StateSys d (Sw × Sr) R :=
  cubAL_pairSys sysw sysS fun y b ↦ if b then y else 0

/-- The bounded fibre sum `f(n) = ∑_{x : P(n, x)} w(n, x)` over the auxiliary indices
`x ∈ ℕ^d` (paper, Theorem `mod:thm-affine-sums`, tex 2690-2693); a `finsum`, which is the sum
over the fibre whenever the fibre is finite. -/
noncomputable def cubAM_fibreSum {d : ℕ} {R : Type v} [AddCommMonoid R]
    (P : (Fin (d + 1) → ℕ) → Prop) (w : (Fin (d + 1) → ℕ) → R) (n : ℕ) : R :=
  ∑ᶠ x ∈ {x : Fin d → ℕ | P (Fin.cons n x)}, w (Fin.cons n x)

/-- If the fibre of `n` lies in the box `{0, …, 2^L - 1}^d`, the fibre sum is the box sum of the
weights of the selected tuples. -/
theorem cubAM_fibreSum_eq_box {d : ℕ} {R : Type v} [AddCommMonoid R]
    (P : (Fin (d + 1) → ℕ) → Prop) [DecidablePred P] (w : (Fin (d + 1) → ℕ) → R) (n L : ℕ)
    (h : ∀ x : Fin d → ℕ, P (Fin.cons n x) → ∀ i, x i < 2 ^ L) :
    cubAM_fibreSum P w n =
      ∑ x ∈ cubAM_box d L, if P (Fin.cons n x) then w (Fin.cons n x) else 0 := by
  have hset : {x : Fin d → ℕ | P (Fin.cons n x)} =
      ↑((cubAM_box d L).filter fun x ↦ P (Fin.cons n x)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, cubAM_mem_box]
    exact ⟨fun hx ↦ ⟨h x hx, hx⟩, fun hx ↦ hx.2⟩
  rw [cubAM_fibreSum, hset, finsum_mem_coe_finset, Finset.sum_filter]

/-- The bounded-sum system: the row-vector system of the joint system, with output vector the
joint output and `a` final padding digits (paper, tex 2696-2754). -/
def cubAM_sumSys {d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw] [Fintype Sr]
    [DecidableEq Sr] {R : Type v} [CommSemiring R] (sysw : cubAL_StateSys (d + 1) Sw R)
    (sysS : cubAL_StateSys (d + 1) Sr Bool) (a : ℕ) : cubAL_StateSys 1 (Sw × Sr → R) R :=
  cubAM_rowSys (cubAM_jointSys sysw sysS).trans (cubAM_jointSys sysw sysS).out a

/-- The initial row vector `u`: one in the initial joint state `(sw, sr)`, zero elsewhere. -/
def cubAM_sumInit {Sw : Type u} {Sr : Type w} [DecidableEq Sw] [DecidableEq Sr] {R : Type v}
    [CommSemiring R] (sw : Sw) (sr : Sr) : Sw × Sr → R :=
  Pi.single (sw, sr) 1

/-- Bounded summation, system level (paper, Theorem `mod:thm-affine-sums`, proof, tex
2696-2754). Let `sysw` produce `w` from `sw` and the selector system `sysS` produce the truth
values of `P` from `sr`. If every `(n, x)` with `P (n, x)` has `x_i ≤ C (n + 1)` and `C < 2^a`,
then the bounded-sum system produces `n ↦ f(n) = ∑_{x : P(n, x)} w(n, x)` from the initial row
vector, for every word length containing the binary expansion of `n` (the matrix-word formula
`f(n) = u T_{b_0} ⋯ T_{b_{ℓ-1}} T_0^a v` and its zero-extension invariance). -/
theorem cubAM_sumSys_gen {d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (d + 1) Sr Bool) (sr : Sr)
    {P : (Fin (d + 1) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ) (hC : ∀ n x, P (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (a : ℕ) (ha : C < 2 ^ a) :
    cubAL_Gen (cubAM_sumSys sysw sysS a) (cubAM_sumInit sw sr)
      (cubAL_ofSeq (cubAM_fibreSum P w)) := by
  intro ℓ n' hn'
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, n' = fun _ ↦ n :=
    ⟨n' 0, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
  have hnℓ : n < 2 ^ ℓ := hn' 0
  have hbig : ∀ x ∈ cubAM_box d (ℓ + a), ∀ i,
      (Fin.cons n x : Fin (d + 1) → ℕ) i < 2 ^ (ℓ + a) := by
    intro x hx i
    rw [cubAM_mem_box] at hx
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      calc n < 2 ^ ℓ := hnℓ
        _ ≤ 2 ^ (ℓ + a) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right ℓ a)
    · simp only [Fin.cons_succ]
      exact hx j
  have hfib : ∀ x : Fin d → ℕ, P (Fin.cons n x) → ∀ i, x i < 2 ^ (ℓ + a) := by
    intro x hx i
    have h1 := hC n x hx i
    have h2 : n + 1 ≤ 2 ^ ℓ := hnℓ
    calc x i ≤ C * (n + 1) := h1
      _ ≤ C * 2 ^ ℓ := Nat.mul_le_mul_left C h2
      _ < 2 ^ a * 2 ^ ℓ := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2 ^ (ℓ + a) := by rw [pow_add, mul_comm]
  rw [cubAM_sumSys]
  change _ = cubAM_fibreSum P w n
  rw [cubAM_row_out_run _ _ a ℓ n hnℓ, cubAM_fibreSum_eq_box P w n (ℓ + a) hfib,
    Fintype.sum_eq_single (sw, sr)]
  · simp only [cubAM_sumInit, Pi.single_eq_same, one_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [cubAM_jointSys, cubAL_pairSys_run]
    simp only [cubAL_pairSys]
    rw [hw _ _ (hbig x hx), hS _ _ (hbig x hx)]
    simp only [decide_eq_true_eq]
  · intro q hq
    simp [cubAM_sumInit, Pi.single_eq_of_ne hq]

/-- The matrix-word formula (paper, eq. `mod:eq-weighted-word`, tex 2718-2722): with
`T_b = cubAM_transfer R δ b` for the joint transition `δ`, `v` the joint output, `u` the initial
row vector, `ℓ(n) = Nat.size n` the binary length (`ℓ(0) = 0`) and `b_i` the binary digits of
`n`, `f(n) = u T_{b_0} ⋯ T_{b_{ℓ(n)-1}} T_0^a v`. -/
theorem cubAM_fibreSum_eq_word {d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (d + 1) Sr Bool) (sr : Sr)
    {P : (Fin (d + 1) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ) (hC : ∀ n x, P (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (a : ℕ) (ha : C < 2 ^ a)
    (n : ℕ) :
    cubAM_fibreSum P w n =
      cubAM_sumInit sw sr ⬝ᵥ
        (((List.ofFn fun i : Fin (Nat.size n) ↦
            cubAM_transfer R (cubAM_jointSys sysw sysS).trans (cubAM_bit n i)).prod *
          cubAM_transfer R (cubAM_jointSys sysw sysS).trans 0 ^ a) *ᵥ
          (cubAM_jointSys sysw sysS).out) := by
  have h := cubAM_sumSys_gen sysw sw hw sysS sr hS C hC a ha (Nat.size n) (fun _ ↦ n)
    (fun _ ↦ Nat.lt_size_self n)
  rw [cubAM_sumSys] at h
  change (cubAM_rowSys _ _ a).out
    (cubAL_run (cubAM_rowSys _ _ a).trans (Nat.size n) (fun _ ↦ n) _) = cubAM_fibreSum P w n at h
  rw [← h, cubAM_rowSys_run_eq_prod]
  change (_ ᵥ* _) ⬝ᵥ (_ *ᵥ _) = _
  rw [← dotProduct_mulVec, mulVec_mulVec]

/-- The sections of the fibre sum (paper, tex 2738-2745): for `e ≥ 0` and `0 ≤ r < 2^e`,
`n ↦ f(2^e n + r)` is computed by the same system from the row vector
`u_r = u T_{r_0} ⋯ T_{r_{e-1}}`, for every word length containing the binary expansion of `n`. -/
theorem cubAM_fibreSum_section {d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (d + 1) Sr Bool) (sr : Sr)
    {P : (Fin (d + 1) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ) (hC : ∀ n x, P (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (a : ℕ) (ha : C < 2 ^ a)
    (e r : ℕ) (hr : r < 2 ^ e) (ℓ n : ℕ) (hn : n < 2 ^ ℓ) :
    cubAM_fibreSum P w (2 ^ e * n + r) =
      (cubAM_sumSys sysw sysS a).out
        (cubAL_run (cubAM_sumSys sysw sysS a).trans ℓ (fun _ ↦ n)
          (cubAM_sumInit sw sr ᵥ*
            (List.ofFn fun i : Fin e ↦
              cubAM_transfer R (cubAM_jointSys sysw sysS).trans (cubAM_bit r i)).prod)) := by
  have hlt : 2 ^ e * n + r < 2 ^ (e + ℓ) := by
    calc 2 ^ e * n + r < 2 ^ e * (n + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ 2 ^ e * 2 ^ ℓ := Nat.mul_le_mul_left _ hn
      _ = 2 ^ (e + ℓ) := (pow_add _ _ _).symm
  have h := cubAM_sumSys_gen sysw sw hw sysS sr hS C hC a ha (e + ℓ) (fun _ ↦ 2 ^ e * n + r)
    (fun _ ↦ hlt)
  have hshift := cubAL_run_shift (cubAM_sumSys sysw sysS a).trans e ℓ (fun _ ↦ n) (fun _ ↦ r)
    (fun _ ↦ hr) (cubAM_sumInit sw sr)
  beta_reduce at hshift
  rw [hshift] at h
  have hr' : cubAL_run (cubAM_sumSys sysw sysS a).trans e (fun _ ↦ r) (cubAM_sumInit sw sr) =
      cubAM_sumInit sw sr ᵥ* (List.ofFn fun i : Fin e ↦
        cubAM_transfer R (cubAM_jointSys sysw sysS).trans (cubAM_bit r i)).prod :=
    cubAM_rowSys_run_eq_prod _ _ a e r _
  rw [← hr']
  exact h.symm

/-- The bounded-sum system has `|R|^{|Sw| |Sr|}` states (row vectors). -/
theorem cubAM_sumSys_card {Sw : Type u} {Sr : Type w} [Fintype Sw] [DecidableEq Sw] [Fintype Sr]
    [DecidableEq Sr] {R : Type v} [Fintype R] :
    Fintype.card (Sw × Sr → R) = Fintype.card R ^ (Fintype.card Sw * Fintype.card Sr) := by
  rw [Fintype.card_fun, Fintype.card_prod]

/-- Bounded summation, kernel level: under the hypotheses of `cubAM_sumSys_gen` with a finite
output ring, the fibre sum has a finite binary kernel with at most `|R|^{|Sw| |Sr|}` elements
(paper, tex 2745-2750). -/
theorem cubAM_fibreSum_isAuto_of_gen {d : ℕ} {Sw : Type u} {Sr : Type w} [Fintype Sw]
    [DecidableEq Sw] [Fintype Sr] [DecidableEq Sr] {R : Type v} [CommSemiring R] [Fintype R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysS : cubAL_StateSys (d + 1) Sr Bool) (sr : Sr)
    {P : (Fin (d + 1) → ℕ) → Prop} [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z))
    (C : ℕ) (hC : ∀ n x, P (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) :
    cubAL_IsAuto (cubAL_ofSeq (cubAM_fibreSum P w)) ∧
      (cubAL_kernel (cubAL_ofSeq (cubAM_fibreSum P w))).ncard ≤
        Fintype.card R ^ (Fintype.card Sw * Fintype.card Sr) := by
  have hg := cubAM_sumSys_gen sysw sw hw sysS sr hS C hC C Nat.lt_two_pow_self
  refine ⟨cubAL_isAuto_of_gen _ _ hg, ?_⟩
  have h := cubAL_kernel_ncard_le _ _ hg
  rwa [Nat.card_eq_fintype_card, cubAM_sumSys_card] at h

/-- Bounded summation for an automatic weight: if `w` has a finite binary kernel, the selector
system `sysS` is finite and produces the truth values of `P`, and the fibres satisfy
`x_i ≤ C (n + 1)`, then the fibre sum has a finite binary kernel with at most
`|R|^{|K₂(w)| |Sr|}` elements (the weight system is the kernel system of `w`). -/
theorem cubAM_fibreSum_isAuto {d : ℕ} {Sr : Type w} [Fintype Sr] [DecidableEq Sr] {R : Type v}
    [CommSemiring R] [Fintype R] {w : (Fin (d + 1) → ℕ) → R} (hw : cubAL_IsAuto w)
    (sysS : cubAL_StateSys (d + 1) Sr Bool) (sr : Sr) {P : (Fin (d + 1) → ℕ) → Prop}
    [DecidablePred P] (hS : cubAL_Gen sysS sr fun z ↦ decide (P z)) (C : ℕ)
    (hC : ∀ n x, P (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) :
    cubAL_IsAuto (cubAL_ofSeq (cubAM_fibreSum P w)) ∧
      (cubAL_kernel (cubAL_ofSeq (cubAM_fibreSum P w))).ncard ≤
        Fintype.card R ^ ((cubAL_kernel w).ncard * Fintype.card Sr) := by
  classical
  have : Fintype ↥(cubAL_kernel w) := hw.fintype
  obtain ⟨h1, h2⟩ := cubAM_fibreSum_isAuto_of_gen (w := w) (cubAL_kernelSys w)
    ⟨w, cubAL_self_mem_kernel w⟩ (cubAL_kernelSys_gen w _) sysS sr hS C hC
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

end Ising3D
