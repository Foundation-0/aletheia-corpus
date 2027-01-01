import Ising.PaperII.Pressure.TreeExpansion.Mayer

/-!
# Paper II, stage P2K: Cayley's count of labelled trees

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`, l.241-243, audit B.25): "for `m ≥ 2` the Prüfer
correspondence counts `m^{m-2}` labelled trees". Mathlib has no statement of this count; it is
proved here (`p2K_cayley`) by a route that uses the exponential formula of `P2KMayer.lean` instead
of the Prüfer code.

Let `c_m(u) = Σ_{A connected on m labels} u^{|E(A)|}`. Every connected graph on `m` labels has at
least `m - 1` edges, with equality exactly for trees, so `[u^{m-1}] c_m` is the number `t_m` of
labelled trees and `c_m` has no lower terms (`p2K_connPoly_coeff`). The exponential formula for one
position and a constant pair function `u` says that `P(z) = Σ_m (1 + u)^{binom(m,2)} z^m/m!` and
`S(z) = Σ_{m ≥ 1} c_m z^m/(m-1)!` satisfy `z ∂_z P = S P`. Since
`2 (1 + u) ∂_u P = (z ∂_z)² P - z ∂_z P`, it follows that

`2 (1 + u) ∂_u S = z ∂_z (z ∂_z S + S² - S)` (`p2K_flow`).

The coefficient of `u^{n-2} z^n` is the classical recursion (remove an edge of the tree)
`2 (n - 1) a_n = n Σ_{j=1}^{n-1} a_j a_{n-j}`, `a_n = t_n/(n-1)!` (`p2K_tree_rec`). The numbers
`n^{n-2}/(n-1)!` satisfy the same recursion by Abel's binomial identity (`p2K_abel`,
`p2K_abel_sum`).
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

/-! ### Abel's identity -/

/-- **Abel's binomial identity** (the coefficient of `x` in
`Σ_k binom(n,k) x (x+k)^{k-1} (y+n-k)^{n-k} = (x+y+n)^n`): for `n ≥ 1`,
`Σ_{k=1}^n binom(n,k) k^{k-1} (y + n - k)^{n-k} = n (y + n)^{n-1}` in `ℚ[y]`. Induction on `n`: the
derivatives agree by the case `n - 1`, and at `y = -n` both sides vanish (the left side is the
`n`-th finite difference of `k^{n-1}`). -/
theorem p2K_abel (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, C ((n.choose k : ℚ) * (k : ℚ) ^ (k - 1)) *
        (X + C ((n : ℚ) - k)) ^ (n - k) = C (n : ℚ) * (X + C (n : ℚ)) ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have ih := ih hn0
    -- equal derivatives
    set P : ℚ[X] := ∑ k ∈ Finset.Icc 1 (n + 1), C (((n + 1).choose k : ℚ) * (k : ℚ) ^ (k - 1)) *
        (X + C (((n + 1 : ℕ) : ℚ) - k)) ^ (n + 1 - k) with hP
    set Q : ℚ[X] := C ((n + 1 : ℕ) : ℚ) * (X + C ((n + 1 : ℕ) : ℚ)) ^ (n + 1 - 1) with hQ
    have hder : derivative P = derivative Q := by
      have h1 : derivative P = C ((n + 1 : ℕ) : ℚ) * ((∑ k ∈ Finset.Icc 1 n,
          C ((n.choose k : ℚ) * (k : ℚ) ^ (k - 1)) * (X + C ((n : ℚ) - k)) ^ (n - k)).comp
            (X + 1)) := by
        rw [hP, derivative_sum, Polynomial.sum_comp, Finset.mul_sum,
          ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), Finset.sum_insert
            (by simp)]
        rw [Nat.sub_self, pow_zero, mul_one, derivative_C, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.mp hk
        have h2 : n + 1 - k = (n - k) + 1 := by omega
        rw [derivative_C_mul, h2, derivative_X_add_C_pow, Nat.add_sub_cancel, mul_comp, C_comp,
          pow_comp, add_comp, X_comp, C_comp]
        have h3 : ((n + 1).choose k : ℚ) * ((n - k : ℕ) + 1 : ℚ) = (n + 1) * (n.choose k) := by
          have h4 := Nat.choose_mul_succ_eq n k
          rw [h2] at h4
          have h5 : ((n.choose k * (n + 1) : ℕ) : ℚ) = (((n + 1).choose k * (n - k + 1) : ℕ) : ℚ) :=
            by rw [h4]
          push_cast at h5
          linarith
        have h6 : (X + C (((n + 1 : ℕ) : ℚ) - k) : ℚ[X]) = X + 1 + C ((n : ℚ) - k) := by
          have : (((n + 1 : ℕ) : ℚ) - k) = 1 + ((n : ℚ) - k) := by push_cast; ring
          rw [this, C_add, C_1]
          ring
        rw [h6]
        have h7 : (C ((((n - k : ℕ) + 1 : ℕ) : ℚ)) : ℚ[X]) *
            C (((n + 1).choose k : ℚ) * (k : ℚ) ^ (k - 1)) =
            C ((n + 1 : ℕ) : ℚ) * C ((n.choose k : ℚ) * (k : ℚ) ^ (k - 1)) := by
          rw [← C_mul, ← C_mul]
          congr 1
          push_cast
          linear_combination (k : ℚ) ^ (k - 1) * h3
        linear_combination (X + 1 + C ((n : ℚ) - k)) ^ (n - k) * h7
      rw [h1, ih, hQ, mul_comp, C_comp, pow_comp, add_comp, X_comp, C_comp, derivative_C_mul,
        Nat.add_sub_cancel]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn0
      rw [derivative_X_add_C_pow, Nat.add_sub_cancel]
      have h6 : (X + C ((j + 1 + 1 : ℕ) : ℚ) : ℚ[X]) = X + 1 + C ((j + 1 : ℕ) : ℚ) := by
        have : ((j + 1 + 1 : ℕ) : ℚ) = 1 + ((j + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [this, C_add, C_1]
        ring
      rw [h6]
    -- equal values at `-(n + 1)`
    have hval : P.eval (-((n + 1 : ℕ) : ℚ)) = Q.eval (-((n + 1 : ℕ) : ℚ)) := by
      have hQ0 : Q.eval (-((n + 1 : ℕ) : ℚ)) = 0 := by
        rw [hQ, eval_mul, eval_pow, eval_add, eval_X, eval_C, neg_add_cancel,
          zero_pow (by omega), mul_zero]
      rw [hQ0, hP, eval_finsetSum]
      have h1 := fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) (j := n) (n := n + 1) (by omega)
      have h2 := congrFun h1 0
      rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ', Pi.zero_apply] at h2
      rw [show Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).image (· + 1) by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro h
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩
          omega, Finset.sum_image fun a _ b _ h ↦ by simpa using h]
      simp only [zero_smul, add_zero, zero_pow (by omega : n ≠ 0), smul_zero, zero_add] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_C, Nat.add_sub_cancel,
        show (-((n + 1 : ℕ) : ℚ) + (((n + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ))) =
          (-1) * ((k + 1 : ℕ) : ℚ) by ring,
        mul_pow, zsmul_eq_mul, nsmul_eq_mul, mul_one]
      have h3 : ((k + 1 : ℕ) : ℚ) ^ n = ((k + 1 : ℕ) : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) ^ (n - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h3, Nat.add_sub_add_right]
      push_cast
      ring
    have h1 : P - Q = C ((P - Q).coeff 0) :=
      eq_C_of_derivative_eq_zero (by rw [derivative_sub, hder, sub_self])
    have h2 := congrArg (eval (-((n + 1 : ℕ) : ℚ))) h1
    rw [eval_sub, hval, sub_self, eval_C] at h2
    rw [← h2, C_0] at h1
    exact sub_eq_zero.mp h1
/-- The symmetric form of Abel's identity: for `n ≥ 2`,
`Σ_{j=1}^{n-1} binom(n,j) j^{j-1} (n-j)^{n-j-1} = 2 (n - 1) n^{n-2}`. -/
theorem p2K_abel_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℚ) * (j : ℚ) ^ (j - 1) * ((n - j : ℕ) : ℚ) ^ (n - j - 1) =
      2 * ((n : ℚ) - 1) * (n : ℚ) ^ (n - 2) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Abel's identity at `y = 0`
  have h1 : ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℚ) * (j : ℚ) ^ (j - 1) *
      ((n - j : ℕ) : ℚ) ^ (n - j) = ((n : ℚ) - 1) * (n : ℚ) ^ (n - 1) := by
    have h := congrArg (eval 0) (p2K_abel n (by omega))
    rw [eval_finsetSum, ← Finset.insert_right_Ico (by omega : 1 ≤ n),
      Finset.sum_insert (by simp)] at h
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, zero_add, Nat.sub_self, pow_zero,
      mul_one, Nat.choose_self, Nat.cast_one, one_mul] at h
    have h2 : ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℚ) * (j : ℚ) ^ (j - 1) *
        ((n - j : ℕ) : ℚ) ^ (n - j) =
        ∑ j ∈ Finset.Ico 1 n, (n.choose j : ℚ) * (j : ℚ) ^ (j - 1) * ((n : ℚ) - j) ^ (n - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub (Finset.mem_Ico.mp hj).2.le]
    rw [h2]
    linarith
  set F : ℕ → ℚ := fun j ↦
    (n.choose j : ℚ) * (j : ℚ) ^ (j - 1) * ((n - j : ℕ) : ℚ) ^ (n - j - 1) with hF
  have h3 : ∑ j ∈ Finset.Ico 1 n, F j * ((n - j : ℕ) : ℚ) = ((n : ℚ) - 1) * (n : ℚ) ^ (n - 1) := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.mp hj
    have h4 : ((n - j : ℕ) : ℚ) ^ (n - j) =
        ((n - j : ℕ) : ℚ) ^ (n - j - 1) * ((n - j : ℕ) : ℚ) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h4, hF]
    ring
  have h5 : ∑ j ∈ Finset.Ico 1 n, F j * (j : ℚ) = ((n : ℚ) - 1) * (n : ℚ) ^ (n - 1) := by
    rw [← h3]
    refine Finset.sum_nbij' (fun j ↦ n - j) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j hj
      have := Finset.mem_Ico.mp hj
      omega
    · intro j hj
      have := Finset.mem_Ico.mp hj
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have h6 : n - (n - j) = j := by omega
      simp only [hF]
      rw [h6, Nat.choose_symm hj'.2.le]
      ring
  have h7 : (n : ℚ) * ∑ j ∈ Finset.Ico 1 n, F j = 2 * (((n : ℚ) - 1) * (n : ℚ) ^ (n - 1)) := by
    rw [two_mul]
    nth_rewrite 1 [← h3]
    rw [← h5, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (Finset.mem_Ico.mp hj).2.le]
    ring
  have h8 : (n : ℚ) ^ (n - 1) = (n : ℚ) * (n : ℚ) ^ (n - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h8] at h7
  refine mul_left_cancel₀ hn0 ?_
  rw [h7]
  ring

/-! ### The flow equation -/

/-- The operator `f ↦ (1 + u) ∂_u f` on power series in `z` with coefficients in `ℚ[u]`,
coefficientwise. -/
noncomputable def p2K_Du (f : ℚ[X]⟦X⟧) : ℚ[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦ (1 + X) * derivative (PowerSeries.coeff n f)

/-- The operator `z ∂_z`. -/
noncomputable def p2K_Dz (f : ℚ[X]⟦X⟧) : ℚ[X]⟦X⟧ := PowerSeries.X * d⁄dX f

/-- `[z^n] z ∂_z f = n [z^n] f`. -/
theorem p2K_Dz_coeff (f : ℚ[X]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (p2K_Dz f) = (n : ℚ[X]) * PowerSeries.coeff n f := by
  rw [p2K_Dz]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- `z ∂_z` is a derivation. -/
theorem p2K_Dz_mul (f g : ℚ[X]⟦X⟧) : p2K_Dz (f * g) = p2K_Dz f * g + f * p2K_Dz g := by
  simp only [p2K_Dz, Derivation.leibniz, smul_eq_mul]
  ring

/-- `(1 + u) ∂_u` is a derivation. -/
theorem p2K_Du_mul (f g : ℚ[X]⟦X⟧) : p2K_Du (f * g) = p2K_Du f * g + f * p2K_Du g := by
  ext1 n
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib, p2K_Du,
    PowerSeries.coeff_mk, PowerSeries.coeff_mul, derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [derivative_mul, p2K_Du, p2K_Du, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  ring

/-- The two operators commute. -/
theorem p2K_Du_Dz (f : ℚ[X]⟦X⟧) : p2K_Du (p2K_Dz f) = p2K_Dz (p2K_Du f) := by
  ext1 n
  rw [p2K_Dz_coeff, p2K_Du, p2K_Du, PowerSeries.coeff_mk, PowerSeries.coeff_mk, p2K_Dz_coeff,
    derivative_natCast_mul]
  ring

/-- **The flow equation.** If `P` has constant term `1`, `z ∂_z P = S P` and
`2 (1 + u) ∂_u P = (z ∂_z)² P - z ∂_z P`, then
`2 (1 + u) ∂_u S = z ∂_z (z ∂_z S + S² - S)`. -/
theorem p2K_flow (P S : ℚ[X]⟦X⟧) (hP : PowerSeries.constantCoeff P = 1) (h1 : p2K_Dz P = S * P)
    (h2 : 2 * p2K_Du P = p2K_Dz (p2K_Dz P) - p2K_Dz P) :
    2 * p2K_Du S = p2K_Dz (p2K_Dz S + S * S - S) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hsub : ∀ f g : ℚ[X]⟦X⟧, p2K_Dz (f - g) = p2K_Dz f - p2K_Dz g := fun f g ↦ by
    simp only [p2K_Dz, map_sub, mul_sub]
  have hadd : ∀ f g : ℚ[X]⟦X⟧, p2K_Dz (f + g) = p2K_Dz f + p2K_Dz g := fun f g ↦ by
    simp only [p2K_Dz, map_add, mul_add]
  have h3 : p2K_Dz (p2K_Dz P) = p2K_Dz S * P + S * (S * P) := by rw [h1, p2K_Dz_mul, h1]
  have h4 : 2 * p2K_Du P = (p2K_Dz S + S * S - S) * P := by
    rw [h2, h3, h1]
    ring
  have h5 : p2K_Du S * P + S * p2K_Du P = p2K_Dz (p2K_Du P) := by
    rw [← p2K_Du_mul, ← h1, p2K_Du_Dz]
  have h6 : p2K_Dz (2 * p2K_Du P) = 2 * p2K_Dz (p2K_Du P) := by
    rw [two_mul, hadd, ← two_mul]
  have h7 : p2K_Dz (2 * p2K_Du P) =
      p2K_Dz (p2K_Dz S + S * S - S) * P + (p2K_Dz S + S * S - S) * (S * P) := by
    rw [h4, p2K_Dz_mul, h1]
  refine mul_right_cancel₀ hP0 ?_
  linear_combination 2 * h5 - h6 + h7 - S * h4

/-! ### The polynomials `c_m(u)` -/

open Classical in
/-- `c_m(u) = Σ_{A connected on m labels} u^{|E(A)|}`. -/
noncomputable def p2K_connPoly (m : ℕ) : ℚ[X] :=
  ∑ A ∈ blockRed_connGraphs m, X ^ (p2K_edges A).card

open Classical in
/-- The number `t_m` of labelled trees on `m` labels. -/
noncomputable def p2K_treeCount (m : ℕ) : ℕ :=
  (Finset.univ.filter fun T : SimpleGraph (Fin m) ↦ T.IsTree).card

/-- The number of edges of a graph on `Fin m`. -/
theorem p2K_edges_card {m : ℕ} (A : SimpleGraph (Fin m)) :
    (p2K_edges A).card = Nat.card A.edgeSet := by
  have h : ((p2K_edges A : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m))) = A.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_coe, blockEq_expf_mk_mem_edges, SimpleGraph.mem_edgeSet]
  rw [← h]
  simp

/-- A connected graph on `m` labels has at least `m - 1` edges, with equality exactly for trees:
`[u^j] c_m = 0` for `j + 1 < m`, and `[u^{m-1}] c_m = t_m` for `m ≥ 1`. -/
theorem p2K_connPoly_coeff (m : ℕ) :
    (∀ j, j + 1 < m → (p2K_connPoly m).coeff j = 0) ∧
      (1 ≤ m → (p2K_connPoly m).coeff (m - 1) = p2K_treeCount m) := by
  classical
  have hcoef : ∀ j, (p2K_connPoly m).coeff j =
      ((blockRed_connGraphs m).filter fun A ↦ (p2K_edges A).card = j).card := by
    intro j
    rw [p2K_connPoly, finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  have hconn : ∀ A ∈ blockRed_connGraphs m, A.Connected := fun A hA ↦
    (Finset.mem_filter.mp hA).2
  constructor
  · intro j hj
    rw [hcoef, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA h
    have h1 := (hconn A hA).card_vert_le_card_edgeSet_add_one
    rw [← p2K_edges_card, h, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega
  · intro hm
    rw [hcoef, p2K_treeCount]
    congr 2
    ext A
    rw [Finset.mem_filter, Finset.mem_filter, SimpleGraph.isTree_iff_connected_and_card,
      ← p2K_edges_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    constructor
    · rintro ⟨hA, h⟩
      exact ⟨Finset.mem_univ _, hconn A hA, by omega⟩
    · rintro ⟨-, hA, h⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, by omega⟩

/-- The number of pairs of `m` labels. -/
theorem p2K_pairs_card (m : ℕ) :
    (blockEq_expf_pairs (Finset.univ : Finset (Fin m))).card = m.choose 2 := by
  have h : blockEq_expf_pairs (Finset.univ : Finset (Fin m)) =
      (⊤ : SimpleGraph (Fin m)).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [blockEq_expf_mk_mem_pairs]
  rw [h, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The exponential formula for one position and the constant pair function `u`:
`(1 + u)^{binom(n+1,2)} = Σ_{k ≤ n} binom(n,k) c_{k+1}(u) (1 + u)^{binom(n-k,2)}`. -/
theorem p2K_connPoly_rec (n : ℕ) :
    (1 + X : ℚ[X]) ^ ((n + 1).choose 2) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ[X]) * (p2K_connPoly (k + 1) * (1 + X) ^ ((n - k).choose 2)) := by
  have h1 : ∀ m, p2K_gasSum (fun _ : Sym2 Unit ↦ (X : ℚ[X])) Finset.univ m =
      (1 + X) ^ (m.choose 2) := by
    intro m
    rw [p2K_gasSum, Fintype.piFinset_univ, Fintype.sum_unique, Finset.prod_const, p2K_pairs_card]
  have h2 : ∀ m, p2K_connSum (fun _ : Sym2 Unit ↦ (X : ℚ[X])) Finset.univ m = p2K_connPoly m := by
    intro m
    rw [p2K_connSum, Fintype.piFinset_univ, Fintype.sum_unique, p2K_connPoly]
    exact Finset.sum_congr rfl fun A _ ↦ Finset.prod_const _
  have h := p2K_gasSum_succ (fun _ : Sym2 Unit ↦ (X : ℚ[X])) Finset.univ n
  simpa only [h1, h2] using h

/-- `S(z) = Σ_{m ≥ 1} c_m(u) z^m/(m-1)!`. -/
noncomputable def p2K_connSer : ℚ[X]⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else C ((m - 1).factorial : ℚ)⁻¹ * p2K_connPoly m

/-- `P(z) = Σ_m (1 + u)^{binom(m,2)} z^m/m!`. -/
noncomputable def p2K_gasSer : ℚ[X]⟦X⟧ :=
  PowerSeries.mk fun m ↦ C (m.factorial : ℚ)⁻¹ * (1 + X) ^ (m.choose 2)

/-- The flow equation for `S`. -/
theorem p2K_connSer_flow :
    2 * p2K_Du p2K_connSer =
      p2K_Dz (p2K_Dz p2K_connSer + p2K_connSer * p2K_connSer - p2K_connSer) := by
  refine p2K_flow p2K_gasSer p2K_connSer ?_ ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p2K_gasSer, PowerSeries.coeff_mk]
    simp
  · ext1 n
    rw [p2K_Dz_coeff]
    rcases n with _ | n
    · rw [PowerSeries.coeff_mul]
      simp [p2K_connSer]
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', p2K_gasSer, p2K_connSer, PowerSeries.coeff_mk, p2K_connPoly_rec,
        Finset.mul_sum, Finset.mul_sum]
      simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right]
      rw [show k + 1 - 1 = k from rfl]
      have h1 : ((n + 1 : ℕ) : ℚ) * ((n + 1).factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
          (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hnf : (n.factorial : ℚ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
        have hnkf : ((n - k).factorial : ℚ) ≠ 0 := by positivity
        have h2 : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp
        rw [← h2]
      have h3 := congrArg (C (R := ℚ)) h1
      simp only [C_mul, map_natCast] at h3
      linear_combination (p2K_connPoly (k + 1) * (1 + X) ^ ((n - k).choose 2)) * h3
  · ext1 n
    have h1 : PowerSeries.coeff n (2 * p2K_Du p2K_gasSer) =
        2 * ((1 + X) * derivative (PowerSeries.coeff n p2K_gasSer)) := by
      rw [two_mul, map_add, ← two_mul, p2K_Du, PowerSeries.coeff_mk]
    rw [h1, map_sub, p2K_Dz_coeff, p2K_Dz_coeff, p2K_gasSer, PowerSeries.coeff_mk,
      derivative_C_mul]
    have h2 : (1 + X : ℚ[X]) * derivative ((1 + X) ^ (n.choose 2)) =
        (n.choose 2 : ℚ[X]) * (1 + X) ^ (n.choose 2) := by
      rw [derivative_pow, derivative_add, derivative_one, derivative_X, zero_add, mul_one,
        map_natCast]
      rcases Nat.eq_zero_or_pos (n.choose 2) with h0 | h0
      · rw [h0]
        simp
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h0
        rw [hj, Nat.add_sub_cancel]
        ring
    have h3 : (2 : ℚ[X]) * (n.choose 2 : ℚ[X]) = (n : ℚ[X]) * (n : ℚ[X]) - (n : ℚ[X]) := by
      have h4 : ((2 * n.choose 2 + n : ℕ) : ℚ[X]) = ((n * n : ℕ) : ℚ[X]) := by
        congr 1
        rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
        rcases n with _ | n
        · rfl
        · rw [Nat.add_sub_cancel]
          ring
      push_cast at h4
      linear_combination h4
    linear_combination (2 * C (n.factorial : ℚ)⁻¹) * h2 +
      (C (n.factorial : ℚ)⁻¹ * (1 + X) ^ (n.choose 2)) * h3

/-! ### The recursion and the count -/

/-- The coefficient of the lowest power of `u` in a product of two coefficients of `S`. -/
theorem p2K_lowest_mul (p q : ℚ[X]) (i j : ℕ) (hp : ∀ l < i, p.coeff l = 0)
    (hq : ∀ l < j, q.coeff l = 0) : (p * q).coeff (i + j) = p.coeff i * q.coeff j := by
  obtain ⟨p', rfl⟩ := X_pow_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_pow_dvd_iff.mpr hq
  have h1 : X ^ i * p' * (X ^ j * q') = X ^ (i + j) * (p' * q') := by ring
  have h2 : ∀ (r : ℚ[X]) (l : ℕ), (X ^ l * r).coeff l = r.coeff 0 := by
    intro r l
    have h := coeff_X_pow_mul r l 0
    rwa [zero_add] at h
  rw [h1, h2, h2, h2, mul_coeff_zero]

/-- **The recursion for the number of labelled trees**: with `a_n = t_n/(n-1)!`, for `n ≥ 2`,
`2 (n - 1) a_n = n Σ_{j=1}^{n-1} a_j a_{n-j}`. -/
theorem p2K_tree_rec (n : ℕ) (hn : 2 ≤ n) :
    2 * ((n : ℚ) - 1) * ((p2K_treeCount n : ℚ) / ((n - 1).factorial : ℚ)) =
      (n : ℚ) * ∑ j ∈ Finset.Ico 1 n, (p2K_treeCount j : ℚ) / ((j - 1).factorial : ℚ) *
        ((p2K_treeCount (n - j) : ℚ) / ((n - j - 1).factorial : ℚ)) := by
  have hlow : ∀ m l, l + 1 < m → (PowerSeries.coeff m p2K_connSer).coeff l = 0 := by
    intro m l hl
    rw [p2K_connSer, PowerSeries.coeff_mk]
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [coeff_C_mul, (p2K_connPoly_coeff m).1 l hl, mul_zero]
  have htop : ∀ m, 1 ≤ m → (PowerSeries.coeff m p2K_connSer).coeff (m - 1) =
      (p2K_treeCount m : ℚ) / ((m - 1).factorial : ℚ) := by
    intro m hm
    rw [p2K_connSer, PowerSeries.coeff_mk]
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [coeff_C_mul, (p2K_connPoly_coeff m).2 hm, div_eq_inv_mul]
  have h0 : PowerSeries.coeff 0 p2K_connSer = 0 := by simp [p2K_connSer]
  -- the coefficient of `z^n` of the flow equation
  have hflow := congrArg (PowerSeries.coeff n) p2K_connSer_flow
  rw [two_mul, map_add, ← two_mul, p2K_Du, PowerSeries.coeff_mk, p2K_Dz_coeff, map_sub, map_add,
    p2K_Dz_coeff, PowerSeries.coeff_mul] at hflow
  -- the coefficient of `u^{n-2}`
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2 := congrArg (fun p : ℚ[X] ↦ p.coeff k) hflow
  set s := PowerSeries.coeff (k + 2) p2K_connSer with hs
  have hL : (2 * ((1 + X) * derivative s)).coeff k =
      2 * (((k + 2 : ℕ) : ℚ) - 1) * s.coeff (k + 1) := by
    have h3 : (2 * ((1 + X) * derivative s) : ℚ[X]) =
        C 2 * (derivative s + X * derivative s) := by
      rw [map_ofNat]
      ring
    rw [h3, coeff_C_mul, coeff_add, coeff_derivative]
    have h4 : (X * derivative s).coeff k = 0 := by
      rcases k with _ | k
      · rw [coeff_X_mul_zero]
      · rw [coeff_X_mul, coeff_derivative, hlow _ _ (by omega), zero_mul]
    rw [h4]
    push_cast
    ring
  have hR : (((k + 2 : ℕ) : ℚ[X]) * (((k + 2 : ℕ) : ℚ[X]) * s +
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (k + 2),
        PowerSeries.coeff ij.1 p2K_connSer * PowerSeries.coeff ij.2 p2K_connSer - s)).coeff k =
      ((k + 2 : ℕ) : ℚ) * ∑ j ∈ Finset.Ico 1 (k + 2),
        (p2K_treeCount j : ℚ) / ((j - 1).factorial : ℚ) *
          ((p2K_treeCount (k + 2 - j) : ℚ) / ((k + 2 - j - 1).factorial : ℚ)) := by
    have hs0 : s.coeff k = 0 := hlow _ _ (by omega)
    rw [← C_eq_natCast, coeff_C_mul, coeff_sub, coeff_add, coeff_C_mul, hs0, mul_zero, zero_add,
      sub_zero, finsetSum_coeff]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [h0, zero_mul, Nat.sub_self, mul_zero, coeff_zero, zero_add, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Ico.mp hj
    have h5 := p2K_lowest_mul (PowerSeries.coeff j p2K_connSer)
      (PowerSeries.coeff (k + 2 - j) p2K_connSer) (j - 1) (k + 2 - j - 1)
      (fun l hl ↦ hlow _ _ (by omega)) (fun l hl ↦ hlow _ _ (by omega))
    rw [show j - 1 + (k + 2 - j - 1) = k by omega] at h5
    rw [h5, htop j hj'.1, htop (k + 2 - j) (by omega)]
  rw [hL, hR, show k + 1 = k + 2 - 1 by omega, hs, htop (k + 2) (by omega)] at h2
  exact h2

/-- There is one tree on one label. -/
theorem p2K_treeCount_one : p2K_treeCount 1 = 1 := by
  classical
  rw [p2K_treeCount, Finset.card_eq_one]
  refine ⟨⊥, ?_⟩
  ext T
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro _
    ext a b
    rw [Subsingleton.elim a b]
    simp
  · rintro rfl
    exact ⟨Finset.mem_univ _, SimpleGraph.IsTree.of_subsingleton⟩

open Classical in
/-- **Cayley's formula** (App. B l.241-243, audit B.25): the number of trees on `m` labels is
`m^{m-2}` for `m ≥ 2` (the paper's range); it also holds for `m = 1` with the exponent read as
`0`. -/
theorem p2K_cayley (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter fun T : SimpleGraph (Fin m) ↦ T.IsTree).card = m ^ (m - 2) := by
  have key : ∀ n : ℕ, 1 ≤ n → (p2K_treeCount n : ℚ) = (n : ℚ) ^ (n - 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · have : n = 1 := by omega
        subst this
        rw [p2K_treeCount_one]
        norm_num
      · have hrec := p2K_tree_rec n h2
        have habel := p2K_abel_sum n h2
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ n := by exact_mod_cast h2
          intro h
          linarith
        have hf : ((n - 1).factorial : ℚ) ≠ 0 := by positivity
        have hsum : ((n - 1).factorial : ℚ) * ((n : ℚ) * ∑ j ∈ Finset.Ico 1 n,
            (p2K_treeCount j : ℚ) / ((j - 1).factorial : ℚ) *
              ((p2K_treeCount (n - j) : ℚ) / ((n - j - 1).factorial : ℚ))) =
            2 * ((n : ℚ) - 1) * (n : ℚ) ^ (n - 2) := by
          rw [← habel, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.mp hj
          rw [ih j hj'.2 hj'.1, ih (n - j) (by omega) (by omega)]
          have h3 : ((n - 1).factorial : ℚ) * (n : ℚ) = n.factorial := by
            have h4 := Nat.mul_factorial_pred (show n ≠ 0 by omega)
            rw [← h4]
            push_cast
            ring
          have h5 : (n.choose j : ℚ) * j.factorial * (n - j).factorial = n.factorial := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'.2.le
          have h6 : ∀ i : ℕ, 1 ≤ i → (i : ℚ) ^ (i - 2) / ((i - 1).factorial : ℚ) =
              (i : ℚ) ^ (i - 1) / (i.factorial : ℚ) := by
            intro i hi
            have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h7 : (i.factorial : ℚ) = i * ((i - 1).factorial : ℚ) := by
              exact_mod_cast (Nat.mul_factorial_pred (show i ≠ 0 by omega)).symm
            have hif : ((i - 1).factorial : ℚ) ≠ 0 := by positivity
            rcases Nat.lt_or_ge i 2 with h8 | h8
            · have : i = 1 := by omega
              subst this
              norm_num
            · have h9 : (i : ℚ) ^ (i - 1) = i * (i : ℚ) ^ (i - 2) := by
                rw [← pow_succ']
                congr 1
                omega
              rw [h7, h9, mul_div_mul_left _ _ hi0]
          rw [h3, h6 j hj'.1, h6 (n - j) (by omega), ← h5]
          have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
          have hnjf : ((n - j).factorial : ℚ) ≠ 0 := by positivity
          field_simp
        have h8 : ((n - 1).factorial : ℚ) * (2 * ((n : ℚ) - 1) *
            ((p2K_treeCount n : ℚ) / ((n - 1).factorial : ℚ))) =
            2 * ((n : ℚ) - 1) * (p2K_treeCount n : ℚ) := by
          field_simp
        rw [hrec, hsum] at h8
        exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero hn1) h8).symm
  have h := key m hm
  have h2 : p2K_treeCount m = m ^ (m - 2) := by exact_mod_cast h
  exact h2

end Ising3D
