/-
Door 10A — Lean 4 blueprint for the Ext-blindness threshold.

STATUS: NOT TYPECHECKED. Other workers held the Lean build pool, so this file has never been
passed to `lake env lean`. Every proof here is either `sorry` or a tactic sketch in a comment.
Check it in the next build slot against the toolchain of
`door5_axiomatic_forward/OPUS56_AxiomaticShtukaTargets.lean` (Lean v4.36.0 + Mathlib).

Scope: pure mathematics. Each theorem below is checked by an exact-arithmetic instance in
`verify_door10a_ext_shtuka.py`; the section tag is given in brackets.
-/
import Mathlib

namespace Door10A

open Matrix

variable {K : Type*} [Field K]

/-! ## 1. Kummer half-ray (report §2.1)  [A2] -/

/-- Conjugating `[[u,b],[0,1]]` by `diag(1,t)` multiplies the extension entry by `t`.
This is the scaling isomorphism `E_c ≅ E_{tc}` in dimension 2. -/
theorem conj_diag_upper (u b t : K) (ht : t ≠ 0) :
    (!![1, 0; 0, t])⁻¹ * !![u, b; 0, 1] * !![1, 0; 0, t] = !![u, t * b; 0, 1] := by
  sorry
  -- sketch: `rw [Matrix.inv_def]`, `ext i j`, `fin_cases i <;> fin_cases j`,
  -- `simp [Matrix.det_fin_two, Matrix.adjugate_fin_two, ht]`, `field_simp`

/-- Half-ray criterion: `span(e₁, ℓ^k e₂)` is stable under `{[[1,t],[0,1]] : t ∈ ℓ^m ℤ_ℓ}`
iff `k + m ≥ 0`. The stability condition is `ℓ^(k+m) t ∈ ℤ_ℓ` for all `t ∈ ℤ_ℓ`. -/
theorem halfray_iff (ℓ : ℕ) [Fact ℓ.Prime] (k m : ℤ) :
    (∀ t : ℤ_[ℓ], ‖(ℓ : ℚ_[ℓ]) ^ (k + m) * (t : ℚ_[ℓ])‖ ≤ 1) ↔ 0 ≤ k + m := by
  sorry
  -- (→) specialise to t = 1, then `padicNormE.norm_p_zpow` gives ℓ^(-(k+m)) ≤ 1.
  -- (←) `norm_mul`, `PadicInt.norm_le_one`, and `zpow_le_one_of_nonpos₀`.

/-! ## 2. Scaling isomorphism for the Selmer extension (report §2.2, §5)  [C] -/

/-- `diag(1, s)⁻¹ · [[M, c], [0, 1]] · diag(1, s) = [[M, s c], [0, 1]]` (block form). -/
theorem scaling_iso {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m K) (c : Matrix m (Fin 1) K) (s : K) (hs : s ≠ 0) :
    (fromBlocks (1 : Matrix m m K) 0 0 (s • (1 : Matrix (Fin 1) (Fin 1) K)))⁻¹ *
        fromBlocks M c 0 1 * fromBlocks (1 : Matrix m m K) 0 0 (s • 1) =
      fromBlocks M (s • c) 0 1 := by
  sorry
  -- sketch: the inverse of a block diagonal is block diagonal with `s⁻¹`; then
  -- `simp [fromBlocks_multiply, smul_smul, hs]`

/-! ## 3. Trace blindness (report §5, NG-1)  [C] -/

/-- The trace of a product of block upper-triangular matrices depends only on the diagonal blocks. -/
theorem trace_mul_blockUpper {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ : Matrix m m K) (B₁ B₂ : Matrix m n K) (D₁ D₂ : Matrix n n K) :
    (fromBlocks A₁ B₁ 0 D₁ * fromBlocks A₂ B₂ 0 D₂).trace = (A₁ * A₂).trace + (D₁ * D₂).trace := by
  simp [fromBlocks_multiply, trace_fromBlocks]

/-- Every word in a block upper-triangular representation has the trace of its semisimplification.
State this over `FreeGroup`, using the fact that block upper-triangular matrices form a submonoid
closed under inverses. -/
theorem trace_blind_word {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : FreeGroup ι →* GL (m ⊕ n) K)
    (hρ : ∀ i, ∃ A B D, (ρ (FreeGroup.of i) : Matrix (m ⊕ n) (m ⊕ n) K) = fromBlocks A B 0 D) :
    ∀ w : FreeGroup ι, ∃ A B D, (ρ w : Matrix (m ⊕ n) (m ⊕ n) K) = fromBlocks A B 0 D := by
  sorry
  -- sketch: `FreeGroup.induction_on`; closure under `*` uses `fromBlocks_multiply`; closure under
  -- `⁻¹` uses `Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff`

/-! ## 4. Column lemma: no Frobenius form on the Selmer parabolic (report §3.2)  [C]
This generalises `LPI425.upperTriangular_no_frobenius_form` from T₂ to P_{2,1}.
The witness lies in the last column: x·y = y₂₂ • x whenever y₂₀ = y₂₁ = 0. -/

theorem lastColumn_mul (x y : Matrix (Fin 3) (Fin 3) K)
    (hx : ∀ i j, j ≠ 2 → x i j = 0) (hy0 : y 2 0 = 0) (hy1 : y 2 1 = 0) :
    x * y = y 2 2 • x := by
  sorry
  -- sketch: `ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three, hx, hy0, hy1]`, cases on j

theorem parabolic21_no_frobenius_form (τ : Matrix (Fin 3) (Fin 3) K →ₗ[K] K) :
    ∃ x : Matrix (Fin 3) (Fin 3) K, x ≠ 0 ∧ (∀ i j, j ≠ 2 → x i j = 0) ∧
      ∀ y : Matrix (Fin 3) (Fin 3) K, y 2 0 = 0 → y 2 1 = 0 → τ (x * y) = 0 := by
  sorry
  -- sketch: the last-column matrices form a 3-dim subspace C; ker τ ∩ C has dim ≥ 2, so pick
  -- x ≠ 0 in it. Then τ (x * y) = y 2 2 * τ x = 0 by `lastColumn_mul`. Every y in P_{2,1}
  -- satisfies y 2 0 = y 2 1 = 0.

/-- Control case (χ₁ = χ₂): the dual numbers `{a + bN}` are Frobenius via `τ(a + bN) = b`. -/
theorem dualNumbers_frobenius (a b : K)
    (h : ∀ a' b' : K, (a * b' + b * a') = 0) : a = 0 ∧ b = 0 := by
  -- τ((a + bN)(a' + b'N)) = a b' + b a'
  have h1 := h 0 1
  have h2 := h 1 0
  simp at h1 h2
  exact ⟨h1, h2⟩

/-! ## 5. Cup-product obstruction and the Massey datum (report §4.4)  [D5] -/

theorem unipotent_commutator (a₁ a₂ b₁ b₂ z₁ z₂ : K) :
    !![1, a₁, z₁; 0, 1, b₁; 0, 0, 1] * !![1, a₂, z₂; 0, 1, b₂; 0, 0, 1] -
        !![1, a₂, z₂; 0, 1, b₂; 0, 0, 1] * !![1, a₁, z₁; 0, 1, b₁; 0, 0, 1] =
      !![0, 0, a₁ * b₂ - a₂ * b₁; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-! ## 6. Twisted self-duality of Kummer extensions (report §4.2)  [D2b] -/

/-- `u · (gᵀ)⁻¹`, conjugated by the swap, is `[[u, -b], [0, 1]]`. Hence `E_c^∨(1) ≅ E_{-c} ≅ E_c`. -/
theorem kummer_twisted_dual (u b : K) (hu : u ≠ 0) :
    !![0, 1; 1, 0] * (u • (!![u, b; 0, 1]ᵀ)⁻¹) * !![0, 1; 1, 0] = !![u, -b; 0, 1] := by
  sorry
  -- sketch: `rw [Matrix.inv_def]`; `simp [Matrix.det_fin_two, Matrix.adjugate_fin_two]`;
  -- `ext i j; fin_cases i <;> fin_cases j <;> field_simp`

/-! ## 7. Kempf–Ness non-attainment for a non-split pair (report §6)  [E] -/

/-- No positive-definite `H` makes both `[[2,0],[0,1]]` and `[[2,1],[0,1]]` `H`-self-adjoint.
So the Schur lower bound 10 of the conjugation-orbit norm is not attained. -/
theorem nonsplit_no_normalizing_posDef :
    ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H.PosDef ∧
      H * !![2, 0; 0, 1] = (!![2, 0; 0, 1])ᵀ * H ∧
      H * !![2, 1; 0, 1] = (!![2, 1; 0, 1])ᵀ * H := by
  sorry
  -- sketch: entry (0,1) of the first equation gives H 0 1 = 0; entry (0,1) of the second then
  -- gives H 0 0 = 0, contradicting `hH.diag_pos` at index 0.

/-- The explicit escaping path: `Φ(diag(t,1)) = 10 + t`. -/
theorem orbitNorm_path (t : ℝ) (ht : t ≠ 0) :
    ((!![t, 0; 0, 1] * !![2, 0; 0, 1] * (!![t, 0; 0, 1])⁻¹ * (!![2, 0; 0, 1])ᵀ).trace +
      (!![t, 0; 0, 1] * !![2, 1; 0, 1] * (!![t, 0; 0, 1])⁻¹ * (!![2, 1; 0, 1])ᵀ).trace) = 10 + t := by
  sorry

/-! ## 8. Structural targets (prose statements; Mathlib has no Bruhat–Tits tree yet)

* `ends_eq_stableLines` (report Thm 1.1). For compact `H ≤ GL₂(ℚ_ℓ)`, the ends of `Fix(H)` in the
  tree correspond bijectively to the `H`-stable lines.
* `fix_pentachotomy` (Thm 1.3). `Fix(H)` is bounded / a tube around a ray with a finite apex /
  a horoball / a tube around a line / the whole tree.
* `canonicalLattice_needs_division` (Thm 1.4). If a natural rule picks a stable lattice class for
  `V`, then `End_G(V)` is a division algebra. Proof: `Aut_G(V)` then lies in `ℚ_ℓ^× · GL(L)`; a
  nilpotent `N` gives the unbounded family `1 + sN`, and an idempotent `e` gives `e + ℓ^{-k}(1-e)`.
* `selmer_relative_halfray` (Thm 2.5). If `V₁` has a unique stable lattice class `L₁` and
  `H⁰(G, V₁/L₁) = 0`, then the stable classes of `E_c` are exactly `L₁ + ℤ_ℓ·ℓ^k(e + v_k)` for
  `k ≥ -ord_Λ[c]`, with `Λ = im(H¹(G,L₁) → H¹(G,V₁))`, and `L_{k+1} = L₁ + ℓ L_k`.
* `one_bit` (Thm 3.1). Let `V₁, V₂` be absolutely simple and non-isomorphic, and `E_c` non-split.
  Then `K[ρ_c(G)]` is the full parabolic. In particular it is independent of `c ≠ 0`.
-/

end Door10A
