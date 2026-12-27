# Theorems and Lean 4 blueprint

Setting: a flat periodic lattice of straight struts, solid modulus 1, small strain. A strut `e` has thickness `t_e`, length `L_e` and unit direction `n_e`. The cell has area `V`. The density `r = sum t_e L_e / V` counts strut centre lines.

Status labels: **proved** means the short proof is given here; **exact check** means the verifier confirms it in rational arithmetic for the listed cells; **numerical** means computed, with no proof.

## Theorem 1. Bracing costs no stiffness (proved)

Suppose every strut lies on an infinite straight line and the thickness is constant along each line. For pin-jointed struts under any average strain `eps`, the uniform displacement `u(x) = eps x` is already in equilibrium.

Proof. A strut with direction `n` has axial strain `n . eps n`, so its force is `t (n . eps n)`. At a node, each line through it contributes two struts with the same `t` and opposite `n`. Their forces cancel. This holds line by line, so every node balances.

Corollary 1a. The stiffness is the plain sum `C_ijkl = (1/V) sum t_e L_e n_i n_j n_k n_l`. It depends only on how much material each direction gets, not on how thickness is split between lines.

Corollary 1b. If the three triangular directions get equal material, then `C_1111 = C_2222 = 3r/8`, `C_1122 = r/8`, so `E = r/3` and `nu = 1/3`. Triangular, kagome and every braced kagome share these values for any brace weight `w >= 0`. (Exact check for five cells.)

## Theorem 2. No pin-jointed isotropic lattice is stiffer (proved)

For any periodic pin-jointed lattice in the plane with isotropic stiffness, `E <= r/3`.

Proof. The uniform displacement is a trial field, so the true energy is at most the plain sum of Corollary 1a. Average that inequality over all rotations of the lattice. The left side does not change because the lattice is isotropic. The right side becomes the isotropic plain sum, with `E = r/3` and `nu = 1/3`. An energy ordering of two stiffness tensors reverses for their inverses, so it orders `E`.

The Hashin-Shtrikman bound is `E <= r/(3 - 2r)`, which is `r/3` to first order. Theorems 1 and 2 say braced kagome is first-order optimal for every `w`. Bending adds a term of order `(t/L)^2`. The verifier confirms that the total stays below the bound at the true, overlap-corrected density.

## Theorem 3. Mechanisms and self-stress (counting proved, ranks by exact check)

For `b` struts and `j` nodes per cell, `b - 2j = s - m`, with `s` self-stress states and `m` zero modes of the periodic cell.

| cell | j | b | s | m |
|---|---|---|---|---|
| triangular, 1 x 1 | 1 | 3 | 3 | 2 |
| kagome, 2 x 2 | 3 | 6 | 3 | 3 |
| braced kagome, 2 x 2, any w > 0 | 4 | 12 | 6 | 2 |
| every third line thick, 3 x 3 | 9 | 27 | 11 | 2 |

Two zero modes are rigid translations. Kagome has one more, the counter-rotation of its triangles. Any brace weight `w > 0` removes it and adds three self-stress states. The rank does not depend on `w`, because scaling rows by positive numbers keeps rank.

An `N x N` triangular cell with only the two translations has `s = N^2 + 2`.

## Theorem 4. What is left after every brace breaks (proved)

Let the braces hold a fraction `f = w/(1 + w)` of the material. Under uniform strain every strut in one direction has the same strain, so thick and thin struts carry equal stress. Removing all braces leaves kagome with `E = (1 - f) r/3 = r/(3(1 + w))`. For `w = 0.1` the loss is 1/11.

So braces do not see lower stress than thick struts far from a crack. In every braced run near a crack tip, the first strut to break was a brace (numerical).

## What is not a theorem

- The toughness gain is **numerical**. The picture from the break sequence is that braces ahead of the tip break early, the tip locally becomes kagome, and the first thick strut then sees a lower stress. No inequality is proved.
- The brace weight that best trades toughness against damage tolerance is not derived.
- Pristine kagome gains toughness faster as density falls. Between density 0.03 and 0.10 the fitted powers of density are 0.52 for kagome, 0.84 for braced 0.1, 0.91 for braced 0.2 and 0.96 for triangular.

## Lean 4 signatures for the next round

```lean
import Mathlib
open Matrix BigOperators

/-- Theorem 1 at one node: lines are indexed by `ι`; each gives two struts of equal thickness. -/
theorem affine_node_balance {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (n : ι → Fin 2 → ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ i, (t i * (n i ⬝ᵥ ε *ᵥ n i)) • n i
      + ∑ i, (t i * ((-n i) ⬝ᵥ ε *ᵥ (-n i))) • (-n i) = 0 := by
  sorry

/-- Corollary 1b: moduli of the plain sum with equal material `r/3` in each direction. -/
theorem equal_share_moduli (r : ℝ) (hr : 0 < r) :
    let c11 := r / 3 * (1 + 1 / 16 + 1 / 16)
    let c22 := r / 3 * (0 + 9 / 16 + 9 / 16)
    let c12 := r / 3 * (0 + 3 / 16 + 3 / 16)
    c11 = 3 * r / 8 ∧ c22 = 3 * r / 8 ∧ c12 = r / 8 ∧
      c11 - c12 ^ 2 / c22 = r / 3 ∧ c12 / c22 = 1 / 3 := by
  sorry

/-- The truss value sits below Hashin-Shtrikman, strictly for positive density. -/
theorem truss_below_hs (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : r / 3 < r / (3 - 2 * r) := by
  sorry

/-- Theorem 3: brace weight does not change rank. -/
theorem rank_independent_of_weight {b d : ℕ} (B : Matrix (Fin b) (Fin d) ℚ)
    (w : Fin b → ℚ) (hw : ∀ e, 0 < w e) : (diagonal w * B).rank = B.rank := by
  sorry

/-- Theorem 3: Maxwell-Calladine count for `b` struts and `j` planar nodes. -/
theorem maxwell_calladine {b j : ℕ} (B : Matrix (Fin b) (Fin (2 * j)) ℚ) :
    (b : ℤ) - 2 * j = ((b : ℤ) - B.rank) - ((2 * j : ℤ) - B.rank) := by
  sorry

/-- Theorem 4: stiffness left after all braces are gone. -/
theorem stiffness_after_brace_loss (r w : ℝ) (hw : 0 ≤ w) :
    (1 - w / (1 + w)) * (r / 3) = r / (3 * (1 + w)) := by
  sorry
```

These signatures have not been compiled. Theorem 2 needs the rotation average of a fourth-order tensor and is the hardest one to formalise.
