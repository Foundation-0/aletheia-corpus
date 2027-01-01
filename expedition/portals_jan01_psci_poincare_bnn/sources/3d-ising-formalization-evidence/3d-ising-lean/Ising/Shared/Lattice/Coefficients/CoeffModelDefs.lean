import Ising.Shared.Foundations.Prelude

/-!
# A computable model for the coefficients of the reduced free energy

The coefficient of `q^a u^j v^k` in `f` is a mixed difference of coefficients of `log Z` over the
eight boxes with sides `a + 1 - ε₀`, `j + 1 - ε₁`, `k + 1 - ε₂`. Here `Z` of a box is computed by a
layer-to-layer transfer recursion on tables indexed by subsets of the cross-section (binary trees),
evaluated at a Kronecker point `(B, B^D, B^(D²))`, so that a polynomial is one natural number and
its coefficients are base-`B` digits. Everything in this file is structurally recursive and can be
evaluated by the kernel.
-/

namespace Ising3D

/-- A binary tree of natural numbers. A perfect tree of depth `n` is a table indexed by the
`n`-bit masks, bit `0` being the top split (left: bit clear, right: bit set). -/
inductive BitTree : Type
  | leaf (v : ℕ)
  | node (l r : BitTree)

/-- The table of `g` on the `n`-bit masks. -/
def treeTab : ℕ → (ℕ → ℕ) → BitTree
  | 0, g => .leaf (g 0)
  | n + 1, g => .node (treeTab n fun s ↦ g (2 * s)) (treeTab n fun s ↦ g (2 * s + 1))

/-- The zero table of depth `n`. -/
def treeZero : ℕ → BitTree
  | 0 => .leaf 0
  | n + 1 => .node (treeZero n) (treeZero n)

/-- The table of depth `n` with entry `1` at the empty mask and `0` elsewhere. -/
def treeDelta : ℕ → BitTree
  | 0 => .leaf 1
  | n + 1 => .node (treeDelta n) (treeZero n)

/-- Entrywise sum of two tables of the same shape. -/
def treeAdd : BitTree → BitTree → BitTree
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l r, .node l' r' => .node (treeAdd l l') (treeAdd r r')
  | t, _ => t

/-- Multiply every entry by `w`. -/
def treeSmul (w : ℕ) : BitTree → BitTree
  | .leaf a => .leaf (w * a)
  | .node l r => .node (treeSmul w l) (treeSmul w r)

/-- Flip bit `i` of the index: swap the two halves at depth `i`. -/
def treeFlip : ℕ → BitTree → BitTree
  | _, .leaf a => .leaf a
  | 0, .node l r => .node r l
  | i + 1, .node l r => .node (treeFlip i l) (treeFlip i r)

/-- Multiply the entry at mask `s` by `B ^ (number of set bits of s)`. -/
def treeMulPop (B : ℕ) : BitTree → BitTree
  | .leaf a => .leaf a
  | .node l r => .node (treeMulPop B l) (treeSmul B (treeMulPop B r))

/-- Add a bond of weight `w` joining sites `i` and `i'`:
`g ↦ (s ↦ g s + w * g (s with bits i, i' flipped))`. -/
def treeBond (w i i' : ℕ) (t : BitTree) : BitTree :=
  treeAdd t (treeSmul w (treeFlip i (treeFlip i' t)))

/-- The entry at the empty mask. -/
def treeHead : BitTree → ℕ
  | .leaf a => a
  | .node l _ => treeHead l

/-- The bonds inside one `W × W'` layer, as triples `(weight, i, i')`; the site `(y, z)` has index
`y * W' + z`, direction-`1` bonds have weight `w₁` and direction-`2` bonds weight `w₂`. -/
def layerBonds (W W' w₁ w₂ : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (W - 1)).flatMap fun i ↦
    (List.range W').map fun i' ↦ (w₁, i * W' + i', (i + 1) * W' + i')) ++
  ((List.range W).flatMap fun i ↦
    (List.range (W' - 1)).map fun i' ↦ (w₂, i * W' + i', i * W' + i' + 1))

/-- One transfer step: the vertical bonds below the new layer (weight `w₀` each), then the bonds
inside the new layer. -/
def layerStep (W W' w₀ w₁ w₂ : ℕ) (t : BitTree) : BitTree :=
  (layerBonds W W' w₁ w₂).foldl (fun t b ↦ treeBond b.1 b.2.1 b.2.2 t) (treeMulPop w₀ t)

/-- The high-temperature polynomial of the box `L × W × W'` evaluated at `(w₀, w₁, w₂)`. -/
def stripModel (W W' w₀ w₁ w₂ L : ℕ) : ℕ :=
  treeHead ((layerStep W W' w₀ w₁ w₂)^[L] (treeDelta (W * W')))

/-- The position of the monomial `x^a y^j z^k` under the Kronecker substitution
`(x, y, z) = (B, B^D, B^(D²))`. -/
def kronPos (D a j k : ℕ) : ℕ := a + D * j + D * D * k

/-- The base-`B` digit of `Z` at the Kronecker position of `x^a y^j z^k` (zero if an exponent is
out of range). -/
def digitAt (Z B D a j k : ℕ) : ℕ :=
  if a < D ∧ j < D ∧ k < D then Z / B ^ kronPos D a j k % B else 0

/-- The number of bonds of the box `L × W × W'`. -/
def boxNb (L W W' : ℕ) : ℕ := (L - 1) * W * W' + L * (W - 1) * W' + L * W * (W' - 1)

/-- A base larger than every coefficient of the high-temperature polynomial of the box. -/
def boxB (L W W' : ℕ) : ℕ := 2 ^ (boxNb L W W' + 1)

/-- A bound larger than every exponent of the high-temperature polynomial of the box. -/
def boxD (L W W' : ℕ) : ℕ :=
  max ((L - 1) * W * W') (max (L * (W - 1) * W') (L * W * (W' - 1))) + 1

/-- The high-temperature polynomial of the box at its Kronecker point. -/
def boxZ (L W W' : ℕ) : ℕ :=
  stripModel W W' (boxB L W W') (boxB L W W' ^ boxD L W W')
    (boxB L W W' ^ (boxD L W W' * boxD L W W')) L

/-- The base used for the powers of the truncated polynomial. -/
def powB (L W W' n : ℕ) : ℕ := 2 ^ (boxNb L W W' * n + 1)

/-- The exponent bound used for the powers of the truncated polynomial. -/
def powD (a j k : ℕ) : ℕ := (a + j + k) * max a (max j k) + 1

/-- The Kronecker code (base `B₂`, bound `D₂`) of the part of the half-degree polynomial of the
box with exponents `0 ≠ (a', j', k') ≤ (a, j, k)`; `Z`, `B`, `D` describe the box. -/
def truncCode (Z B D a j k B₂ D₂ : ℕ) : ℕ :=
  ((List.range (a + 1)).flatMap fun a' ↦ (List.range (j + 1)).flatMap fun j' ↦
    (List.range (k + 1)).map fun k' ↦
      if a' + j' + k' = 0 then 0
      else digitAt Z B D (2 * a') (2 * j') (2 * k') * B₂ ^ kronPos D₂ a' j' k').sum

/-- `(a + j + k)!` times the coefficient of `q^a u^j v^k` in `log Z` of the box `L × W × W'`. -/
def logNum (L W W' a j k : ℕ) : ℤ :=
  ((List.range (a + j + k)).map fun r ↦
    (-1 : ℤ) ^ r * (((a + j + k).factorial / (r + 1) : ℕ) : ℤ) *
      ((digitAt
        (truncCode (boxZ L W W') (boxB L W W') (boxD L W W') a j k
          (powB L W W' (a + j + k)) (powD a j k) ^ (r + 1))
        (powB L W W' (a + j + k)) (powD a j k) a j k : ℕ) : ℤ)).sum

/-- `(a + j + k)!` times the coefficient of `q^a u^j v^k` in the reduced free energy `f`. -/
def cNum (a j k : ℕ) : ℤ :=
  ((List.range 2).flatMap fun e₀ ↦ (List.range 2).flatMap fun e₁ ↦ (List.range 2).map fun e₂ ↦
    (-1 : ℤ) ^ (e₀ + e₁ + e₂) * logNum (a + 1 - e₀) (j + 1 - e₁) (k + 1 - e₂) a j k).sum

end Ising3D
