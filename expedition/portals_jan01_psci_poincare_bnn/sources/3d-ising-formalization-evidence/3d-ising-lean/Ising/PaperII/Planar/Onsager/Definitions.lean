import Ising.PaperII.Planar.TransferMatrices.Clifford
import Ising.PaperII.Arithmetic.SpinReversal.Definitions

set_option autoImplicit false

/-!
# Onsager's formula for the square lattice: definitions (stage P2U)

The proof of `p2N_OnsagerFormula` (the theorem of Onsager cited in Appendix G of Paper II). Route:

1. **Cylinder.** `p2U_Zcyl n m` is the zero-field partition function of `m + 1` rows of length `n`,
   periodic along the rows (coupling `K₁`), with free ends in the other direction (coupling `K₂`).
   It differs from the free box by the `m + 1` bonds that close the rows.
2. **Transfer matrix in the flip basis.** A row function is expanded in the characters
   `σ ↦ ∏_{i ∈ S} σ_i`, `S ⊆ Fin n`. Multiplication by `σ_j σ_{j+1}` is `X_j X_{j+1}` (`p2U_J`),
   the link between two rows is diagonal, `(2 cosh K₂)^n tanh(K₂)^{|S|}`, and a free end is the
   state `S = ∅`. So `p2U_Zcyl n m = 2^n (2 cosh K₂)^{nm} ⟨∅| D (T D)^m |∅⟩` (`p2U_amp`).
3. **Free fermions.** `|∅⟩` is the vacuum of the Jordan–Wigner fermions and has even parity, so the
   whole computation stays in the even sector, where the closing bond is the antiperiodic one.
   With `n = 2q` the momenta are `±θ_p`, `θ_p = (2p + 1)π/(2q)` (`p2U_mode`), the pairs `(θ, -θ)`
   decouple, and the amplitude is the product over `p` of the `(0, 0)` entries of products of
   `2 × 2` matrices (`p2U_x`). No topological sign and no sum over sectors occurs.
4. **Limit.** First `m → ∞` at fixed `q` (largest eigenvalue `p2U_lam`), then `q → ∞`
   (Riemann sum), then the angular integral `∫ log(a - b cos φ) dφ`.

The factorization was checked numerically before the statements were fixed (`n = 2, 4, 6`,
`m + 1 ≤ 4`, random couplings, agreement to twelve digits).
-/

open Finset Matrix

namespace Ising3D

noncomputable section

/-! ### The cylinder -/

/-- `Σ_j σ_j σ_{j+1}` along a periodic row of length `n`; the row configuration is given by its set
`S` of minus spins, and `j + 1` is taken modulo `n`. -/
def p2U_row (n : ℕ) [NeZero n] (S : Finset (Fin n)) : ℝ :=
  ∑ j : Fin n, spin S j * spin S (j + 1)

/-- `Σ_j σ_j σ'_j` between two consecutive rows. -/
def p2U_link (n : ℕ) (S S' : Finset (Fin n)) : ℝ :=
  ∑ j : Fin n, spin S j * spin S' j

/-- The zero-field partition function of the cylinder: `m + 1` periodic rows of length `n` with
coupling `K₁` along the rows and `K₂` between consecutive rows, free at both ends. -/
def p2U_Zcyl (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) : ℝ :=
  ∑ S : Fin (m + 1) → Finset (Fin n),
    Real.exp (K₁ * ∑ y, p2U_row n (S y) + K₂ * ∑ y : Fin m, p2U_link n (S y.castSucc) (S y.succ))

/-! ### The transfer matrix in the flip basis -/

/-- The bond operator `X_j X_{j+1}` of a periodic row, `j + 1` modulo `n`: multiplication by
`σ_j σ_{j+1}` in the basis of characters. -/
def p2U_J (n : ℕ) [NeZero n] (j : Fin n) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  cubAT_X ℂ n j * cubAT_X ℂ n (j + 1)

/-- The row weight `∏_j (cosh K₁ + sinh K₁ X_j X_{j+1})`; the factors commute, the product is taken
in increasing order of `j`. -/
def p2U_D (n : ℕ) [NeZero n] (K₁ : ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  ((List.finRange n).map fun j ↦
    (Real.cosh K₁ : ℂ) • (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) +
      (Real.sinh K₁ : ℂ) • p2U_J n j).prod

/-- The link between two rows, divided by `(2 cosh K₂)^n`: the diagonal matrix
`tanh(K₂)^{|S|}`. -/
def p2U_T (n : ℕ) (K₂ : ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  cubAT_cPowN n (Real.tanh K₂ : ℂ)

/-- The amplitude `⟨∅| D (T D)^m |∅⟩`. -/
def p2U_amp (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) : ℂ :=
  (p2U_D n K₁ * (p2U_T n K₂ * p2U_D n K₁) ^ m) ∅ ∅

/-! ### One pair of momenta -/

/-- The momenta `θ_p = (2p + 1)π/(2q)`, `0 ≤ p < q`, of the antiperiodic row of length `2q`. -/
def p2U_mode (q : ℕ) (p : Fin q) : ℝ := (2 * (p : ℝ) + 1) * Real.pi / (2 * q)

/-- The row weight on the pair of momenta `(θ, -θ)`, basis (empty, occupied):
`exp(2K₁ [[-cos θ, sin θ], [sin θ, cos θ]])`. -/
def p2U_d (K₁ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ, Real.sinh (2 * K₁) * Real.sin θ;
    Real.sinh (2 * K₁) * Real.sin θ, Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ]

/-- The link on the pair of momenta: `diag(1, tanh² K₂)`. -/
def p2U_tau (K₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, Real.tanh K₂ ^ 2]

/-- The amplitude of one pair of momenta, the `(0, 0)` entry of `d (τ d)^m`. -/
def p2U_x (K₁ K₂ θ : ℝ) (m : ℕ) : ℝ := (p2U_d K₁ θ * (p2U_tau K₂ * p2U_d K₁ θ) ^ m) 0 0

/-- The trace of `τ d`. -/
def p2U_tr (K₁ K₂ θ : ℝ) : ℝ :=
  (Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ) +
    Real.tanh K₂ ^ 2 * (Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ)

/-- The largest eigenvalue of `τ d`, whose determinant is `tanh² K₂`. -/
def p2U_lam (K₁ K₂ θ : ℝ) : ℝ :=
  (p2U_tr K₁ K₂ θ + Real.sqrt (p2U_tr K₁ K₂ θ ^ 2 - 4 * Real.tanh K₂ ^ 2)) / 2

end

end Ising3D
