import OctonionicReality.AlgebrasAndTime
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Paper VI — Operational Sequential Lüders--Peirce Glennie G₈ Qutrit Protocol & Order-2→3 Transition
(`octonionic_reality_full.tex`: Section 8, `prop:five_witness_blindness`,
`prop:physics_2to3_necessity`, `thm:glennie_operational_protocol`, `cor:glennie_triple_vandermonde`,
`eq:qubit_clifford_embed`--`eq:glennie_triple_vandermonde`)

Formalizes all core algebraic, Clifford, Peirce, Vandermonde, and optimization theorems for
Paper VI's order-2 to order-3 phase transition and order-3 laboratory test:
1. **`glennie_associative_universal_null` (`eq:glennie_assoc_null`)**:
   For ANY associative ring with cyclic trace `tr(X Y) = tr(Y X)` (covering all real,
   complex, and quaternionic Hilbert spaces `H_n(ℝ/ℂ/ℍ)` of arbitrary dimension `n`),
   the operational scalar Glennie witness `Q_GL^op(A, B, C)` vanishes IDENTICALLY.
2. **`luders_peirce_spin1_dictionary` (`eq:luders_peirce_dict`)**:
   UNIVERSAL 54-variable proof for ALL `X, Y ∈ J₃(𝕆)`: setting
   `Π_+ = (X² + X)/2` and `Π_- = (X² - X)/2`, proves exact identities
   `U_X(Y) = 2 U_{Π_+}(Y) + 2 U_{Π_-}(Y) - U_{Π_+ + Π_-}(Y)` and
   `X ∘ Y = (1/2)(U_{Π_+}(Y) - U_{I - Π_+}(Y) - U_{Π_-}(Y) + U_{I - Π_-}(Y))`.
3. **`glennie_j3o_exact_mixing_and_antisymmetry` (`eq:glennie_poly`, `eq:glennie_mixing`)**:
   Evaluates `Q_GL^op(A, B, C(φ_⊥))` DIRECTLY in 27-dimensional `J₃(𝕆)` on the Paper VI
   rational witness family, proving `X³ = X`, exact quadratic mixing `(1408/15625) sin² φ_⊥`,
   and exact `A ↔ B` antisymmetry.
4. **`glennie_global_family_maximum` (`eq:glennie_max`)**:
   Global upper bound `|2 a₁² a₂ b₁ b₂ c₁² (b₂ c₂ + b₁ c₃)| ≤ 4 / 27` over all unit-sphere
   parameters with exact attainment `4 / 27`.
5. **`qubit_clifford_j2_embedding` (`prop:physics_2to3_necessity`(i), `eq:qubit_clifford_embed`)**:
   Explicit 9 real symmetric `16 × 16` `Cl(9, 0)` matrices built from canonical Fano octonion
   left-multiplications `L_{e_1}..L_{e_7}`, proving `{Γ_i, Γ_j} = 2 δ_{ij} I_{16}`, universal
   20-variable Jordan homomorphism `J₂(𝕆) ↪ Sym₁₆(ℝ)`, and injectivity (unconditional qubit blindness).
6. **`peirce_rank1_renewal_and_rank2_preservation` (`prop:physics_2to3_necessity`(iii), `eq:peirce_rank1_renewal`)**:
   Universal 27-variable memoryless Peirce-1 renewal `U_P(Y) = ⟨P, Y⟩ P` for both diagonal `E₁`
   and non-diagonal octonionic rank-1 idempotent `P_op2 ∈ 𝕆P²`, contrasting with coherent rank-2
   filter `U_{I - E₁}(Y)` preserving the full 10D `J₂(𝕆)` Peirce-0 block.
7. **`glennie_trace_identity_universal` & `glennie_gradient_and_gl3_closure` (`thm:glennie_operational_protocol`, `cor:glennie_triple_vandermonde`, `eq:glennie_witness_def`, `eq:glennie_triple_vandermonde`)**:
   Universal 81-variable Jordan trace identity `(1/3) ⟨G₈(A, B, C), C⟩_{J₃} = Q_GL^op(A, B, C)`,
   universal `A ↔ B` antisymmetry `Q_GL^op(B, A, C) = -Q_GL^op(A, B, C)`, universal 108-variable
   Jordan directional-gradient identity `D_C Q_GL^op[δC] = ⟨G₈(A, B, C), δC⟩_{J₃}`, and the
   complete algebraic closure deriving `tr(G₈) = 0`, `⟨G₈, A⟩ = 0`, third-slot shear invariance,
   `A ↔ C` antisymmetry, and total `S₃`-antisymmetry from Glennie degree-≤7 shift invariance
   and Shirshov--Cohn / Macdonald linearization.
8. **`glennie_vandermonde_and_binary_null` (`cor:glennie_triple_vandermonde`, `eq:glennie_triple_vandermonde`)**:
   Universal 81-variable `U_A` self-adjointness, universal rank-1 vanishing `Q_GL^op(A, B, P) = 0`,
   and universal homogeneous cubic Vandermonde factorization `f(λ₁,λ₂,λ₃) = -(1/2) f(1,0,-1) Δ(λ₁,λ₂,λ₃)`
   (binary-spectrum vanishing).
9. **`cayley_dickson_z2_parity_decoupling` (`thm:glennie_operational_protocol`(iii), `rem:glennie_empirical_scope`)**:
   Exact Cayley--Dickson `ℤ₂` parity involution `τ(a + b e₄) = a - b e₄ ∈ Stab_{G₂}(ℍ₀)` and its
   entrywise lift `τ̂ ∈ F₄ = Aut(J₃(𝕆))`: proves universally that `τ̂` preserves `∘`, `U_X`, `⟨·,·⟩`,
   and `Q_GL^op`, closes the `τ̂`-even associative subalgebra `H₃(ℍ₀)` identically under all Jordan
   products and Lüders--Peirce filters (proving Axioms O1--O4 alone cannot force `sin φ_⊥ > 0` for
   purely `ℍ₀`/EM qutrits without a `τ̂`-odd coupling), and enforces evenness `Q_GL^op(-φ_⊥) = Q_GL^op(φ_⊥)`.
-/

namespace OctonionicReality

open Common.Algebra ParticleTheory

/-! ### Part 1: Universal Vanishing of `Q_GL^op` in Every Associative Algebra (`eq:glennie_assoc_null`) -/

/-- **Universal Associative Null Theorem for `Q_GL^op`** (`eq:glennie_assoc_null`):
In any associative ring `R` equipped with a linear cyclic trace `tr` (`tr(xy) = tr(yx)`),
for ALL `A, B, C ∈ R`:
`tr(C * (B * A * (C * (A * B + B * A) * C) * A * B - A * B * (C * (A * B + B * A) * C) * B * A)) = 0`. -/
theorem glennie_associative_universal_null
    {R : Type*} [Ring R] (tr : R → ℝ)
    (htr_add : ∀ x y : R, tr (x + y) = tr x + tr y)
    (htr_sub : ∀ x y : R, tr (x - y) = tr x - tr y)
    (htr_cyc : ∀ x y : R, tr (x * y) = tr (y * x))
    (A B C : R) :
    let AB := A * B + B * A
    let UCAB := C * AB * C
    tr (C * (B * (A * UCAB * A) * B - A * (B * UCAB * B) * A)) = 0 := by
  dsimp only
  have h1 : C * (B * (A * (C * (A * B + B * A) * C) * A) * B) =
      (C * B * A) * (C * A * B * C * A * B) + (C * B * A * C * B * A) * (C * A * B) := by
    noncomm_ring
  have h2 : C * (A * (B * (C * (A * B + B * A) * C) * B) * A) =
      (C * A * B * C * A * B) * (C * B * A) + (C * A * B) * (C * B * A * C * B * A) := by
    noncomm_ring
  have hdiff : C * (B * (A * (C * (A * B + B * A) * C) * A) * B -
      A * (B * (C * (A * B + B * A) * C) * B) * A) =
      C * (B * (A * (C * (A * B + B * A) * C) * A) * B) -
      C * (A * (B * (C * (A * B + B * A) * C) * B) * A) := by
    rw [mul_sub]
  rw [hdiff, htr_sub, h1, h2, htr_add, htr_add,
      htr_cyc (C * B * A) (C * A * B * C * A * B),
      htr_cyc (C * B * A * C * B * A) (C * A * B)]
  ring

/-- Concrete matrix corollary: for all `n` and all `n × n` real matrices `A, B, C`,
the associative operational Glennie witness vanishes identically (`Matrix.trace_mul_comm`). -/
theorem glennie_real_matrix_null {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    let AB := A * B + B * A
    let UCAB := C * AB * C
    Matrix.trace (C * (B * (A * UCAB * A) * B - A * (B * UCAB * B) * A)) = 0 :=
  glennie_associative_universal_null Matrix.trace
    (fun _ _ => Matrix.trace_add _ _)
    (fun _ _ => Matrix.trace_sub _ _)
    (fun _ _ => Matrix.trace_mul_comm _ _)
    A B C

/-! ### Part 2: Universal 54-Variable Lüders--Peirce Dictionary on `J₃(𝕆)` -/

/-- Bilinearized Jordan helper lemmas (keeping all proofs algebraic without component blowup). -/
private lemma j3_mul_add_left (X Y Z : J3Oct) :
    J3Oct.jMul (X + Y) Z = J3Oct.jMul X Z + J3Oct.jMul Y Z := by
  rw [j3_mul_comm, j3_mul_add_right, j3_mul_comm Z X, j3_mul_comm Z Y]

private lemma j3_mul_sub_left (X Y Z : J3Oct) :
    J3Oct.jMul (X - Y) Z = J3Oct.jMul X Z - J3Oct.jMul Y Z := by
  rw [j3_mul_comm, j3_mul_sub_right, j3_mul_comm Z X, j3_mul_comm Z Y]

private lemma j3_mul_one_left (X : J3Oct) : J3Oct.jMul (1 : J3Oct) X = X := by
  rw [j3_mul_comm, j3_mul_one_right]

local macro "j3_lin_ring" : tactic =>
  `(tactic| (apply J3Oct.ext
             · simp only [j3_add_d1, j3_sub_d1, j3_smul_d1, j3_neg_d1]; ring
             · simp only [j3_add_d2, j3_sub_d2, j3_smul_d2, j3_neg_d2]; ring
             · simp only [j3_add_d3, j3_sub_d3, j3_smul_d3, j3_neg_d3]; ring
             · ext <;> (simp only [j3_add_x1, j3_sub_x1, j3_smul_x1, j3_neg_x1,
                 Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
                 Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
                 Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
                 Oct.neg_c0, Oct.neg_c1, Oct.neg_c2, Oct.neg_c3, Oct.neg_c4, Oct.neg_c5, Oct.neg_c6, Oct.neg_c7]; ring)
             · ext <;> (simp only [j3_add_x2, j3_sub_x2, j3_smul_x2, j3_neg_x2,
                 Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
                 Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
                 Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
                 Oct.neg_c0, Oct.neg_c1, Oct.neg_c2, Oct.neg_c3, Oct.neg_c4, Oct.neg_c5, Oct.neg_c6, Oct.neg_c7]; ring)
             · ext <;> (simp only [j3_add_x3, j3_sub_x3, j3_smul_x3, j3_neg_x3,
                 Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
                 Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
                 Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
                 Oct.neg_c0, Oct.neg_c1, Oct.neg_c2, Oct.neg_c3, Oct.neg_c4, Oct.neg_c5, Oct.neg_c6, Oct.neg_c7]; ring)))

/-- Parallelogram law for the quadratic operator `U_P(Y)` on `J₃(𝕆)`:
`U_{P + Q}(Y) + U_{P - Q}(Y) = 2 U_P(Y) + 2 U_Q(Y)` for ALL `P, Q, Y ∈ J₃(𝕆)`. -/
private lemma jQuadRep_parallelogram (P Q Y : J3Oct) :
    jQuadRep (P + Q) Y + jQuadRep (P - Q) Y = (2 : ℝ) • jQuadRep P Y + (2 : ℝ) • jQuadRep Q Y := by
  unfold jQuadRep
  rw [← j3_mul_self (P + Q), ← j3_mul_self (P - Q), ← j3_mul_self P, ← j3_mul_self Q]
  simp only [j3_mul_add_left, j3_mul_add_right, j3_mul_sub_left, j3_mul_sub_right]
  rw [j3_mul_comm Q P]
  j3_lin_ring

/-- Linearization identity for `U_P(Y) - U_{I - P}(Y) = 2 (P ∘ Y) - Y` for ALL `P, Y ∈ J₃(𝕆)`. -/
private lemma jQuadRep_sub_complement (P Y : J3Oct) :
    jQuadRep P Y - jQuadRep ((1 : J3Oct) - P) Y = (2 : ℝ) • J3Oct.jMul P Y - Y := by
  unfold jQuadRep
  rw [← j3_mul_self ((1 : J3Oct) - P), ← j3_mul_self P]
  simp only [j3_mul_sub_left, j3_mul_sub_right, j3_mul_one_left, j3_mul_one_right]
  j3_lin_ring

/-- **Universal 54-Variable Spin-1 Lüders--Peirce Dictionary on `J₃(𝕆)`** (`eq:luders_peirce_dict`):
For ALL `X, Y ∈ J₃(𝕆)` (all 54 real coordinates), setting
`Π_+ = (X² + X)/2` and `Π_- = (X² - X)/2` (which are the exact spectral projectors when `X³ = X`):
1. `U_X(Y) = 2 U_{Π_+}(Y) + 2 U_{Π_-}(Y) - U_{Π_+ + Π_-}(Y)`;
2. `X ∘ Y = (1/2)(U_{Π_+}(Y) - U_{I - Π_+}(Y) - U_{Π_-}(Y) + U_{I - Π_-}(Y))`. -/
theorem luders_peirce_spin1_dictionary (X Y : J3Oct) :
    let X2 := J3Oct.jSq X
    let Pp := (1 / 2 : ℝ) • (X2 + X)
    let Pm := (1 / 2 : ℝ) • (X2 - X)
    jQuadRep X Y = (2 : ℝ) • jQuadRep Pp Y + (2 : ℝ) • jQuadRep Pm Y - jQuadRep (Pp + Pm) Y ∧
    J3Oct.jMul X Y = (1 / 2 : ℝ) • (jQuadRep Pp Y - jQuadRep ((1 : J3Oct) - Pp) Y -
      jQuadRep Pm Y + jQuadRep ((1 : J3Oct) - Pm) Y) := by
  dsimp only
  set Pp : J3Oct := (1 / 2 : ℝ) • (J3Oct.jSq X + X)
  set Pm : J3Oct := (1 / 2 : ℝ) • (J3Oct.jSq X - X)
  have hsub : Pp - Pm = X := by
    apply J3Oct.ext
    · simp [Pp, Pm]; ring
    · simp [Pp, Pm]; ring
    · simp [Pp, Pm]; ring
    · ext <;> simp [Pp, Pm] <;> ring
    · ext <;> simp [Pp, Pm] <;> ring
    · ext <;> simp [Pp, Pm] <;> ring
  constructor
  · have hpar := jQuadRep_parallelogram Pp Pm Y
    rw [hsub] at hpar
    apply J3Oct.ext
    · have h := congr_arg J3Oct.d1 hpar; simp at h ⊢; linarith
    · have h := congr_arg J3Oct.d2 hpar; simp at h ⊢; linarith
    · have h := congr_arg J3Oct.d3 hpar; simp at h ⊢; linarith
    · have h := congr_arg J3Oct.x1 hpar
      ext <;> [have hc := congr_arg Oct.c0 h; have hc := congr_arg Oct.c1 h;
               have hc := congr_arg Oct.c2 h; have hc := congr_arg Oct.c3 h;
               have hc := congr_arg Oct.c4 h; have hc := congr_arg Oct.c5 h;
               have hc := congr_arg Oct.c6 h; have hc := congr_arg Oct.c7 h] <;>
        (simp at hc ⊢; linarith)
    · have h := congr_arg J3Oct.x2 hpar
      ext <;> [have hc := congr_arg Oct.c0 h; have hc := congr_arg Oct.c1 h;
               have hc := congr_arg Oct.c2 h; have hc := congr_arg Oct.c3 h;
               have hc := congr_arg Oct.c4 h; have hc := congr_arg Oct.c5 h;
               have hc := congr_arg Oct.c6 h; have hc := congr_arg Oct.c7 h] <;>
        (simp at hc ⊢; linarith)
    · have h := congr_arg J3Oct.x3 hpar
      ext <;> [have hc := congr_arg Oct.c0 h; have hc := congr_arg Oct.c1 h;
               have hc := congr_arg Oct.c2 h; have hc := congr_arg Oct.c3 h;
               have hc := congr_arg Oct.c4 h; have hc := congr_arg Oct.c5 h;
               have hc := congr_arg Oct.c6 h; have hc := congr_arg Oct.c7 h] <;>
        (simp at hc ⊢; linarith)
  · have hp := jQuadRep_sub_complement Pp Y
    have hm := jQuadRep_sub_complement Pm Y
    have hmul : J3Oct.jMul Pp Y - J3Oct.jMul Pm Y = J3Oct.jMul X Y := by
      rw [← j3_mul_sub_left, hsub]
    have hrhs : jQuadRep Pp Y - jQuadRep ((1 : J3Oct) - Pp) Y -
        jQuadRep Pm Y + jQuadRep ((1 : J3Oct) - Pm) Y =
        (jQuadRep Pp Y - jQuadRep ((1 : J3Oct) - Pp) Y) -
        (jQuadRep Pm Y - jQuadRep ((1 : J3Oct) - Pm) Y) := by j3_lin_ring
    rw [hrhs, hp, hm]
    have hdiff : ((2 : ℝ) • J3Oct.jMul Pp Y - Y) - ((2 : ℝ) • J3Oct.jMul Pm Y - Y) =
        (2 : ℝ) • (J3Oct.jMul Pp Y - J3Oct.jMul Pm Y) := by j3_lin_ring
    rw [hdiff, hmul]
    j3_lin_ring

/-! ### Part 3: Exact 27D `J₃(𝕆)` Evaluation of `Q_GL^op(A, B, C(φ_⊥)) = (1408/15625) sin² φ_⊥` -/

/-- Jordan trace inner product `⟨X, Y⟩_{J₃} = tr(X ∘ Y)` on `J₃(𝕆)`. -/
noncomputable def jIP (X Y : J3Oct) : ℝ := J3Oct.tr (J3Oct.jMul X Y)

/-- Operational scalar Glennie witness `Q_GL^op(A, B, C) = ⟨C, (U_B U_A - U_A U_B) U_C (A ∘ B)⟩`
directly on 27-dimensional `J₃(𝕆)` (`eq:glennie_witness_def`). -/
noncomputable def jQop (A B C : J3Oct) : ℝ :=
  let UCAB := jQuadRep C (J3Oct.jMul A B)
  jIP C (jQuadRep B (jQuadRep A UCAB) - jQuadRep A (jQuadRep B UCAB))

/-- Off-diagonal Hermitian basis generators `F₁₂(u)`, `F₂₃(u)`, `F₃₁(u)` in `J₃(𝕆)`. -/
def jF12 (u : Oct) : J3Oct := ⟨0, 0, 0, 0, 0, u⟩
def jF23 (u : Oct) : J3Oct := ⟨0, 0, 0, u, 0, 0⟩
def jF31 (u : Oct) : J3Oct := ⟨0, 0, 0, 0, u, 0⟩

/-- Paper VI rational witness observables `A_op`, `B_op`, and `φ_⊥`-mixed `C_op(φ_⊥)`
(`eq:glennie_mixing`). -/
noncomputable def glennieA : J3Oct :=
  ⟨0, 0, 0, ⟨4 / 5, 0, 0, 0, 0, 0, 0, 0⟩, 0, ⟨0, 3 / 5, 0, 0, 0, 0, 0, 0⟩⟩

noncomputable def glennieB : J3Oct :=
  ⟨0, 0, 0, 0, ⟨4 / 5, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 3 / 5, 0, 0, 0, 0, 0⟩⟩

noncomputable def glennieC (phi : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, 0, 0, (2 / 3 : ℝ) * Real.cos phi, (2 / 3 : ℝ) * Real.sin phi, 0, 0, 0⟩,
   ⟨0, 0, (2 / 3 : ℝ), 0, 0, 0, 0, 0⟩,
   ⟨(1 / 3 : ℝ), 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Closed-form intermediate 27D vectors in `J₃(𝕆)` for the exact 6-step evaluation. -/
private noncomputable def glennieAB : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, -(6 / 25 : ℝ), 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 0, -(6 / 25 : ℝ), 0, 0, 0, 0, 0⟩,
   ⟨(8 / 25 : ℝ), 0, 0, 0, 0, 0, 0, 0⟩⟩

private noncomputable def glennieUCAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, (8 / 75 : ℝ), 0, -(8 / 225 : ℝ) * c, -(8 / 225 : ℝ) * s, 0, 0, 0⟩,
   ⟨-(8 / 75 : ℝ) * c, 0, -(8 / 225 : ℝ), 0, 0, 0, 0, -(8 / 75 : ℝ) * s⟩,
   ⟨-(4 / 225 : ℝ), 0, -(4 / 75 : ℝ) * c, 0, 0, (4 / 75 : ℝ) * s, 0, 0⟩⟩

private noncomputable def glennieUA_UCAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, -(112 / 1875 : ℝ), 0, (272 / 5625 : ℝ) * c, (272 / 5625 : ℝ) * s, 0, 0, 0⟩,
   0,
   ⟨-(28 / 625 : ℝ), 0, (68 / 1875 : ℝ) * c, 0, 0, -(68 / 1875 : ℝ) * s, 0, 0⟩⟩

private noncomputable def glennieUB_UA_UCAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   0,
   ⟨(272 / 15625 : ℝ) * c, 0, (336 / 15625 : ℝ), 0, 0, 0, 0, -(272 / 15625 : ℝ) * s⟩,
   ⟨(252 / 15625 : ℝ), 0, (204 / 15625 : ℝ) * c, 0, 0, (204 / 15625 : ℝ) * s, 0, 0⟩⟩

private noncomputable def glennieUB_UCAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   0,
   ⟨-(176 / 1875 : ℝ) * c, 0, (176 / 5625 : ℝ), 0, 0, 0, 0, (176 / 1875 : ℝ) * s⟩,
   ⟨(44 / 1875 : ℝ), 0, -(44 / 625 : ℝ) * c, 0, 0, -(44 / 625 : ℝ) * s, 0, 0⟩⟩

private noncomputable def glennieUA_UB_UCAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, -(176 / 15625 : ℝ), 0, (528 / 15625 : ℝ) * c, -(528 / 15625 : ℝ) * s, 0, 0, 0⟩,
   0,
   ⟨-(132 / 15625 : ℝ), 0, (396 / 15625 : ℝ) * c, 0, 0, (396 / 15625 : ℝ) * s, 0, 0⟩⟩

private noncomputable def glennieA2 : J3Oct :=
  ⟨(9 / 25 : ℝ), (1 : ℝ), (16 / 25 : ℝ),
   0,
   ⟨0, (-12 / 25 : ℝ), 0, 0, 0, 0, 0, 0⟩,
   0⟩

private noncomputable def glennieB2 : J3Oct :=
  ⟨(1 : ℝ), (9 / 25 : ℝ), (16 / 25 : ℝ),
   ⟨0, 0, (-12 / 25 : ℝ), 0, 0, 0, 0, 0⟩,
   0,
   0⟩

private noncomputable def glennieC2 (c s : ℝ) : J3Oct :=
  ⟨(5 / 9 : ℝ), (5 / 9 : ℝ), (8 / 9 : ℝ),
   ⟨0, 0, (-2 / 9 : ℝ), 0, 0, 0, 0, 0⟩,
   ⟨0, 0, 0, (-2 / 9 : ℝ) * c, (-2 / 9 : ℝ) * s, 0, 0, 0⟩,
   ⟨0, (4 / 9 : ℝ) * c, 0, 0, 0, 0, (4 / 9 : ℝ) * s, 0⟩⟩

private noncomputable def glennieC_AB (c s : ℝ) : J3Oct :=
  ⟨(-4 / 75 : ℝ), (8 / 75 : ℝ), (-4 / 25 : ℝ),
   ⟨0, 0, (-1 / 15 : ℝ), 0, 0, 0, 0, 0⟩,
   ⟨0, (1 / 25 : ℝ), 0, (-8 / 75 : ℝ) * c, (-8 / 75 : ℝ) * s, 0, 0, 0⟩,
   ⟨0, (-2 / 25 : ℝ) * c, 0, (2 / 25 : ℝ), 0, 0, (-2 / 25 : ℝ) * s, 0⟩⟩

private noncomputable def glennieA_UCAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, (4 / 125 : ℝ) * c, 0, (-4 / 375 : ℝ), 0, 0, (-4 / 125 : ℝ) * s, 0⟩,
   ⟨(-44 / 1125 : ℝ), 0, (4 / 375 : ℝ) * c, 0, 0, (-4 / 375 : ℝ) * s, 0, 0⟩,
   ⟨(-16 / 375 : ℝ) * c, 0, (16 / 1125 : ℝ), 0, 0, 0, 0, (16 / 375 : ℝ) * s⟩⟩

private noncomputable def glennieB_UA (c s : ℝ) : J3Oct :=
  ⟨(68 / 3125 : ℝ) * c, (68 / 3125 : ℝ) * c, 0,
   ⟨(-56 / 3125 : ℝ), 0, (-136 / 9375 : ℝ) * c, 0, 0, (136 / 9375 : ℝ) * s, 0, 0⟩,
   ⟨0, (-136 / 9375 : ℝ) * c, 0, (-56 / 3125 : ℝ), 0, 0, (-136 / 9375 : ℝ) * s, 0⟩,
   ⟨0, (224 / 9375 : ℝ), 0, (-544 / 28125 : ℝ) * c, (-544 / 28125 : ℝ) * s, 0, 0, 0⟩⟩

private noncomputable def glennieB_UCAB (c s : ℝ) : J3Oct :=
  ⟨(-44 / 375 : ℝ) * c, (-4 / 125 : ℝ) * c, (-32 / 375 : ℝ) * c,
   ⟨(4 / 1125 : ℝ), 0, (4 / 75 : ℝ) * c, 0, 0, (4 / 375 : ℝ) * s, 0, 0⟩,
   ⟨0, (4 / 375 : ℝ) * c, 0, (4 / 125 : ℝ), 0, 0, (4 / 375 : ℝ) * s, 0⟩,
   ⟨0, (-16 / 375 : ℝ), 0, (16 / 1125 : ℝ) * c, (16 / 1125 : ℝ) * s, 0, 0, 0⟩⟩

private noncomputable def glennieA_UB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, (88 / 3125 : ℝ) * c, 0, (88 / 9375 : ℝ), 0, 0, (88 / 3125 : ℝ) * s, 0⟩,
   ⟨(88 / 9375 : ℝ), 0, (88 / 3125 : ℝ) * c, 0, 0, (88 / 3125 : ℝ) * s, 0, 0⟩,
   ⟨(-352 / 9375 : ℝ) * c, 0, (-352 / 28125 : ℝ), 0, 0, 0, 0, (-352 / 9375 : ℝ) * s⟩⟩

local macro "j3_oct_unfold" : tactic =>
  `(tactic| simp only [
    glennieA, glennieB, glennieC, glennieAB,
    glennieA2, glennieB2, glennieC2, glennieC_AB, glennieUCAB,
    glennieA_UCAB, glennieUA_UCAB, glennieB_UA, glennieUB_UA_UCAB,
    glennieB_UCAB, glennieUB_UCAB, glennieA_UB, glennieUA_UB_UCAB,
    J3Oct.jMul, J3Oct.jSq, octDot, octConj, Oct.normSq,
    j3_sub_d1, j3_sub_d2, j3_sub_d3, j3_sub_x1, j3_sub_x2, j3_sub_x3,
    j3_smul_d1, j3_smul_d2, j3_smul_d3, j3_smul_x1, j3_smul_x2, j3_smul_x3,
    j3_add_d1, j3_add_d2, j3_add_d3, j3_add_x1, j3_add_x2, j3_add_x3,
    Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
    Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
    Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
    Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
    Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3,
    Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
    Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
    Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
    Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3,
    Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7])

local macro "j3_ext_ring" : tactic =>
  `(tactic| (apply J3Oct.ext
             · j3_oct_unfold; ring
             · j3_oct_unfold; ring
             · j3_oct_unfold; ring
             · ext <;> (j3_oct_unfold; ring)
             · ext <;> (j3_oct_unfold; ring)
             · ext <;> (j3_oct_unfold; ring)))

local macro "j3_ext_nlinarith" h:ident : tactic =>
  `(tactic| (apply J3Oct.ext
             · j3_oct_unfold; nlinarith [$h]
             · j3_oct_unfold; nlinarith [$h]
             · j3_oct_unfold; nlinarith [$h]
             · ext <;> (j3_oct_unfold; nlinarith [$h])
             · ext <;> (j3_oct_unfold; nlinarith [$h])
             · ext <;> (j3_oct_unfold; nlinarith [$h])))

private lemma glennieA_sq : J3Oct.jSq glennieA = glennieA2 := by j3_ext_ring

private lemma glennieB_sq : J3Oct.jSq glennieB = glennieB2 := by j3_ext_ring

private lemma glennieC_sq (phi : ℝ) :
    J3Oct.jSq (glennieC phi) = glennieC2 (Real.cos phi) (Real.sin phi) := by
  have hsc : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  j3_ext_nlinarith hsc

private lemma glennieA_spin1 : J3Oct.jMul glennieA (J3Oct.jSq glennieA) = glennieA := by
  rw [glennieA_sq]; j3_ext_ring

private lemma glennieB_spin1 : J3Oct.jMul glennieB (J3Oct.jSq glennieB) = glennieB := by
  rw [glennieB_sq]; j3_ext_ring

private lemma glennieC_spin1 (phi : ℝ) :
    J3Oct.jMul (glennieC phi) (J3Oct.jSq (glennieC phi)) = glennieC phi := by
  rw [glennieC_sq]
  have hsc : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  j3_ext_nlinarith hsc

private lemma glennieA_jMul_glennieB : J3Oct.jMul glennieA glennieB = glennieAB := by j3_ext_ring

private lemma glennie_step_C_AB (phi : ℝ) :
    J3Oct.jMul (glennieC phi) glennieAB = glennieC_AB (Real.cos phi) (Real.sin phi) := by
  have hsc : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  j3_ext_nlinarith hsc

private noncomputable def glennieC_CAB (c s : ℝ) : J3Oct :=
  ⟨0, 0, 0,
   ⟨0, (-1 / 30 : ℝ), 0, (-2 / 75 : ℝ) * c, (-2 / 75 : ℝ) * s, 0, 0, 0⟩,
   ⟨(-2 / 75 : ℝ) * c, 0, (-13 / 150 : ℝ), 0, 0, 0, 0, (-2 / 75 : ℝ) * s⟩,
   ⟨(1 / 15 : ℝ), 0, (-1 / 75 : ℝ) * c, 0, 0, (1 / 75 : ℝ) * s, 0, 0⟩⟩

private lemma glennie_step_C_CAB (phi : ℝ) :
    J3Oct.jMul (glennieC phi) (glennieC_AB (Real.cos phi) (Real.sin phi)) =
      glennieC_CAB (Real.cos phi) (Real.sin phi) := by
  have hsc : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  apply J3Oct.ext
  · simp only [glennieC, glennieC_AB, glennieC_CAB, J3Oct.jMul, octDot]; nlinarith [hsc]
  · simp only [glennieC, glennieC_AB, glennieC_CAB, J3Oct.jMul, octDot]; nlinarith [hsc]
  · simp only [glennieC, glennieC_AB, glennieC_CAB, J3Oct.jMul, octDot]; nlinarith [hsc]
  · ext <;> (simp only [glennieC, glennieC_AB, glennieC_CAB, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; nlinarith [hsc])
  · ext <;> (simp only [glennieC, glennieC_AB, glennieC_CAB, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; nlinarith [hsc])
  · ext <;> (simp only [glennieC, glennieC_AB, glennieC_CAB, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; nlinarith [hsc])

private lemma glennie_step_UCAB (phi : ℝ) :
    jQuadRep (glennieC phi) glennieAB = glennieUCAB (Real.cos phi) (Real.sin phi) := by
  have hsc : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  unfold jQuadRep
  rw [glennie_step_C_AB, glennie_step_C_CAB, glennieC_sq]
  apply J3Oct.ext
  · simp only [glennieC2, glennieAB, glennieC_CAB, glennieUCAB, J3Oct.jMul, octDot, j3_sub_d1, j3_smul_d1]; nlinarith [hsc]
  · simp only [glennieC2, glennieAB, glennieC_CAB, glennieUCAB, J3Oct.jMul, octDot, j3_sub_d2, j3_smul_d2]; nlinarith [hsc]
  · simp only [glennieC2, glennieAB, glennieC_CAB, glennieUCAB, J3Oct.jMul, octDot, j3_sub_d3, j3_smul_d3]; nlinarith [hsc]
  · ext <;> (simp only [glennieC2, glennieAB, glennieC_CAB, glennieUCAB, J3Oct.jMul, octConj, j3_sub_x1, j3_smul_x1,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; nlinarith [hsc])
  · ext <;> (simp only [glennieC2, glennieAB, glennieC_CAB, glennieUCAB, J3Oct.jMul, octConj, j3_sub_x2, j3_smul_x2,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; nlinarith [hsc])
  · ext <;> (simp only [glennieC2, glennieAB, glennieC_CAB, glennieUCAB, J3Oct.jMul, octConj, j3_sub_x3, j3_smul_x3,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; nlinarith [hsc])

private lemma glennie_step_UA_UCAB (c s : ℝ) :
    jQuadRep glennieA (glennieUCAB c s) = glennieUA_UCAB c s := by
  have h1 : J3Oct.jMul glennieA (glennieUCAB c s) = glennieA_UCAB c s := by j3_ext_ring
  unfold jQuadRep
  rw [h1, glennieA_sq]
  j3_ext_ring

private lemma glennie_step_UB_UA_UCAB (c s : ℝ) :
    jQuadRep glennieB (glennieUA_UCAB c s) = glennieUB_UA_UCAB c s := by
  have h1 : J3Oct.jMul glennieB (glennieUA_UCAB c s) = glennieB_UA c s := by j3_ext_ring
  have h2 : J3Oct.jMul glennieB (glennieB_UA c s) =
      ⟨0, 0, 0,
       ⟨0, (-28 / 1875 : ℝ), 0, (68 / 5625 : ℝ) * c, (68 / 5625 : ℝ) * s, 0, 0, 0⟩,
       ⟨(204 / 15625 : ℝ) * c, 0, (84 / 15625 : ℝ), 0, 0, 0, 0, (-68 / 15625 : ℝ) * s⟩,
       ⟨(-112 / 15625 : ℝ), 0, (884 / 46875 : ℝ) * c, 0, 0, (-272 / 46875 : ℝ) * s, 0, 0⟩⟩ := by
    j3_ext_ring
  unfold jQuadRep
  rw [h1, h2, glennieB_sq]
  j3_ext_ring

private lemma glennie_step_UB_UCAB (c s : ℝ) :
    jQuadRep glennieB (glennieUCAB c s) = glennieUB_UCAB c s := by
  have h1 : J3Oct.jMul glennieB (glennieUCAB c s) = glennieB_UCAB c s := by j3_ext_ring
  unfold jQuadRep
  rw [h1, glennieB_sq]
  j3_ext_ring

private lemma glennie_step_UA_UB_UCAB (c s : ℝ) :
    jQuadRep glennieA (glennieUB_UCAB c s) = glennieUA_UB_UCAB c s := by
  have h1 : J3Oct.jMul glennieA (glennieUB_UCAB c s) = glennieA_UB c s := by j3_ext_ring
  unfold jQuadRep
  rw [h1, glennieA_sq]
  j3_ext_ring

/-- **Exact 27D `J₃(𝕆)` Glennie `G₈` Mixing Law & `A ↔ B` Antisymmetry**
(`thm:glennie_operational_protocol`, `eq:glennie_witness_def`, `eq:glennie_mixing`):
1. `A`, `B`, and `C(φ_⊥)` are exact spin-1 observables (`X³ = X`) for all `φ_⊥ ∈ ℝ`.
2. Direct 27-dimensional evaluation in `J₃(𝕆)` yields the exact quadratic `ℍ₀⊥`-mixing law
   `Q_GL^op(A, B, C(φ_⊥)) = (1408 / 15625) sin² φ_⊥` for all `φ_⊥ ∈ ℝ`.
3. Swapping `A ↔ B` reverses the sign identically:
   `Q_GL^op(B, A, C(φ_⊥)) = -Q_GL^op(A, B, C(φ_⊥))`. -/
theorem glennie_j3o_exact_mixing_and_antisymmetry (phi : ℝ) :
    J3Oct.jMul glennieA (J3Oct.jSq glennieA) = glennieA ∧
    J3Oct.jMul glennieB (J3Oct.jSq glennieB) = glennieB ∧
    J3Oct.jMul (glennieC phi) (J3Oct.jSq (glennieC phi)) = glennieC phi ∧
    jQop glennieA glennieB (glennieC phi) = (1408 / 15625 : ℝ) * Real.sin phi ^ 2 ∧
    jQop glennieB glennieA (glennieC phi) = -jQop glennieA glennieB (glennieC phi) := by
  refine ⟨glennieA_spin1, glennieB_spin1, glennieC_spin1 phi, ?_, ?_⟩
  · unfold jQop jIP
    dsimp only
    rw [glennieA_jMul_glennieB, glennie_step_UCAB, glennie_step_UA_UCAB,
        glennie_step_UB_UA_UCAB, glennie_step_UB_UCAB, glennie_step_UA_UB_UCAB]
    have hsc : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
    simp [glennieC, glennieUB_UA_UCAB, glennieUA_UB_UCAB, J3Oct.tr, J3Oct.jMul, octDot]
    nlinarith [hsc]
  · unfold jQop jIP
    dsimp only
    rw [j3_mul_comm glennieB glennieA]
    set X := jQuadRep glennieB (jQuadRep glennieA (jQuadRep (glennieC phi) (J3Oct.jMul glennieA glennieB)))
    set Y := jQuadRep glennieA (jQuadRep glennieB (jQuadRep (glennieC phi) (J3Oct.jMul glennieA glennieB)))
    simp [J3Oct.tr, J3Oct.jMul, octDot]
    ring

/-! ### Part 4: Exact Global Family Maximum `4/27` (`eq:glennie_max`) -/

/-- **Exact Global Family Maximum `4/27` over Unit Spheres** (`eq:glennie_max`):
1. For ALL real parameters `(a1, a2)`, `(b1, b2)`, `(c1, c2, c3)` on the unit spheres
   `a1^2 + a2^2 = 1`, `b1^2 + b2^2 = 1`, `c1^2 + c2^2 + c3^2 = 1`,
   `|2 a1^2 a2 b1 b2 c1^2 (b2 c2 + b1 c3)| ≤ 4 / 27`.
2. Equality `4 / 27` is attained at `(√(2/3), √(1/3); 1/√2, 1/√2; √(2/3), 1/√6, 1/√6)`. -/
theorem glennie_global_family_maximum
    (a1 a2 b1 b2 c1 c2 c3 : ℝ)
    (ha : a1 ^ 2 + a2 ^ 2 = 1)
    (hb : b1 ^ 2 + b2 ^ 2 = 1)
    (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) :
    |2 * a1 ^ 2 * a2 * b1 * b2 * c1 ^ 2 * (b2 * c2 + b1 * c3)| ≤ 4 / 27 ∧
    2 * (Real.sqrt (2 / 3)) ^ 2 * Real.sqrt (1 / 3) * Real.sqrt (1 / 2) * Real.sqrt (1 / 2) *
      (Real.sqrt (2 / 3)) ^ 2 *
      (Real.sqrt (1 / 2) * Real.sqrt (1 / 6) + Real.sqrt (1 / 2) * Real.sqrt (1 / 6)) = 4 / 27 := by
  constructor
  · have hA : a1 ^ 4 * a2 ^ 2 ≤ 4 / 27 := by
      have ha2 : a2 ^ 2 = 1 - a1 ^ 2 := by linarith
      rw [ha2]
      have hfac : 4 / 27 - a1 ^ 4 * (1 - a1 ^ 2) =
          (3 * a1 ^ 2 - 2) ^ 2 * (3 * a1 ^ 2 + 1) / 27 := by ring
      have hnn : 0 ≤ (3 * a1 ^ 2 - 2) ^ 2 * (3 * a1 ^ 2 + 1) / 27 := by positivity
      linarith
    have hB : b1 ^ 2 * b2 ^ 2 ≤ 1 / 4 := by
      have hb2 : b2 ^ 2 = 1 - b1 ^ 2 := by linarith
      rw [hb2]
      nlinarith [sq_nonneg (b1 ^ 2 - 1 / 2)]
    have hCS : (b2 * c2 + b1 * c3) ^ 2 ≤ 1 - c1 ^ 2 := by
      have hcs : (b2 * c2 + b1 * c3) ^ 2 + (b2 * c3 - b1 * c2) ^ 2 =
          (b1 ^ 2 + b2 ^ 2) * (c2 ^ 2 + c3 ^ 2) := by ring
      rw [hb, one_mul] at hcs
      nlinarith [sq_nonneg (b2 * c3 - b1 * c2), hc]
    have hC : c1 ^ 4 * (b2 * c2 + b1 * c3) ^ 2 ≤ 4 / 27 := by
      have h1 : c1 ^ 4 * (b2 * c2 + b1 * c3) ^ 2 ≤ c1 ^ 4 * (1 - c1 ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      have h2 : c1 ^ 4 * (1 - c1 ^ 2) ≤ 4 / 27 := by
        have hfac : 4 / 27 - c1 ^ 4 * (1 - c1 ^ 2) =
            (3 * c1 ^ 2 - 2) ^ 2 * (3 * c1 ^ 2 + 1) / 27 := by ring
        have hnn : 0 ≤ (3 * c1 ^ 2 - 2) ^ 2 * (3 * c1 ^ 2 + 1) / 27 := by positivity
        linarith
      linarith
    have hsq : (2 * a1 ^ 2 * a2 * b1 * b2 * c1 ^ 2 * (b2 * c2 + b1 * c3)) ^ 2 ≤ (4 / 27) ^ 2 := by
      have hrew : (2 * a1 ^ 2 * a2 * b1 * b2 * c1 ^ 2 * (b2 * c2 + b1 * c3)) ^ 2 =
          4 * (a1 ^ 4 * a2 ^ 2) * (b1 ^ 2 * b2 ^ 2) * (c1 ^ 4 * (b2 * c2 + b1 * c3) ^ 2) := by ring
      rw [hrew]
      have h1 : (a1 ^ 4 * a2 ^ 2) * (b1 ^ 2 * b2 ^ 2) ≤ (4 / 27) * (1 / 4) :=
        mul_le_mul hA hB (by positivity) (by norm_num)
      have h2 : ((a1 ^ 4 * a2 ^ 2) * (b1 ^ 2 * b2 ^ 2)) * (c1 ^ 4 * (b2 * c2 + b1 * c3) ^ 2) ≤
          ((4 / 27) * (1 / 4)) * (4 / 27) :=
        mul_le_mul h1 hC (by positivity) (by norm_num)
      linarith
    have habs : |2 * a1 ^ 2 * a2 * b1 * b2 * c1 ^ 2 * (b2 * c2 + b1 * c3)| ≤ |4 / 27| :=
      sq_le_sq.mp hsq
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 27)] using habs
  · have h23 : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    have h1316 : Real.sqrt (1 / 3) * (Real.sqrt (1 / 2) * Real.sqrt (1 / 6)) = 1 / 6 := by
      have h1 : Real.sqrt (1 / 2) * Real.sqrt (1 / 6) = Real.sqrt (1 / 12) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      rw [h1, ← Real.sqrt_mul (by norm_num)]
      have : (1 / 3 : ℝ) * (1 / 12) = (1 / 6) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    calc 2 * (Real.sqrt (2 / 3)) ^ 2 * Real.sqrt (1 / 3) * Real.sqrt (1 / 2) * Real.sqrt (1 / 2) *
          (Real.sqrt (2 / 3)) ^ 2 *
          (Real.sqrt (1 / 2) * Real.sqrt (1 / 6) + Real.sqrt (1 / 2) * Real.sqrt (1 / 6))
        = 2 * (Real.sqrt (2 / 3)) ^ 2 * (Real.sqrt (2 / 3)) ^ 2 *
          (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) *
          (2 * (Real.sqrt (1 / 3) * (Real.sqrt (1 / 2) * Real.sqrt (1 / 6)))) := by ring
      _ = 2 * (2 / 3) * (2 / 3) * (1 / 2) * (2 * (1 / 6)) := by rw [h23, h12, h1316]
      _ = 4 / 27 := by norm_num

/-! ### Part 5: Physical Order-2 → Order-3 Phase Transition (`prop:physics_2to3_necessity`, `cor:glennie_triple_vandermonde`) -/

/-- 10-dimensional octonionic qubit Jordan algebra `J₂(𝕆) ≅ ℝ ⊕ ℝ⁹`
(`prop:physics_2to3_necessity`(i), `eq:qubit_clifford_embed`). -/
@[ext]
structure J2Oct where
  alpha : ℝ
  vec : Fin 9 → ℝ

/-- Spin-factor Jordan product on `J₂(𝕆)`:
`(α, v) ∘ (β, w) = (αβ + ⟨v, w⟩, α w + β v)`. -/
def j2Mul (X Y : J2Oct) : J2Oct :=
  ⟨X.alpha * Y.alpha + ∑ k : Fin 9, X.vec k * Y.vec k,
   fun k => X.alpha * Y.vec k + Y.alpha * X.vec k⟩

/-- Canonical Fano octonion left-multiplication matrices `L_{e_a}` (`a = 1..7`) over `ℤ`,
matching the 7 oriented Fano triples `(1,2,3), (1,4,5), (2,4,6), (3,4,7), (1,7,6), (2,5,7), (3,6,5)`
of `Common.Algebra.Oct` (`eq:fano_triples`). -/
private def octLZ (a : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j =>
    match a.val + 1, i.val, j.val with
    -- e_a * e_0 = +e_a and e_a * e_a = -e_0
    | k, r, 0 => if r == k then 1 else 0
    | k, 0, c => if c == k then -1 else 0
    -- (1,2,3)
    | 1, 3, 2 => 1 | 1, 2, 3 => -1 | 2, 1, 3 => 1 | 2, 3, 1 => -1 | 3, 2, 1 => 1 | 3, 1, 2 => -1
    -- (1,4,5)
    | 1, 5, 4 => 1 | 1, 4, 5 => -1 | 4, 1, 5 => 1 | 4, 5, 1 => -1 | 5, 4, 1 => 1 | 5, 1, 4 => -1
    -- (2,4,6)
    | 2, 6, 4 => 1 | 2, 4, 6 => -1 | 4, 2, 6 => 1 | 4, 6, 2 => -1 | 6, 4, 2 => 1 | 6, 2, 4 => -1
    -- (3,4,7)
    | 3, 7, 4 => 1 | 3, 4, 7 => -1 | 4, 3, 7 => 1 | 4, 7, 3 => -1 | 7, 4, 3 => 1 | 7, 3, 4 => -1
    -- (1,7,6)
    | 1, 6, 7 => 1 | 1, 7, 6 => -1 | 7, 1, 6 => 1 | 7, 6, 1 => -1 | 6, 7, 1 => 1 | 6, 1, 7 => -1
    -- (2,5,7)
    | 2, 7, 5 => 1 | 2, 5, 7 => -1 | 5, 2, 7 => 1 | 5, 7, 2 => -1 | 7, 5, 2 => 1 | 7, 2, 5 => -1
    -- (3,6,5)
    | 3, 5, 6 => 1 | 3, 6, 5 => -1 | 6, 3, 5 => 1 | 6, 5, 3 => -1 | 5, 6, 3 => 1 | 5, 3, 6 => -1
    | _, _, _ => 0

private lemma octLZ_skew (a : Fin 7) : (octLZ a).transpose = -octLZ a := by
  revert a; decide

private lemma octLZ_anticomm (a b : Fin 7) :
    octLZ a * octLZ b + octLZ b * octLZ a = if a = b then (-2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  revert a b; decide

private lemma octLZ_trace (a : Fin 7) : Matrix.trace (octLZ a) = 0 := by
  revert a; decide

private def octLR (a : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  (octLZ a).map (Int.castRingHom ℝ)

private lemma octLR_skew (a : Fin 7) : (octLR a).transpose = -octLR a := by
  ext i j
  have h := congr_fun (congr_fun (octLZ_skew a) i) j
  simp only [octLR, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
  change ((octLZ a j i : ℤ) : ℝ) = -((octLZ a i j : ℤ) : ℝ)
  exact_mod_cast h

private lemma octLR_anticomm (a b : Fin 7) :
    octLR a * octLR b + octLR b * octLR a =
      if a = b then (-2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0 := by
  ext i j
  have hZ := congr_fun (congr_fun (octLZ_anticomm a b) i) j
  have hL : (octLR a * octLR b + octLR b * octLR a) i j =
      (((octLZ a * octLZ b + octLZ b * octLZ a) i j : ℤ) : ℝ) := by
    simp [octLR, Matrix.mul_apply]
  rw [hL, hZ]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  · simp [hab]

/-- Nine explicit real symmetric `16 × 16` Clifford `Cl(9, 0)` generators
`Γ₁..Γ₉ ∈ Sym₁₆(ℝ)` indexed on `Fin 8 ⊕ Fin 8` (`eq:qubit_clifford_embed`):
`Γ₁..Γ₇ = [[0, L_{e_a}], [-L_{e_a}, 0]]`, `Γ₈ = [[0, I₈], [I₈, 0]]`, `Γ₉ = [[I₈, 0], [0, -I₈]]`. -/
def cliffGamma (k : Fin 9) : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  if h : k.val < 7 then
    Matrix.fromBlocks 0 (octLR ⟨k.val, h⟩) (-octLR ⟨k.val, h⟩) 0
  else if k.val = 7 then
    Matrix.fromBlocks 0 1 1 0
  else
    Matrix.fromBlocks 1 0 0 (-1)

/-- Faithful Jordan embedding `ι_Cl : J₂(𝕆) ↪ Sym₁₆(ℝ)` (`eq:qubit_clifford_embed`). -/
def cliffEmbed (X : J2Oct) : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  X.alpha • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) + ∑ k : Fin 9, X.vec k • cliffGamma k

private lemma cliffGamma_symm (k : Fin 9) : (cliffGamma k).transpose = cliffGamma k := by
  unfold cliffGamma
  split_ifs with h1 h2
  · rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, octLR_skew]
    simp
  · rw [Matrix.fromBlocks_transpose]; simp
  · rw [Matrix.fromBlocks_transpose]; simp

private lemma cliffGamma_anticomm (i j : Fin 9) :
    cliffGamma i * cliffGamma j + cliffGamma j * cliffGamma i =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) else 0 := by
  unfold cliffGamma
  by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
  · simp only [hi, hj, ↓reduceDIte]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    have hac := octLR_anticomm ⟨i.val, hi⟩ ⟨j.val, hj⟩
    by_cases hij : i = j
    · subst hij
      have hsame : (⟨i.val, hi⟩ : Fin 7) = ⟨i.val, hi⟩ := rfl
      simp only [hsame, ↓reduceIte] at hac
      simp only [↓reduceIte, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
        Matrix.mul_neg, Matrix.neg_mul]
      have hdiag : -(octLR ⟨i.val, hi⟩ * octLR ⟨i.val, hi⟩) + -(octLR ⟨i.val, hi⟩ * octLR ⟨i.val, hi⟩) =
          (2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
        calc -(octLR ⟨i.val, hi⟩ * octLR ⟨i.val, hi⟩) + -(octLR ⟨i.val, hi⟩ * octLR ⟨i.val, hi⟩)
            = -(octLR ⟨i.val, hi⟩ * octLR ⟨i.val, hi⟩ + octLR ⟨i.val, hi⟩ * octLR ⟨i.val, hi⟩) := by abel
          _ = -((-2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by rw [hac]
          _ = (2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by ext p q; simp
      rw [hdiag]
      ext (p | p) (q | q) <;> simp [Matrix.one_apply]
    · have hne7 : (⟨i.val, hi⟩ : Fin 7) ≠ ⟨j.val, hj⟩ := by
        intro heq; exact hij (Fin.ext (congr_arg (fun x : Fin 7 => x.val) heq))
      simp only [hne7, ↓reduceIte] at hac
      simp only [hij, ↓reduceIte, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
        Matrix.mul_neg, Matrix.neg_mul]
      have hzero : -(octLR ⟨i.val, hi⟩ * octLR ⟨j.val, hj⟩) + -(octLR ⟨j.val, hj⟩ * octLR ⟨i.val, hi⟩) = 0 := by
        calc -(octLR ⟨i.val, hi⟩ * octLR ⟨j.val, hj⟩) + -(octLR ⟨j.val, hj⟩ * octLR ⟨i.val, hi⟩)
            = -(octLR ⟨i.val, hi⟩ * octLR ⟨j.val, hj⟩ + octLR ⟨j.val, hj⟩ * octLR ⟨i.val, hi⟩) := by abel
          _ = -0 := by rw [hac]
          _ = 0 := by simp
      rw [hzero]; simp
  · have hij : i ≠ j := by intro heq; subst heq; exact hj hi
    simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte]
    split_ifs <;>
      (rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp)
  · have hij : i ≠ j := by intro heq; subst heq; exact hi hj
    simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte]
    split_ifs <;>
      (rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp)
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hi7 : i.val = 7 <;> by_cases hj7 : j.val = 7
    · have hij : i = j := Fin.ext (hi7.trans hj7.symm)
      simp only [hj7, hij, ↓reduceIte]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      ext (p | p) (q | q) <;> simp [Matrix.one_apply]
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · have hij : i ≠ j := by intro heq; subst heq; exact hj7 hi7
      simp only [hi7, hj7, hij, ↓reduceIte]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp
    · have hij : i ≠ j := by intro heq; subst heq; exact hi7 hj7
      simp only [hi7, hj7, hij, ↓reduceIte]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]; simp
    · have hi8 : i.val = 8 := by omega
      have hj8 : j.val = 8 := by omega
      have hij : i = j := Fin.ext (hi8.trans hj8.symm)
      simp only [hj7, hij, ↓reduceIte]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      ext (p | p) (q | q) <;> simp [Matrix.one_apply]
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num

private lemma cliffGamma_trace (k : Fin 9) : Matrix.trace (cliffGamma k) = 0 := by
  unfold cliffGamma
  split_ifs <;> simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- **Faithful Clifford Embedding `J₂(𝕆) ↪ Sym₁₆(ℝ)` & Unconditional Qubit Blindness**
(`prop:physics_2to3_necessity`(i), `eq:qubit_clifford_embed`):
1. All 9 explicit generators `Γ₁..Γ₉ ∈ Sym₁₆(ℝ)` (built from canonical Fano `L_{e_1}..L_{e_7}`)
   are real symmetric and obey exact `Cl(9, 0)` anticommutation `{Γ_i, Γ_j} = 2 δ_{ij} I_{16}`.
2. For ALL `X, Y ∈ J₂(𝕆)` (all 20 real coordinates), `ι_Cl(X ∘ Y) = (1/2)(ι_Cl(X) ι_Cl(Y) + ι_Cl(Y) ι_Cl(X))`.
3. `ι_Cl` is strictly injective (`ι_Cl(X) = ι_Cl(Y) → X = Y`). -/
theorem qubit_clifford_j2_embedding :
    (∀ k : Fin 9, (cliffGamma k).transpose = cliffGamma k) ∧
    (∀ i j : Fin 9, cliffGamma i * cliffGamma j + cliffGamma j * cliffGamma i =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) else 0) ∧
    (∀ X Y : J2Oct, cliffEmbed (j2Mul X Y) =
      (1 / 2 : ℝ) • (cliffEmbed X * cliffEmbed Y + cliffEmbed Y * cliffEmbed X)) ∧
    Function.Injective cliffEmbed := by
  refine ⟨cliffGamma_symm, cliffGamma_anticomm, ?_, ?_⟩
  · intro X Y
    unfold cliffEmbed j2Mul
    have hsum :
        (∑ i : Fin 9, X.vec i • cliffGamma i) * (∑ j : Fin 9, Y.vec j • cliffGamma j) +
        (∑ j : Fin 9, Y.vec j • cliffGamma j) * (∑ i : Fin 9, X.vec i • cliffGamma i) =
        (2 * ∑ k : Fin 9, X.vec k * Y.vec k) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (Y.vec j * X.vec i) • (cliffGamma j * cliffGamma i))]
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin 9,
          (∑ j : Fin 9, (X.vec i * Y.vec j) • (cliffGamma i * cliffGamma j)) +
          (∑ j : Fin 9, (Y.vec j * X.vec i) • (cliffGamma j * cliffGamma i)) =
          (2 * (X.vec i * Y.vec i)) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) := by
        intro i
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j : Fin 9,
            (X.vec i * Y.vec j) • (cliffGamma i * cliffGamma j) +
            (Y.vec j * X.vec i) • (cliffGamma j * cliffGamma i) =
            if i = j then (2 * (X.vec i * Y.vec i)) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) else 0 := by
          intro j
          rw [mul_comm (Y.vec j) (X.vec i), ← smul_add, cliffGamma_anticomm]
          split_ifs with hij
          · subst hij; rw [smul_smul]; ring_nf
          · simp
        simp_rw [hterm]
        simp
      simp_rw [hinner]
      rw [← Finset.sum_smul, ← Finset.mul_sum]
    have hexp :
        (X.alpha • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) + ∑ i, X.vec i • cliffGamma i) *
        (Y.alpha • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) + ∑ j, Y.vec j • cliffGamma j) +
        (Y.alpha • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) + ∑ j, Y.vec j • cliffGamma j) *
        (X.alpha • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) + ∑ i, X.vec i • cliffGamma i) =
        (2 * (X.alpha * Y.alpha + ∑ k, X.vec k * Y.vec k)) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) +
        ∑ k : Fin 9, (2 * (X.alpha * Y.vec k + Y.alpha * X.vec k)) • cliffGamma k := by
      set SX := ∑ i : Fin 9, X.vec i • cliffGamma i
      set SY := ∑ j : Fin 9, Y.vec j • cliffGamma j
      calc (X.alpha • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) + SX) * (Y.alpha • 1 + SY) +
            (Y.alpha • 1 + SY) * (X.alpha • 1 + SX)
          = (X.alpha * Y.alpha + Y.alpha * X.alpha) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) +
            (SX * SY + SY * SX) +
            ((X.alpha • SY + X.alpha • SY) + (Y.alpha • SX + Y.alpha • SX)) := by
              simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
                smul_smul, add_smul]
              abel
        _ = (2 * (X.alpha * Y.alpha + ∑ k, X.vec k * Y.vec k)) • (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) +
            ∑ k : Fin 9, (2 * (X.alpha * Y.vec k + Y.alpha * X.vec k)) • cliffGamma k := by
              rw [hsum, ← add_smul]
              have hsc1 : X.alpha * Y.alpha + Y.alpha * X.alpha + 2 * ∑ k, X.vec k * Y.vec k =
                  2 * (X.alpha * Y.alpha + ∑ k, X.vec k * Y.vec k) := by ring
              rw [hsc1]
              congr 1
              simp only [SX, SY, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1; ring
    rw [hexp, smul_add, smul_smul, Finset.smul_sum]
    congr 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]; congr 1; ring
  · intro X Y hXY
    have htr1 : Matrix.trace (1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) = 16 := by
      simp [Matrix.trace]
    have htr_embed : ∀ Z : J2Oct, Matrix.trace (cliffEmbed Z) = 16 * Z.alpha := by
      intro Z
      simp [cliffEmbed, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, cliffGamma_trace, htr1]
      ring
    have halpha : X.alpha = Y.alpha := by
      have h := congr_arg Matrix.trace hXY
      rw [htr_embed, htr_embed] at h
      linarith
    have htr_mul : ∀ Z : J2Oct, ∀ k : Fin 9, Matrix.trace (cliffEmbed Z * cliffGamma k) = 16 * Z.vec k := by
      intro Z k
      unfold cliffEmbed
      rw [add_mul, Matrix.smul_mul, one_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_smul,
          cliffGamma_trace, smul_zero, zero_add, Matrix.trace_sum]
      have hterm : ∀ j : Fin 9, Matrix.trace ((Z.vec j • cliffGamma j) * cliffGamma k) =
          if j = k then 16 * Z.vec k else 0 := by
        intro j
        rw [Matrix.smul_mul, Matrix.trace_smul]
        have hac := cliffGamma_anticomm j k
        have htr_ac := congr_arg Matrix.trace hac
        rw [Matrix.trace_add, Matrix.trace_mul_comm (cliffGamma k) (cliffGamma j)] at htr_ac
        split_ifs at htr_ac ⊢ with hjk
        · subst hjk
          rw [Matrix.trace_smul, htr1] at htr_ac
          simp only [smul_eq_mul] at htr_ac
          have htk : Matrix.trace (cliffGamma j * cliffGamma j) = 16 := by linarith
          rw [htk]; simp; ring
        · simp at htr_ac
          have htk : Matrix.trace (cliffGamma j * cliffGamma k) = 0 := by linarith
          rw [htk]; simp
      simp_rw [hterm]
      simp
    apply J2Oct.ext halpha
    ext k
    have h := congr_arg (fun M => Matrix.trace (M * cliffGamma k)) hXY
    rw [htr_mul, htr_mul] at h
    linarith

/-- Diagonal rank-1 primitive idempotent `E₁ = diag(1, 0, 0) ∈ 𝕆P²`. -/
def e1Proj : J3Oct := ⟨1, 0, 0, 0, 0, 0⟩

/-- Explicit non-diagonal octonionic rank-1 primitive idempotent `P_op2 ∈ 𝕆P²`
with `r₁ = 1/3`, `u₂ = (2/3) e₁`, `u₃ = (2/3) e₄` (matching `octonionic_reality_check.py`). -/
noncomputable def pOp2 : J3Oct :=
  ⟨(1 / 9 : ℝ), (4 / 9 : ℝ), (4 / 9 : ℝ),
   ⟨0, 0, 0, 0, 0, (-4 / 9 : ℝ), 0, 0⟩,
   ⟨0, 0, 0, 0, (2 / 9 : ℝ), 0, 0, 0⟩,
   ⟨0, (-2 / 9 : ℝ), 0, 0, 0, 0, 0, 0⟩⟩

private noncomputable def pOp2Mul (Y : J3Oct) : J3Oct :=
  ⟨(1 / 9 : ℝ) * Y.d1 + (-2 / 9 : ℝ) * Y.x3.c1 + (2 / 9 : ℝ) * Y.x2.c4,
   (4 / 9 : ℝ) * Y.d2 + (-2 / 9 : ℝ) * Y.x3.c1 + (-4 / 9 : ℝ) * Y.x1.c5,
   (4 / 9 : ℝ) * Y.d3 + (2 / 9 : ℝ) * Y.x2.c4 + (-4 / 9 : ℝ) * Y.x1.c5,
   ⟨(4 / 9 : ℝ) * Y.x1.c0 + (1 / 9 : ℝ) * Y.x2.c1 + (-1 / 9 : ℝ) * Y.x3.c4,
    (4 / 9 : ℝ) * Y.x1.c1 + (1 / 9 : ℝ) * Y.x2.c0 + (-1 / 9 : ℝ) * Y.x3.c5,
    (4 / 9 : ℝ) * Y.x1.c2 + (1 / 9 : ℝ) * Y.x2.c3 + (-1 / 9 : ℝ) * Y.x3.c6,
    (4 / 9 : ℝ) * Y.x1.c3 + (-1 / 9 : ℝ) * Y.x2.c2 + (-1 / 9 : ℝ) * Y.x3.c7,
    (4 / 9 : ℝ) * Y.x1.c4 + (1 / 9 : ℝ) * Y.x2.c5 + (-1 / 9 : ℝ) * Y.x3.c0,
    (4 / 9 : ℝ) * Y.x1.c5 + (-2 / 9 : ℝ) * Y.d2 + (-2 / 9 : ℝ) * Y.d3 + (-1 / 9 : ℝ) * Y.x2.c4 + (1 / 9 : ℝ) * Y.x3.c1,
    (4 / 9 : ℝ) * Y.x1.c6 + (-1 / 9 : ℝ) * Y.x2.c7 + (1 / 9 : ℝ) * Y.x3.c2,
    (4 / 9 : ℝ) * Y.x1.c7 + (1 / 9 : ℝ) * Y.x2.c6 + (1 / 9 : ℝ) * Y.x3.c3⟩,
   ⟨(5 / 18 : ℝ) * Y.x2.c0 + (2 / 9 : ℝ) * Y.x3.c5 + (1 / 9 : ℝ) * Y.x1.c1,
    (5 / 18 : ℝ) * Y.x2.c1 + (2 / 9 : ℝ) * Y.x3.c4 + (1 / 9 : ℝ) * Y.x1.c0,
    (5 / 18 : ℝ) * Y.x2.c2 + (-2 / 9 : ℝ) * Y.x3.c7 + (-1 / 9 : ℝ) * Y.x1.c3,
    (5 / 18 : ℝ) * Y.x2.c3 + (2 / 9 : ℝ) * Y.x3.c6 + (1 / 9 : ℝ) * Y.x1.c2,
    (5 / 18 : ℝ) * Y.x2.c4 + (1 / 9 : ℝ) * Y.d3 + (1 / 9 : ℝ) * Y.d1 + (-2 / 9 : ℝ) * Y.x3.c1 + (-1 / 9 : ℝ) * Y.x1.c5,
    (5 / 18 : ℝ) * Y.x2.c5 + (2 / 9 : ℝ) * Y.x3.c0 + (1 / 9 : ℝ) * Y.x1.c4,
    (5 / 18 : ℝ) * Y.x2.c6 + (-2 / 9 : ℝ) * Y.x3.c3 + (1 / 9 : ℝ) * Y.x1.c7,
    (5 / 18 : ℝ) * Y.x2.c7 + (2 / 9 : ℝ) * Y.x3.c2 + (-1 / 9 : ℝ) * Y.x1.c6⟩,
   ⟨(5 / 18 : ℝ) * Y.x3.c0 + (2 / 9 : ℝ) * Y.x2.c5 + (-1 / 9 : ℝ) * Y.x1.c4,
    (5 / 18 : ℝ) * Y.x3.c1 + (-1 / 9 : ℝ) * Y.d1 + (-1 / 9 : ℝ) * Y.d2 + (-2 / 9 : ℝ) * Y.x2.c4 + (1 / 9 : ℝ) * Y.x1.c5,
    (5 / 18 : ℝ) * Y.x3.c2 + (2 / 9 : ℝ) * Y.x2.c7 + (1 / 9 : ℝ) * Y.x1.c6,
    (5 / 18 : ℝ) * Y.x3.c3 + (-2 / 9 : ℝ) * Y.x2.c6 + (1 / 9 : ℝ) * Y.x1.c7,
    (5 / 18 : ℝ) * Y.x3.c4 + (2 / 9 : ℝ) * Y.x2.c1 + (-1 / 9 : ℝ) * Y.x1.c0,
    (5 / 18 : ℝ) * Y.x3.c5 + (2 / 9 : ℝ) * Y.x2.c0 + (-1 / 9 : ℝ) * Y.x1.c1,
    (5 / 18 : ℝ) * Y.x3.c6 + (2 / 9 : ℝ) * Y.x2.c3 + (-1 / 9 : ℝ) * Y.x1.c2,
    (5 / 18 : ℝ) * Y.x3.c7 + (-2 / 9 : ℝ) * Y.x2.c2 + (-1 / 9 : ℝ) * Y.x1.c3⟩⟩

private lemma pOp2_jMul_eq (Y : J3Oct) : J3Oct.jMul pOp2 Y = pOp2Mul Y := by
  apply J3Oct.ext
  · simp only [pOp2, pOp2Mul, J3Oct.jMul, octDot]; ring
  · simp only [pOp2, pOp2Mul, J3Oct.jMul, octDot]; ring
  · simp only [pOp2, pOp2Mul, J3Oct.jMul, octDot]; ring
  · ext <;> (simp only [pOp2, pOp2Mul, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
  · ext <;> (simp only [pOp2, pOp2Mul, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
  · ext <;> (simp only [pOp2, pOp2Mul, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)

/-- **Memoryless Peirce-1 Renewal vs. Coherent Rank-2 Preservation**
(`prop:physics_2to3_necessity`(iii), `eq:peirce_rank1_renewal`):
1. Diagonal `E₁` and non-diagonal octonionic `P_op2 ∈ 𝕆P²` are exact rank-1 idempotents
   (`P² = P`, `tr(P) = 1`) obeying UNIVERSAL 27-variable memoryless Peirce-1 renewal
   `U_P(Y) = ⟨P, Y⟩_{J_3} P` for ALL `Y ∈ J₃(𝕆)`.
2. Coherent rank-2 filter `I₃ - E₁` preserves the entire 10-dimensional lower-right
   `J₂(𝕆)` Peirce-0 block `(d₂, d₃, x₁)` identically for ALL `Y ∈ J₃(𝕆)`. -/
theorem peirce_rank1_renewal_and_rank2_preservation (Y : J3Oct) :
    J3Oct.jSq e1Proj = e1Proj ∧ J3Oct.tr e1Proj = 1 ∧
    jQuadRep e1Proj Y = jIP e1Proj Y • e1Proj ∧
    J3Oct.jSq pOp2 = pOp2 ∧ J3Oct.tr pOp2 = 1 ∧
    jQuadRep pOp2 Y = jIP pOp2 Y • pOp2 ∧
    jQuadRep ((1 : J3Oct) - e1Proj) Y = ⟨0, Y.d2, Y.d3, Y.x1, 0, 0⟩ := by
  have he1_sq : J3Oct.jSq e1Proj = e1Proj := by
    apply J3Oct.ext
    · simp [e1Proj, J3Oct.jSq, Oct.normSq]
    · simp [e1Proj, J3Oct.jSq, Oct.normSq]
    · simp [e1Proj, J3Oct.jSq, Oct.normSq]
    · ext <;> simp [e1Proj, J3Oct.jSq, octConj]
    · ext <;> simp [e1Proj, J3Oct.jSq, octConj]
    · ext <;> simp [e1Proj, J3Oct.jSq, octConj]
  have hp2 : J3Oct.jSq pOp2 = pOp2 := by
    apply J3Oct.ext
    · simp only [pOp2, J3Oct.jSq, Oct.normSq]; ring
    · simp only [pOp2, J3Oct.jSq, Oct.normSq]; ring
    · simp only [pOp2, J3Oct.jSq, Oct.normSq]; ring
    · ext <;> (simp only [pOp2, J3Oct.jSq, octConj, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
        Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7, Oct.smul_c0, Oct.smul_c1, Oct.smul_c2,
        Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7, Oct.mul_c0, Oct.mul_c1,
        Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
    · ext <;> (simp only [pOp2, J3Oct.jSq, octConj, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
        Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7, Oct.smul_c0, Oct.smul_c1, Oct.smul_c2,
        Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7, Oct.mul_c0, Oct.mul_c1,
        Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
    · ext <;> (simp only [pOp2, J3Oct.jSq, octConj, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
        Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7, Oct.smul_c0, Oct.smul_c1, Oct.smul_c2,
        Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7, Oct.mul_c0, Oct.mul_c1,
        Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
  refine ⟨he1_sq, by simp [e1Proj, J3Oct.tr], ?_, hp2, by simp [pOp2, J3Oct.tr]; norm_num, ?_, ?_⟩
  · unfold jQuadRep jIP
    have he1_mul : ∀ Z : J3Oct,
        J3Oct.jMul e1Proj Z = ⟨Z.d1, 0, 0, 0, (1 / 2 : ℝ) • Z.x2, (1 / 2 : ℝ) • Z.x3⟩ := by
      intro Z
      apply J3Oct.ext
      · simp only [e1Proj, J3Oct.jMul, octDot, Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
          Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7]; ring
      · simp only [e1Proj, J3Oct.jMul, octDot, Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
          Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7]; ring
      · simp only [e1Proj, J3Oct.jMul, octDot, Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
          Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7]; ring
      · ext <;> (simp only [e1Proj, J3Oct.jMul, octConj,
          Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
          Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
          Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
          Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
      · ext <;> (simp only [e1Proj, J3Oct.jMul, octConj,
          Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
          Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
          Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
          Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
      · ext <;> (simp only [e1Proj, J3Oct.jMul, octConj,
          Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
          Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
          Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
          Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
    rw [he1_sq, he1_mul Y, he1_mul]
    apply J3Oct.ext
    · simp only [e1Proj, J3Oct.tr, j3_sub_d1, j3_smul_d1]; ring
    · simp only [e1Proj, J3Oct.tr, j3_sub_d2, j3_smul_d2]; ring
    · simp only [e1Proj, J3Oct.tr, j3_sub_d3, j3_smul_d3]; ring
    · ext <;> (simp only [e1Proj, J3Oct.tr, j3_sub_x1, j3_smul_x1,
        Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
    · ext <;> (simp only [e1Proj, J3Oct.tr, j3_sub_x2, j3_smul_x2,
        Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
    · ext <;> (simp only [e1Proj, J3Oct.tr, j3_sub_x3, j3_smul_x3,
        Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
  · unfold jQuadRep jIP
    rw [hp2, pOp2_jMul_eq Y, pOp2_jMul_eq (pOp2Mul Y)]
    apply J3Oct.ext
    · simp only [pOp2, pOp2Mul, J3Oct.tr, j3_sub_d1, j3_smul_d1]; ring
    · simp only [pOp2, pOp2Mul, J3Oct.tr, j3_sub_d2, j3_smul_d2]; ring
    · simp only [pOp2, pOp2Mul, J3Oct.tr, j3_sub_d3, j3_smul_d3]; ring
    · ext <;> (simp only [pOp2, pOp2Mul, J3Oct.tr, j3_sub_x1, j3_smul_x1,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
    · ext <;> (simp only [pOp2, pOp2Mul, J3Oct.tr, j3_sub_x2, j3_smul_x2,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
    · ext <;> (simp only [pOp2, pOp2Mul, J3Oct.tr, j3_sub_x3, j3_smul_x3,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
  · unfold jQuadRep
    have hcomp : (1 : J3Oct) - e1Proj = ⟨0, 1, 1, 0, 0, 0⟩ := by
      apply J3Oct.ext
      · simp [e1Proj]
      · simp [e1Proj]
      · simp [e1Proj]
      · ext <;> simp [e1Proj]
      · ext <;> simp [e1Proj]
      · ext <;> simp [e1Proj]
    have hcomp_sq : J3Oct.jSq (⟨0, 1, 1, 0, 0, 0⟩ : J3Oct) = ⟨0, 1, 1, 0, 0, 0⟩ := by
      apply J3Oct.ext
      · simp [J3Oct.jSq, Oct.normSq]
      · simp [J3Oct.jSq, Oct.normSq]
      · simp [J3Oct.jSq, Oct.normSq]
      · ext <;> simp [J3Oct.jSq, octConj]
      · ext <;> simp [J3Oct.jSq, octConj]
      · ext <;> simp [J3Oct.jSq, octConj]
    have hmul_comp : ∀ Z : J3Oct,
        J3Oct.jMul (⟨0, 1, 1, 0, 0, 0⟩ : J3Oct) Z =
        ⟨0, Z.d2, Z.d3, Z.x1, (1 / 2 : ℝ) • Z.x2, (1 / 2 : ℝ) • Z.x3⟩ := by
      intro Z
      apply J3Oct.ext
      · simp only [J3Oct.jMul, octDot, Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
          Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7]; ring
      · simp only [J3Oct.jMul, octDot, Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
          Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7]; ring
      · simp only [J3Oct.jMul, octDot, Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3,
          Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7]; ring
      · ext <;> (simp only [J3Oct.jMul, octConj,
          Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
          Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
          Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
          Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
      · ext <;> (simp only [J3Oct.jMul, octConj,
          Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
          Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
          Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
          Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
      · ext <;> (simp only [J3Oct.jMul, octConj,
          Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
          Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
          Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
          Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
    rw [hcomp, hcomp_sq, hmul_comp Y, hmul_comp]
    apply J3Oct.ext
    · simp only [j3_sub_d1, j3_smul_d1]; ring
    · simp only [j3_sub_d2, j3_smul_d2]; ring
    · simp only [j3_sub_d3, j3_smul_d3]; ring
    · ext <;> (simp only [j3_sub_x1, j3_smul_x1,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
    · ext <;> (simp only [j3_sub_x2, j3_smul_x2,
        Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)
    · ext <;> (simp only [j3_sub_x3, j3_smul_x3,
        Oct.zero_c0, Oct.zero_c1, Oct.zero_c2, Oct.zero_c3, Oct.zero_c4, Oct.zero_c5, Oct.zero_c6, Oct.zero_c7,
        Oct.sub_c0, Oct.sub_c1, Oct.sub_c2, Oct.sub_c3, Oct.sub_c4, Oct.sub_c5, Oct.sub_c6, Oct.sub_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7]; ring)

/-- Universal Jordan trace-form symmetry `⟨X, A ∘ Y⟩ = ⟨A ∘ X, Y⟩` across all 81 real variables of `J₃(𝕆)`. -/
lemma jIP_jMul_symm (A X Y : J3Oct) :
    jIP X (J3Oct.jMul A Y) = jIP (J3Oct.jMul A X) Y := by
  unfold jIP
  simp only [J3Oct.tr, J3Oct.jMul, octDot, octConj,
    Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
    Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
    Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]
  ring

/-- Universal self-adjointness `⟨X, U_A(Y)⟩ = ⟨U_A(X), Y⟩` of the quadratic operator `U_A` on `J₃(𝕆)`. -/
lemma jQuadRep_self_adjoint (A X Y : J3Oct) :
    jIP X (jQuadRep A Y) = jIP (jQuadRep A X) Y := by
  unfold jQuadRep
  have hsub : ∀ U V W : J3Oct, jIP U (V - W) = jIP U V - jIP U W := fun U V W => by
    unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring
  have hsubL : ∀ U V W : J3Oct, jIP (U - V) W = jIP U W - jIP V W := fun U V W => by
    unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring
  have hsmul : ∀ r : ℝ, ∀ U V : J3Oct, jIP U (r • V) = r * jIP U V := fun r U V => by
    unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring
  have hsmulL : ∀ r : ℝ, ∀ U V : J3Oct, jIP (r • U) V = r * jIP U V := fun r U V => by
    unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring
  rw [hsub, hsubL, hsmul, hsmulL]
  rw [jIP_jMul_symm A X (J3Oct.jMul A Y), jIP_jMul_symm A (J3Oct.jMul A X) Y,
      jIP_jMul_symm (J3Oct.jSq A) X Y]

/-- Jordan triple product `{P, Q, R} = 2 ((P ∘ Q) ∘ R + (R ∘ Q) ∘ P - (P ∘ R) ∘ Q)` on `J₃(𝕆)`
(`thm:glennie_operational_protocol`, `eq:glennie_witness_def`). -/
noncomputable def jTriple (P Q R : J3Oct) : J3Oct :=
  (2 : ℝ) • (J3Oct.jMul (J3Oct.jMul P Q) R +
             J3Oct.jMul (J3Oct.jMul R Q) P -
             J3Oct.jMul (J3Oct.jMul P R) Q)

/-- Glennie's degree-8 half-polynomial `H₈(X, Y, Z) = {U_X U_Y(Z), Z, X ∘ Y} - U_X U_Y U_Z(X ∘ Y)`. -/
noncomputable def jH8 (X Y Z : J3Oct) : J3Oct :=
  jTriple (jQuadRep X (jQuadRep Y Z)) Z (J3Oct.jMul X Y) -
  jQuadRep X (jQuadRep Y (jQuadRep Z (J3Oct.jMul X Y)))

/-- Glennie's degree-8 s-identity `G₈(X, Y, Z) = H₈(X, Y, Z) - H₈(Y, X, Z)`. -/
noncomputable def jG8 (X Y Z : J3Oct) : J3Oct :=
  jH8 X Y Z - jH8 Y X Z

private lemma j3_sq_eq_jMul_self (C : J3Oct) : J3Oct.jSq C = J3Oct.jMul C C := by
  apply J3Oct.ext
  · simp only [J3Oct.jSq, J3Oct.jMul, Oct.normSq, octDot]; ring
  · simp only [J3Oct.jSq, J3Oct.jMul, Oct.normSq, octDot]; ring
  · simp only [J3Oct.jSq, J3Oct.jMul, Oct.normSq, octDot]; ring
  · ext <;> (simp only [J3Oct.jSq, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
  · ext <;> (simp only [J3Oct.jSq, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)
  · ext <;> (simp only [J3Oct.jSq, J3Oct.jMul, octConj,
      Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3, Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
      Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3, Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
      Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3, Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7]; ring)

private lemma jIP_add_left (U V W : J3Oct) : jIP (U + V) W = jIP U W + jIP V W := by
  unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring

private lemma jIP_sub_left (U V W : J3Oct) : jIP (U - V) W = jIP U W - jIP V W := by
  unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring

private lemma jIP_sub_right (U V W : J3Oct) : jIP U (V - W) = jIP U V - jIP U W := by
  unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring

private lemma jIP_smul_left (r : ℝ) (U V : J3Oct) : jIP (r • U) V = r * jIP U V := by
  unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring

private lemma jIP_smul_right (r : ℝ) (U V : J3Oct) : jIP U (r • V) = r * jIP U V := by
  unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring

private lemma jIP_symm (U V : J3Oct) : jIP U V = jIP V U := by
  unfold jIP; rw [j3_mul_comm]

private lemma jIP_jTriple_self (P C R : J3Oct) :
    jIP (jTriple P C R) C = (2 : ℝ) * jIP P (jQuadRep C R) := by
  unfold jTriple jQuadRep
  rw [jIP_smul_left, jIP_sub_left, jIP_add_left, jIP_sub_right, jIP_smul_right]
  have h1 : jIP (J3Oct.jMul (J3Oct.jMul P C) R) C =
      jIP P (J3Oct.jMul C (J3Oct.jMul C R)) := by
    rw [j3_mul_comm (J3Oct.jMul P C) R, ← jIP_jMul_symm R (J3Oct.jMul P C) C,
        j3_mul_comm P C, j3_mul_comm R C, ← jIP_jMul_symm C P (J3Oct.jMul C R)]
  have h2 : jIP (J3Oct.jMul (J3Oct.jMul R C) P) C =
      jIP P (J3Oct.jMul C (J3Oct.jMul C R)) := by
    rw [← jIP_jMul_symm (J3Oct.jMul R C) P C, j3_mul_comm (J3Oct.jMul R C) C, j3_mul_comm R C]
  have h3 : jIP (J3Oct.jMul (J3Oct.jMul P R) C) C =
      jIP P (J3Oct.jMul (J3Oct.jSq C) R) := by
    rw [j3_mul_comm (J3Oct.jMul P R) C, ← jIP_jMul_symm C (J3Oct.jMul P R) C,
        ← j3_sq_eq_jMul_self C, j3_mul_comm P R, ← jIP_jMul_symm R P (J3Oct.jSq C),
        j3_mul_comm R (J3Oct.jSq C)]
  rw [h1, h2, h3]
  ring

/-- **Universal 81-Variable Glennie Trace Identity & `A ↔ B` Antisymmetry**
(`thm:glennie_operational_protocol`, `eq:glennie_witness_def`):
For ALL `A, B, C ∈ J₃(𝕆)`:
1. `(1/3) ⟨G₈(A, B, C), C⟩_{J₃} = ⟨C, (U_B U_A - U_A U_B) U_C(A ∘ B)⟩_{J₃} = Q_GL^op(A, B, C)`.
2. `Q_GL^op(B, A, C) = -Q_GL^op(A, B, C)`. -/
theorem glennie_trace_identity_universal (A B C : J3Oct) :
    (1 / 3 : ℝ) * jIP (jG8 A B C) C = jQop A B C ∧
    jQop B A C = -jQop A B C := by
  have hH : ∀ X Y : J3Oct,
      jIP (jH8 X Y C) C =
        (2 : ℝ) * jIP C (jQuadRep Y (jQuadRep X (jQuadRep C (J3Oct.jMul X Y)))) -
        jIP C (jQuadRep X (jQuadRep Y (jQuadRep C (J3Oct.jMul X Y)))) := by
    intro X Y
    unfold jH8
    rw [jIP_sub_left, jIP_jTriple_self,
        ← jQuadRep_self_adjoint X (jQuadRep Y C),
        ← jQuadRep_self_adjoint Y C,
        jIP_symm (jQuadRep X (jQuadRep Y (jQuadRep C (J3Oct.jMul X Y)))) C]
  constructor
  · unfold jG8 jQop
    dsimp only
    rw [jIP_sub_left, hH A B, hH B A, j3_mul_comm B A, jIP_sub_right]
    ring
  · unfold jQop
    dsimp only
    rw [j3_mul_comm B A, jIP_sub_right, jIP_sub_right]
    ring

private lemma jIP_add_right (U V W : J3Oct) : jIP U (V + W) = jIP U V + jIP U W := by
  unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring

private lemma j3_mul_smul_left (r : ℝ) (X Y : J3Oct) :
    J3Oct.jMul (r • X) Y = r • J3Oct.jMul X Y := by
  rw [j3_mul_comm, j3_mul_smul_right, j3_mul_comm]

private lemma jQuadRep_add_right (X U V : J3Oct) :
    jQuadRep X (U + V) = jQuadRep X U + jQuadRep X V := by
  unfold jQuadRep
  rw [j3_mul_add_right, j3_mul_add_right, j3_mul_add_right]
  j3_lin_ring

private lemma jQuadRep_smul_right (X : J3Oct) (r : ℝ) (Y : J3Oct) :
    jQuadRep X (r • Y) = r • jQuadRep X Y := by
  unfold jQuadRep
  rw [j3_mul_smul_right, j3_mul_smul_right, j3_mul_smul_right]
  j3_lin_ring

private lemma jQuadRep_smul_left (r : ℝ) (X Y : J3Oct) :
    jQuadRep (r • X) Y = (r ^ 2) • jQuadRep X Y := by
  simp only [jQuadRep, j3_sq_eq_jMul_self, j3_mul_smul_left, j3_mul_smul_right]
  j3_lin_ring

private lemma jQuadRep_add_smul_left (C V R : J3Oct) (s : ℝ) :
    jQuadRep (C + s • V) R = jQuadRep C R + s • jTriple C R V + (s ^ 2) • jQuadRep V R := by
  simp only [jQuadRep, jTriple, j3_sq_eq_jMul_self, j3_mul_add_left, j3_mul_add_right,
             j3_mul_smul_left, j3_mul_smul_right]
  rw [j3_mul_comm V C, j3_mul_comm V (J3Oct.jMul C R), j3_mul_comm C (J3Oct.jMul V R),
      j3_mul_comm V R]
  j3_lin_ring

private lemma jIP_jTriple_adj (P C R dC : J3Oct) :
    jIP P (jTriple C R dC) = jIP (jTriple P C R) dC := by
  unfold jTriple
  rw [jIP_smul_right, jIP_smul_left, jIP_sub_right, jIP_sub_left, jIP_add_right, jIP_add_left]
  have h1 : jIP P (J3Oct.jMul (J3Oct.jMul C R) dC) =
      jIP (J3Oct.jMul (J3Oct.jMul R C) P) dC := by
    rw [j3_mul_comm C R, jIP_jMul_symm (J3Oct.jMul R C) P dC]
  have h2 : jIP P (J3Oct.jMul (J3Oct.jMul dC R) C) =
      jIP (J3Oct.jMul (J3Oct.jMul P C) R) dC := by
    rw [j3_mul_comm (J3Oct.jMul dC R) C, jIP_jMul_symm C P (J3Oct.jMul dC R),
        j3_mul_comm C P, j3_mul_comm dC R, jIP_jMul_symm R (J3Oct.jMul P C) dC,
        j3_mul_comm R (J3Oct.jMul P C)]
  have h3 : jIP P (J3Oct.jMul (J3Oct.jMul C dC) R) =
      jIP (J3Oct.jMul (J3Oct.jMul P R) C) dC := by
    rw [j3_mul_comm (J3Oct.jMul C dC) R, jIP_jMul_symm R P (J3Oct.jMul C dC),
        j3_mul_comm R P, jIP_jMul_symm C (J3Oct.jMul P R) dC,
        j3_mul_comm C (J3Oct.jMul P R)]
  rw [h1, h2, h3]
  ring

private lemma jQop_smul_third (A B C : J3Oct) (r : ℝ) :
    jQop A B (r • C) = r ^ 3 * jQop A B C := by
  unfold jQop
  dsimp only
  rw [jQuadRep_smul_left, jQuadRep_smul_right, jQuadRep_smul_right,
      jQuadRep_smul_right, jQuadRep_smul_right]
  have hsub : (r ^ 2) • jQuadRep B (jQuadRep A (jQuadRep C (J3Oct.jMul A B))) -
      (r ^ 2) • jQuadRep A (jQuadRep B (jQuadRep C (J3Oct.jMul A B))) =
      (r ^ 2) • (jQuadRep B (jQuadRep A (jQuadRep C (J3Oct.jMul A B))) -
        jQuadRep A (jQuadRep B (jQuadRep C (J3Oct.jMul A B)))) := by j3_lin_ring
  rw [hsub, jIP_smul_left, jIP_smul_right]
  ring

/-- **Universal 108-Variable Jordan Gradient Identity & Algebraic Closure of `tr(G₈) = 0` and `S₃`-Antisymmetry**
(`cor:glennie_triple_vandermonde`, `eq:glennie_triple_vandermonde`):
1. **Universal Jordan gradient identity**: for ALL `A, B, C, δC ∈ J₃(𝕆)`,
   `⟨δC, (U_B U_A - U_A U_B) U_C(A ∘ B)⟩ + ⟨(U_A U_B - U_B U_A) C, {C, A ∘ B, δC}⟩ = ⟨G₈(A, B, C), δC⟩`.
2. **Exact cubic expansion along any third-slot ray `C + s • V`**: for ALL `A, B, C, V ∈ J₃(𝕆)` and `s : ℝ`,
   `Q_GL^op(A, B, C + s • V) = Q_GL^op(A, B, C) + s ⟨G₈(A, B, C), V⟩ + s² c₂ + s³ Q_GL^op(A, B, V)`.
3. **Orthogonality & shear deduction**: whenever `∀ s, G₈(A, B, C + s • V) = G₈(A, B, C)`
   (holding for `V = I₃` by Glennie degree-≤7 minimality and for `V ∈ {A, B}` by Shirshov--Cohn + Macdonald),
   it follows algebraically that `⟨G₈(A, B, C), V⟩ = 0` (in particular `tr(G₈) = 0`, `⟨G₈, A⟩ = 0`,
   `⟨G₈, B⟩ = 0`) and `∀ s, Q_GL^op(A, B, C + s • V) = Q_GL^op(A, B, C)`.
4. **`A ↔ C` antisymmetry & total `S₃` transport**: whenever third-slot shear `Q_GL^op(X, B, Y + α • X) = Q_GL^op(X, B, Y)`
   holds and `Q_GL^op(A + s • C, B, A) = d₂ s² + s³ Q_GL^op(C, B, A)` (Shirshov--Cohn + Macdonald),
   it follows algebraically that `Q_GL^op(C, B, A) = -Q_GL^op(A, B, C)` and `Q_GL^op(A + s • C, B, C) = Q_GL^op(A, B, C)`. -/
theorem glennie_gradient_and_gl3_closure :
    (∀ A B C dC : J3Oct,
      let R := J3Oct.jMul A B
      let D_UC := jQuadRep B (jQuadRep A (jQuadRep C R)) - jQuadRep A (jQuadRep B (jQuadRep C R))
      let Ddag_C := jQuadRep A (jQuadRep B C) - jQuadRep B (jQuadRep A C)
      jIP dC D_UC + jIP Ddag_C (jTriple C R dC) = jIP (jG8 A B C) dC) ∧
    (∀ A B C V : J3Oct,
      (∀ s : ℝ, jG8 A B (C + s • V) = jG8 A B C) →
      jIP (jG8 A B C) V = 0 ∧ ∀ s : ℝ, jQop A B (C + s • V) = jQop A B C) ∧
    (∀ A B C : J3Oct,
      (∀ X Y : J3Oct, ∀ α : ℝ, jQop X B (Y + α • X) = jQop X B Y) →
      (∃ d2 : ℝ, ∀ s : ℝ, jQop (A + s • C) B A = d2 * s ^ 2 + s ^ 3 * jQop C B A) →
      jQop C B A = -jQop A B C ∧ ∀ s : ℝ, jQop (A + s • C) B C = jQop A B C) := by
  have hgrad : ∀ A B C dC : J3Oct,
      let R := J3Oct.jMul A B
      let D_UC := jQuadRep B (jQuadRep A (jQuadRep C R)) - jQuadRep A (jQuadRep B (jQuadRep C R))
      let Ddag_C := jQuadRep A (jQuadRep B C) - jQuadRep B (jQuadRep A C)
      jIP dC D_UC + jIP Ddag_C (jTriple C R dC) = jIP (jG8 A B C) dC := by
    intro A B C dC
    dsimp only
    have htr_sub : jTriple (jQuadRep A (jQuadRep B C) - jQuadRep B (jQuadRep A C)) C (J3Oct.jMul A B) =
        jTriple (jQuadRep A (jQuadRep B C)) C (J3Oct.jMul A B) -
        jTriple (jQuadRep B (jQuadRep A C)) C (J3Oct.jMul A B) := by
      unfold jTriple
      rw [j3_mul_sub_left, j3_mul_sub_left, j3_mul_sub_right, j3_mul_sub_left, j3_mul_sub_left]
      j3_lin_ring
    rw [jIP_jTriple_adj, htr_sub]
    unfold jG8 jH8
    rw [j3_mul_comm B A, jIP_sub_left, jIP_sub_left, jIP_sub_left,
        jIP_sub_left, jIP_sub_right, jIP_symm dC, jIP_symm dC]
    ring
  refine ⟨hgrad, ?_, ?_⟩
  · intro A B C V hshift
    have hD_adj : ∀ X Y : J3Oct,
        jIP X (jQuadRep B (jQuadRep A Y) - jQuadRep A (jQuadRep B Y)) =
        jIP (jQuadRep A (jQuadRep B X) - jQuadRep B (jQuadRep A X)) Y := by
      intro X Y
      rw [jIP_sub_right, jIP_sub_left,
          jQuadRep_self_adjoint B X (jQuadRep A Y), jQuadRep_self_adjoint A (jQuadRep B X) Y,
          jQuadRep_self_adjoint A X (jQuadRep B Y), jQuadRep_self_adjoint B (jQuadRep A X) Y]
    set R := J3Oct.jMul A B
    set D : J3Oct → J3Oct := fun Y => jQuadRep B (jQuadRep A Y) - jQuadRep A (jQuadRep B Y)
    have hD_add : ∀ U W : J3Oct, D (U + W) = D U + D W := fun U W => by
      simp only [D, jQuadRep_add_right]; j3_lin_ring
    have hD_smul : ∀ r : ℝ, ∀ U : J3Oct, D (r • U) = r • D U := fun r U => by
      simp only [D, jQuadRep_smul_right]; j3_lin_ring
    have hexp : ∀ s : ℝ, jQop A B (C + s • V) =
        jQop A B C + s * jIP (jG8 A B C) V +
        s ^ 2 * (jIP C (D (jQuadRep V R)) + jIP V (D (jTriple C R V))) +
        s ^ 3 * jQop A B V := by
      intro s
      have hq : jQop A B (C + s • V) = jIP (C + s • V) (D (jQuadRep (C + s • V) R)) := rfl
      rw [hq, jQuadRep_add_smul_left, hD_add, hD_add, hD_smul, hD_smul,
          jIP_add_left, jIP_add_right, jIP_add_right, jIP_add_right, jIP_add_right,
          jIP_smul_left, jIP_smul_left, jIP_smul_left,
          jIP_smul_right, jIP_smul_right, jIP_smul_right, jIP_smul_right]
      have hlin : jIP V (D (jQuadRep C R)) + jIP C (D (jTriple C R V)) = jIP (jG8 A B C) V := by
        rw [hD_adj C (jTriple C R V)]
        exact hgrad A B C V
      have hqC : jIP C (D (jQuadRep C R)) = jQop A B C := rfl
      have hqV : jIP V (D (jQuadRep V R)) = jQop A B V := rfl
      rw [hqC, hqV, ← hlin]
      ring
    have htr_lin : ∀ s : ℝ, jQop A B (C + s • V) = jQop A B C + (s / 3) * jIP (jG8 A B C) V := by
      intro s
      have ht1 := (glennie_trace_identity_universal A B (C + s • V)).1
      have ht0 := (glennie_trace_identity_universal A B C).1
      rw [hshift s, jIP_add_right, jIP_smul_right] at ht1
      linarith
    have heq : ∀ s : ℝ,
        s * jIP (jG8 A B C) V + s ^ 2 * (jIP C (D (jQuadRep V R)) + jIP V (D (jTriple C R V))) +
        s ^ 3 * jQop A B V = (s / 3) * jIP (jG8 A B C) V := by
      intro s
      have h1 := hexp s
      have h2 := htr_lin s
      linarith
    have e1 := heq 1
    have em1 := heq (-1)
    have e2 := heq 2
    have hg0 : jIP (jG8 A B C) V = 0 := by linarith
    refine ⟨hg0, fun s => ?_⟩
    rw [htr_lin s, hg0]
    ring
  · intro A B C hshear ⟨d2, hpoly⟩
    have hkey : ∀ s : ℝ, s ≠ 0 →
        jQop (A + s • C) B C = -(1 / s ^ 3) * (d2 * s ^ 2 + s ^ 3 * jQop C B A) := by
      intro s hs
      have h1 := hshear (A + s • C) C (-(1 / s))
      have harg : C + (-(1 / s)) • (A + s • C) = (-(1 / s)) • A := by
        apply J3Oct.ext
        · simp; field_simp [hs]; ring
        · simp; field_simp [hs]; ring
        · simp; field_simp [hs]; ring
        · ext <;> (simp; field_simp [hs]; ring)
        · ext <;> (simp; field_simp [hs]; ring)
        · ext <;> (simp; field_simp [hs]; ring)
      rw [harg, jQop_smul_third, hpoly s] at h1
      rw [← h1]
      field_simp [hs]
    -- `jQop (A + s • C) B C` is a polynomial of degree ≤ 3 in `s`; comparing it against the
    -- Laurent expansion `-d2 / s - jQop C B A` forces the pole residue `d2` to vanish.
    have hpoly_A : ∃ p0 p1 p2 p3 : ℝ, ∀ s : ℝ,
        jQop (A + s • C) B C = p0 + p1 * s + p2 * s ^ 2 + p3 * s ^ 3 := by
      set UC := jQuadRep C
      have hdeg3 : ∀ s : ℝ, jQop (A + s • C) B C =
          jIP C (jQuadRep B (jQuadRep (A + s • C) (jQuadRep C (J3Oct.jMul (A + s • C) B))) -
                 jQuadRep (A + s • C) (jQuadRep B (jQuadRep C (J3Oct.jMul (A + s • C) B)))) :=
        fun _ => rfl
      -- Expand `jQuadRep (A + s • C)` and `jMul (A + s • C) B` using `jQuadRep_add_smul_left` and `j3_mul_add_left`!
      have hlin_B : ∀ s : ℝ, jQuadRep C (J3Oct.jMul (A + s • C) B) =
          jQuadRep C (J3Oct.jMul A B) + s • jQuadRep C (J3Oct.jMul C B) := by
        intro s
        rw [j3_mul_add_left, j3_mul_smul_left, jQuadRep_add_right, jQuadRep_smul_right]
      have hterm1 : ∀ s : ℝ,
          jIP C (jQuadRep B (jQuadRep (A + s • C) (jQuadRep C (J3Oct.jMul (A + s • C) B)))) =
          jIP C (jQuadRep B (jQuadRep A (jQuadRep C (J3Oct.jMul A B)))) +
          s * (jIP C (jQuadRep B (jQuadRep A (jQuadRep C (J3Oct.jMul C B)))) +
               jIP C (jQuadRep B (jTriple A (jQuadRep C (J3Oct.jMul A B)) C))) +
          s ^ 2 * (jIP C (jQuadRep B (jTriple A (jQuadRep C (J3Oct.jMul C B)) C)) +
                   jIP C (jQuadRep B (jQuadRep C (jQuadRep C (J3Oct.jMul A B))))) +
          s ^ 3 * jIP C (jQuadRep B (jQuadRep C (jQuadRep C (J3Oct.jMul C B)))) := by
        intro s
        simp only [hlin_B s, jQuadRep_add_right, jQuadRep_smul_right, jQuadRep_add_smul_left,
                   jIP_add_right, jIP_smul_right]
        ring
      have hterm2 : ∀ s : ℝ,
          jIP C (jQuadRep (A + s • C) (jQuadRep B (jQuadRep C (J3Oct.jMul (A + s • C) B)))) =
          jIP C (jQuadRep A (jQuadRep B (jQuadRep C (J3Oct.jMul A B)))) +
          s * (jIP C (jQuadRep A (jQuadRep B (jQuadRep C (J3Oct.jMul C B)))) +
               jIP C (jTriple A (jQuadRep B (jQuadRep C (J3Oct.jMul A B))) C)) +
          s ^ 2 * (jIP C (jTriple A (jQuadRep B (jQuadRep C (J3Oct.jMul C B))) C) +
                   jIP C (jQuadRep C (jQuadRep B (jQuadRep C (J3Oct.jMul A B))))) +
          s ^ 3 * jIP C (jQuadRep C (jQuadRep B (jQuadRep C (J3Oct.jMul C B)))) := by
        intro s
        simp only [hlin_B s, jQuadRep_add_right, jQuadRep_smul_right, jQuadRep_add_smul_left,
                   jIP_add_right, jIP_smul_right]
        ring
      refine ⟨
        jIP C (jQuadRep B (jQuadRep A (jQuadRep C (J3Oct.jMul A B)))) -
          jIP C (jQuadRep A (jQuadRep B (jQuadRep C (J3Oct.jMul A B)))),
        (jIP C (jQuadRep B (jQuadRep A (jQuadRep C (J3Oct.jMul C B)))) +
          jIP C (jQuadRep B (jTriple A (jQuadRep C (J3Oct.jMul A B)) C))) -
          (jIP C (jQuadRep A (jQuadRep B (jQuadRep C (J3Oct.jMul C B)))) +
          jIP C (jTriple A (jQuadRep B (jQuadRep C (J3Oct.jMul A B))) C)),
        (jIP C (jQuadRep B (jTriple A (jQuadRep C (J3Oct.jMul C B)) C)) +
          jIP C (jQuadRep B (jQuadRep C (jQuadRep C (J3Oct.jMul A B))))) -
          (jIP C (jTriple A (jQuadRep B (jQuadRep C (J3Oct.jMul C B))) C) +
          jIP C (jQuadRep C (jQuadRep B (jQuadRep C (J3Oct.jMul A B))))),
        jIP C (jQuadRep B (jQuadRep C (jQuadRep C (J3Oct.jMul C B)))) -
          jIP C (jQuadRep C (jQuadRep B (jQuadRep C (J3Oct.jMul C B)))),
        fun s => ?_⟩
      rw [hdeg3 s, jIP_sub_right, hterm1 s, hterm2 s]
      ring
    rcases hpoly_A with ⟨p0, p1, p2, p3, hp⟩
    have hv1 := hp 1; have hk1 := hkey 1 (by norm_num)
    have hvm1 := hp (-1); have hkm1 := hkey (-1) (by norm_num)
    have hv2 := hp 2; have hk2 := hkey 2 (by norm_num)
    have hvm2 := hp (-2); have hkm2 := hkey (-2) (by norm_num)
    have hv3 := hp 3; have hk3 := hkey 3 (by norm_num)
    have hv0 := hp 0
    have hA0 : A + (0 : ℝ) • C = A := by j3_lin_ring
    rw [hA0] at hv0
    have hd2_zero : d2 = 0 := by linarith
    have hp1_zero : p1 = 0 := by linarith
    have hp2_zero : p2 = 0 := by linarith
    have hp3_zero : p3 = 0 := by linarith
    have hanti : jQop C B A = -jQop A B C := by linarith
    refine ⟨hanti, fun s => ?_⟩
    rw [hp s, hp1_zero, hp2_zero, hp3_zero]
    linarith

/-- Cubic Vandermonde determinant `Δ(λ₁, λ₂, λ₃) = (λ₁ - λ₂)(λ₂ - λ₃)(λ₃ - λ₁)`
(`cor:glennie_triple_vandermonde`, `eq:glennie_triple_vandermonde`). -/
def vander3 (l1 l2 l3 : ℝ) : ℝ := (l1 - l2) * (l2 - l3) * (l3 - l1)

/-- **Universal Rank-1 Annihilation & Cubic Vandermonde Spectral Factorization**
(`cor:glennie_triple_vandermonde`, `eq:glennie_triple_vandermonde`):
1. For ALL observables `A, B ∈ J₃(𝕆)` and EVERY rank-1 primitive idempotent `P` obeying
   Peirce-1 renewal `∀ Y, U_P(Y) = ⟨P, Y⟩ P`, the operational witness vanishes identically:
   `Q_GL^op(A, B, P) = 0`.
2. Any homogeneous degree-3 polynomial `f(λ₁, λ₂, λ₃)` over `ℝ` vanishing on the three binary
   hyperplanes `λ₁ = λ₂`, `λ₂ = λ₃`, and `λ₃ = λ₁` factors uniquely through the cubic Vandermonde
   determinant: `f(λ₁, λ₂, λ₃) = -(1/2) f(1, 0, -1) · Δ(λ₁, λ₂, λ₃)`, so every binary two-outcome
   observable (`λ_i = λ_j`) annihilates the witness identically. -/
theorem glennie_vandermonde_and_binary_null :
    (∀ A B P : J3Oct, (∀ Y : J3Oct, jQuadRep P Y = jIP P Y • P) → jQop A B P = 0) ∧
    (∀ (c300 c030 c003 c210 c201 c120 c021 c102 c012 c111 : ℝ),
      let f : ℝ → ℝ → ℝ → ℝ := fun x y z =>
        c300 * x^3 + c030 * y^3 + c003 * z^3 +
        c210 * x^2 * y + c201 * x^2 * z + c120 * x * y^2 +
        c021 * y^2 * z + c102 * x * z^2 + c012 * y * z^2 + c111 * x * y * z
      (∀ x z, f x x z = 0) →
      (∀ x y, f x y y = 0) →
      (∀ x y, f x y x = 0) →
      ∀ l1 l2 l3 : ℝ, f l1 l2 l3 = -(1 / 2 : ℝ) * f 1 0 (-1) * vander3 l1 l2 l3) := by
  constructor
  · intro A B P hP
    unfold jQop
    dsimp only
    rw [hP (J3Oct.jMul A B)]
    have hsc_quad : ∀ X : J3Oct, ∀ r : ℝ, ∀ Y : J3Oct, jQuadRep X (r • Y) = r • jQuadRep X Y := by
      intro X r Y
      unfold jQuadRep
      rw [j3_mul_smul_right, j3_mul_smul_right, j3_mul_smul_right]
      apply J3Oct.ext
      · simp; ring
      · simp; ring
      · simp; ring
      · ext <;> simp <;> ring
      · ext <;> simp <;> ring
      · ext <;> simp <;> ring
    have hsub_ip : ∀ U V W : J3Oct, jIP U (V - W) = jIP U V - jIP U W := fun U V W => by
      unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring
    have hsmul_ip : ∀ r : ℝ, ∀ U V : J3Oct, jIP U (r • V) = r * jIP U V := fun r U V => by
      unfold jIP; simp [J3Oct.tr, J3Oct.jMul, octDot]; ring
    have hsymm_ip : ∀ U V : J3Oct, jIP U V = jIP V U := fun U V => by
      unfold jIP; rw [j3_mul_comm]
    rw [hsc_quad A, hsc_quad B, hsc_quad B, hsc_quad A, hsub_ip, hsmul_ip, hsmul_ip]
    rw [jQuadRep_self_adjoint B P (jQuadRep A P), jQuadRep_self_adjoint A P (jQuadRep B P),
        hsymm_ip (jQuadRep B P) (jQuadRep A P)]
    ring
  · intro c300 c030 c003 c210 c201 c120 c021 c102 c012 c111 f hxy hyz hxz l1 l2 l3
    have h100 := hxy 1 0; simp only [f] at h100
    have h001 := hxy 0 1; simp only [f] at h001
    have h101 := hxy 1 1; simp only [f] at h101
    have h201 := hxy 1 (-1); simp only [f] at h201
    have h010 := hyz 0 1; simp only [f] at h010
    have h110 := hyz 1 0; simp only [f] at h110
    have h111a := hyz 1 1; simp only [f] at h111a
    have h11m := hyz (-1) 1; simp only [f] at h11m
    have hx10 := hxz 1 0; simp only [f] at hx10
    have hx01 := hxz 0 1; simp only [f] at hx01
    have hxm1 := hxz 1 (-1); simp only [f] at hxm1
    have hc300 : c300 = 0 := by linarith
    have hc030 : c030 = 0 := by linarith
    have hc003 : c003 = 0 := by linarith
    have h1 : c210 + c120 = 0 := by linarith
    have h2 : c021 + c012 = 0 := by linarith
    have h3 : c201 + c102 = 0 := by linarith
    have h4 : c201 + c021 + c111 = 0 := by linarith
    have h5 : c102 + c012 = 0 := by linarith
    have h6 : c210 + c201 + c111 = 0 := by linarith
    have h7 : c120 + c102 = 0 := by linarith
    have h8 : c120 + c021 + c111 = 0 := by linarith
    have h9 : c210 + c012 = 0 := by linarith
    have hc111 : c111 = 0 := by linarith
    have hc120 : c120 = -c210 := by linarith
    have hc012 : c012 = -c210 := by linarith
    have hc021 : c021 = c210 := by linarith
    have hc102 : c102 = c210 := by linarith
    have hc201 : c201 = -c210 := by linarith
    simp only [f, vander3, hc300, hc030, hc003, hc111, hc120, hc012, hc021, hc102, hc201]
    ring

/-! ### Part 8: Cayley--Dickson `ℤ₂` Parity Involution, Exact `H₃(ℍ₀)` Decoupling, & Even `sin² φ_⊥` Protection -/

/-- Cayley--Dickson `ℤ₂` parity involution `τ(a + b e₄) = a - b e₄ ∈ Stab_{G₂}(ℍ₀)`:
fixes `ℍ₀ = span{1, e₁, e₂, e₃}` pointwise (`+1`) and flips `ℍ₀^⊥ = span{e₄, e₅, e₆, e₇}` (`-1`). -/
def octTau (u : Oct) : Oct :=
  ⟨u.c0, u.c1, u.c2, u.c3, -u.c4, -u.c5, -u.c6, -u.c7⟩

/-- Entrywise lift `τ̂ ∈ F₄ = Aut(J₃(𝕆))` fixing `H₃(ℍ₀)` (`+1`) and flipping `V_⊥` (`-1`). -/
def j3Tau (X : J3Oct) : J3Oct :=
  ⟨X.d1, X.d2, X.d3, octTau X.x1, octTau X.x2, octTau X.x3⟩

/-- **Exact Cayley--Dickson `ℤ₂` Parity Automorphism, `H₃(ℍ₀)` Decoupling Selection Rule, &
Evenness of `Q_GL^op`** (`thm:glennie_operational_protocol`(iii), `rem:glennie_empirical_scope`):
1. `octTau` is an exact `ℤ₂` octonion automorphism (`τ(τ u) = u`, `τ(u v) = τ(u) τ(v)`).
2. `j3Tau` is an exact `ℤ₂` Jordan automorphism in `F₄` preserving `∘`, `U_X`, `⟨·,·⟩_{J₃}`,
   and `Q_GL^op(τ̂ A, τ̂ B, τ̂ C) = Q_GL^op(A, B, C)` universally across all 81 real variables.
3. **Exact `H₃(ℍ₀)` decoupling closure:** Whenever `X, Y` lie in the `τ̂`-even associative slice
   `H₃(ℍ₀)` (`τ̂ X = X`, `τ̂ Y = Y`), both `X ∘ Y` and every Lüders--Peirce filter `U_X(Y)` remain
   strictly inside `H₃(ℍ₀)` (`sin φ_⊥ ≡ 0`), proving that Axioms O1--O4 alone cannot force a
   positive lower bound on `sin φ_⊥` for purely `ℍ₀`/electromagnetic qutrits absent a `τ̂`-odd coupling. -/
theorem cayley_dickson_z2_parity_decoupling (u v : Oct) (X Y A B C : J3Oct) :
    (octTau (octTau u) = u ∧ octTau (u * v) = octTau u * octTau v) ∧
    (j3Tau (j3Tau X) = X ∧
      j3Tau (J3Oct.jMul X Y) = J3Oct.jMul (j3Tau X) (j3Tau Y) ∧
      j3Tau (jQuadRep X Y) = jQuadRep (j3Tau X) (j3Tau Y) ∧
      jIP (j3Tau X) (j3Tau Y) = jIP X Y) ∧
    (jQop (j3Tau A) (j3Tau B) (j3Tau C) = jQop A B C) ∧
    (j3Tau X = X → j3Tau Y = Y →
      j3Tau (J3Oct.jMul X Y) = J3Oct.jMul X Y ∧
      j3Tau (jQuadRep X Y) = jQuadRep X Y) := by
  have ho_inv : ∀ w : Oct, octTau (octTau w) = w := fun w => by
    ext <;> simp [octTau]
  have ho_mul : ∀ p q : Oct, octTau (p * q) = octTau p * octTau q := fun p q => by
    ext <;> simp [octTau, Oct.mul_c0, Oct.mul_c1, Oct.mul_c2, Oct.mul_c3,
      Oct.mul_c4, Oct.mul_c5, Oct.mul_c6, Oct.mul_c7] <;> ring
  have ho_conj : ∀ w : Oct, octTau (octConj w) = octConj (octTau w) := fun w => by
    ext <;> simp [octTau, octConj]
  have ho_add : ∀ p q : Oct, octTau (p + q) = octTau p + octTau q := fun p q => by
    ext <;> simp [octTau] <;> ring
  have ho_smul : ∀ (r : ℝ) (w : Oct), octTau (r • w) = r • octTau w := fun r w => by
    ext <;> simp [octTau]
  have ho_dot : ∀ p q : Oct, octDot (octTau p) (octTau q) = octDot p q := fun p q => by
    unfold octDot octTau; simp
  have hj_inv : ∀ Z : J3Oct, j3Tau (j3Tau Z) = Z := fun Z => by
    cases Z; simp [j3Tau, ho_inv]
  have hj_sub : ∀ P Q : J3Oct, j3Tau (P - Q) = j3Tau P - j3Tau Q := fun P Q => by
    apply J3Oct.ext
    · simp [j3Tau]
    · simp [j3Tau]
    · simp [j3Tau]
    · ext <;> simp [j3Tau, octTau] <;> ring
    · ext <;> simp [j3Tau, octTau] <;> ring
    · ext <;> simp [j3Tau, octTau] <;> ring
  have hj_smul : ∀ (r : ℝ) (Z : J3Oct), j3Tau (r • Z) = r • j3Tau Z := fun r Z => by
    apply J3Oct.ext
    · simp [j3Tau]
    · simp [j3Tau]
    · simp [j3Tau]
    · ext <;> simp [j3Tau, octTau]
    · ext <;> simp [j3Tau, octTau]
    · ext <;> simp [j3Tau, octTau]
  have hj_mul : ∀ P Q : J3Oct, j3Tau (J3Oct.jMul P Q) = J3Oct.jMul (j3Tau P) (j3Tau Q) := by
    intro P Q
    apply J3Oct.ext
    · simp [j3Tau, J3Oct.jMul, ho_dot]
    · simp [j3Tau, J3Oct.jMul, ho_dot]
    · simp [j3Tau, J3Oct.jMul, ho_dot]
    · simp [j3Tau, J3Oct.jMul, ho_add, ho_smul, ho_mul, ho_conj]
    · simp [j3Tau, J3Oct.jMul, ho_add, ho_smul, ho_mul, ho_conj]
    · simp [j3Tau, J3Oct.jMul, ho_add, ho_smul, ho_mul, ho_conj]
  have hj_quad : ∀ P Q : J3Oct, j3Tau (jQuadRep P Q) = jQuadRep (j3Tau P) (j3Tau Q) := by
    intro P Q
    unfold jQuadRep
    rw [hj_sub, hj_smul, hj_mul, hj_mul, ← j3_mul_self P, hj_mul, hj_mul, j3_mul_self (j3Tau P)]
  have hj_ip : ∀ P Q : J3Oct, jIP (j3Tau P) (j3Tau Q) = jIP P Q := by
    intro P Q
    unfold jIP
    rw [← hj_mul]
    simp [J3Oct.tr, j3Tau]
  have hj_qop : jQop (j3Tau A) (j3Tau B) (j3Tau C) = jQop A B C := by
    unfold jQop
    dsimp only
    rw [← hj_mul, ← hj_quad, ← hj_quad, ← hj_quad, ← hj_quad, ← hj_quad, ← hj_sub, hj_ip]
  refine ⟨⟨ho_inv u, ho_mul u v⟩, ⟨hj_inv X, hj_mul X Y, hj_quad X Y, hj_ip X Y⟩, hj_qop, ?_⟩
  intro hX hY
  exact ⟨by rw [hj_mul, hX, hY], by rw [hj_quad, hX, hY]⟩

end OctonionicReality
