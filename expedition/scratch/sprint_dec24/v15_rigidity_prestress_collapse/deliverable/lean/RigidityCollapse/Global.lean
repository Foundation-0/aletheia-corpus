import RigidityCollapse.Definite
/-
Cables, struts and bars. A positive semidefinite stress matrix with enough rank forces every admissible
placement, near or far and in any dimension, to be an affine image of the given one, and then congruent to it.
-/
open Lean.Grind Std
set_option linter.unusedSectionVars false

namespace RigidityCollapse

/-- A cable may shorten, a strut may lengthen, a bar keeps its length. -/
inductive Member where
  | bar | cable | strut
  deriving DecidableEq, Repr

section Tensegrity
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {V ε : Type} [Enum V] [DecidableEq V] [Enum ε] {d D : Nat}

/-- The placement `q` respects the members of the placement `p`. The dimensions may differ. -/
def Admissible (G : Graph V ε) (kind : ε → Member) (p : V × Fin d → K) (q : V × Fin D → K) : Prop :=
  ∀ e, match kind e with
    | .bar => len2 G q e = len2 G p e
    | .cable => len2 G q e ≤ len2 G p e
    | .strut => len2 G p e ≤ len2 G q e

/-- Cables pull and struts push. -/
def SignOk (kind : ε → Member) (w : ε → K) : Prop :=
  ∀ e, match kind e with
    | .bar => True
    | .cable => 0 ≤ w e
    | .strut => w e ≤ 0

theorem member_term {G : Graph V ε} {kind : ε → Member} {p : V × Fin d → K} {q : V × Fin D → K} {w : ε → K}
    (a : Admissible G kind p q) (s : SignOk kind w) (e : ε) : w e * (len2 G q e - len2 G p e) ≤ 0 := by
  have a := a e
  have s := s e
  cases h : kind e <;> rw [h] at a s
  · rw [a]; grind
  · have := mul_nonneg s (show 0 ≤ len2 G p e - len2 G q e by grind); grind
  · have := mul_nonneg (show 0 ≤ -w e by grind) (show 0 ≤ len2 G q e - len2 G p e by grind); grind

/-- A stress matrix written as a sum of squares: `Ω = sum of g k (z k)(z k)ᵀ`. -/
def SquareSum {η : Type} [Enum η] (G : Graph V ε) (w : ε → K) (g : η → K) (z : η → V → K) : Prop :=
  ∀ i j, stressMatrix G w i j = sum fun k => g k * (z k i * z k j)

theorem energy_squares {η : Type} [Enum η] {G : Graph V ε} {w : ε → K} {g : η → K} {z : η → V → K}
    (h : SquareSum G w g z) (q : V × Fin D → K) :
    energy G w q = sum fun c => sum fun k => g k *
      ((sum fun i => z k i * q (i, c)) * sum fun i => z k i * q (i, c)) := by
  unfold energy
  rw [bilin_eq_matrix]
  refine sum_congr fun c => ?_
  rw [sum_congr (g := fun i => sum fun k => g k * (z k i * q (i, c)) * sum fun j => z k j * q (j, c)) fun i => by
    rw [sum_congr (g := fun j => sum fun k => g k * (z k i * q (i, c)) * (z k j * q (j, c))) fun j => by
      rw [h, show q (i, c) * (sum fun k => g k * (z k i * z k j)) * q (j, c)
        = (q (i, c) * q (j, c)) * sum fun k => g k * (z k i * z k j) by grind, ← mul_sum]
      exact sum_congr fun k => by grind, sum_comm]
    exact sum_congr fun k => mul_sum _ _, sum_comm]
  exact sum_congr fun k => by rw [sum_mul, mul_sum]; grind

/-- **Global obstruction.** With a positive semidefinite stress matrix, every admissible placement in any
dimension has the energy of `p`, namely zero. Each stressed member keeps its length, and each square vanishes. -/
theorem global_rigid {η : Type} [Enum η] {G : Graph V ε} {kind : ε → Member} {p : V × Fin d → K} {w : ε → K}
    {g : η → K} {z : η → V → K} (hw : Stress G p w) (s : SignOk kind w) (h : SquareSum G w g z)
    (hg : ∀ k, 0 < g k) {q : V × Fin D → K} (a : Admissible G kind p q) :
    (∀ e, w e ≠ 0 → len2 G q e = len2 G p e) ∧ ∀ k c, (sum fun i => z k i * q (i, c)) = 0 := by
  have ep : energy G w p = 0 := bilin_stress hw p
  have pos : ∀ c, 0 ≤ sum fun k => g k * ((sum fun i => z k i * q (i, c)) * sum fun i => z k i * q (i, c)) :=
    fun c => sum_nonneg fun k => mul_nonneg (by have := hg k; grind) (sq_nonneg _)
  have eq0 : 0 ≤ energy G w q := by rw [energy_squares h]; exact sum_nonneg pos
  have total : energy G w q = sum fun e => w e * (len2 G q e - len2 G p e) := by
    rw [sum_congr (f := fun e => w e * (len2 G q e - len2 G p e)) (g := fun e => w e * len2 G q e - w e * len2 G p e)
      fun e => by grind, sum_sub, ← energy_eq_len2, ← energy_eq_len2, ep]; grind
  have terms := terms_zero (member_term a s) (total ▸ eq0)
  refine ⟨fun e n => ?_, fun k c => ?_⟩
  · have := terms e; grind
  · have e0 : energy G w q = 0 := by rw [total]; exact sum_eq_zero terms
    rw [energy_squares h] at e0
    have := (sum_eq_zero_iff fun k => mul_nonneg (by have := hg k; grind) (sq_nonneg _)).1
      ((sum_eq_zero_iff pos).1 e0 c) k
    have gk := hg k
    refine Classical.byContradiction fun n => ?_
    have := mul_pos gk (sq_pos n); grind

/-- The squares leave only affine functions of `p`: a vector orthogonal to every `z k` is `h 0 + h 1 p_1 + ...`. -/
def AffineKernel {η : Type} [Enum η] (p : V × Fin d → K) (z : η → V → K) (h0 : V → K) (h : Fin d → V → K) : Prop :=
  ∀ y : V → K, (∀ k, (sum fun i => z k i * y i) = 0) →
    ∀ i, y i = dot h0 y + sum fun b => dot (h b) y * p (i, b)

/-- No quadratic form other than zero vanishes on all stressed member directions. -/
def NoConicAtInfinity (G : Graph V ε) (p : V × Fin d → K) (w : ε → K) : Prop :=
  ∀ M : Fin d → Fin d → K, (∀ a b, M a b = M b a) →
    (∀ e, w e ≠ 0 → (sum fun a => diff G p e a * sum fun b => M a b * diff G p e b) = 0) → ∀ a b, M a b = 0

/-- **Global rigidity.** Under the two rank conditions every admissible placement, in any dimension, has the same
distance between every pair of joints. -/
theorem global_congruent {η : Type} [Enum η] {G : Graph V ε} {kind : ε → Member} {p : V × Fin d → K} {w : ε → K}
    {g : η → K} {z : η → V → K} {h0 : V → K} {h : Fin d → V → K} (hw : Stress G p w) (s : SignOk kind w)
    (sq : SquareSum G w g z) (hg : ∀ k, 0 < g k) (A : AffineKernel p z h0 h) (N : NoConicAtInfinity G p w)
    {q : V × Fin D → K} (a : Admissible G kind p q) (i j : V) :
    (sum fun c => (q (i, c) - q (j, c)) * (q (i, c) - q (j, c)))
      = sum fun c => (p (i, c) - p (j, c)) * (p (i, c) - p (j, c)) := by
  obtain ⟨len, zero⟩ := global_rigid hw s sq hg a
  -- `q` is an affine image of `p`
  let T : Fin D → Fin d → K := fun c b => dot (h b) fun i => q (i, c)
  have aff : ∀ i j c, q (i, c) - q (j, c) = sum fun b => T c b * (p (i, b) - p (j, b)) := fun i j c => by
    have e := A (fun i => q (i, c)) fun k => zero k c
    rw [sum_congr (g := fun b => T c b * p (i, b) - T c b * p (j, b)) fun b => by grind, sum_sub]
    have := e i; have := e j; grind
  -- squared lengths of the image are given by `Tᵀ T`
  have image : ∀ u : Fin d → K, (sum fun c => (sum fun b => T c b * u b) * sum fun b => T c b * u b)
      = sum fun a => u a * sum fun b => (sum fun c => T c a * T c b) * u b := fun u => by
    rw [sum_congr (g := fun c => sum fun a => u a * sum fun b => T c a * T c b * u b) fun c => by
      rw [← sum_mul]; exact sum_congr fun a => by rw [← mul_sum, ← mul_sum]; exact sum_congr fun b => by grind,
      sum_comm]
    refine sum_congr fun a => ?_
    rw [mul_sum, sum_comm]
    exact congrArg _ (sum_congr fun b => sum_mul _ _)
  have M0 := N (fun a b => (sum fun c => T c a * T c b) - if b = a then 1 else 0)
    (fun a b => by
      rw [sum_congr (f := fun c => T c a * T c b) (g := fun c => T c b * T c a) fun c => by grind]
      by_cases e : a = b
      · subst e; rfl
      · have : b ≠ a := fun k => e k.symm
        simp [e, this])
    (fun e n => by
      have l := len e n
      have im := image (diff G p e)
      have dq : len2 G q e = sum fun c => (sum fun b => T c b * diff G p e b) * sum fun b => T c b * diff G p e b :=
        sum_congr fun c => by
          show (q (G.a e, c) - q (G.b e, c)) * (q (G.a e, c) - q (G.b e, c)) = _
          rw [aff (G.a e) (G.b e) c]; rfl
      rw [sum_congr (g := fun a => (diff G p e a * sum fun b => (sum fun c => T c a * T c b) * diff G p e b)
        - diff G p e a * diff G p e a) fun a => by
          rw [sum_congr (g := fun b => (sum fun c => T c a * T c b) * diff G p e b
            - if b = a then diff G p e b else 0) fun b => by split <;> grind, sum_sub, sum_ite_eq]; grind, sum_sub, ← im, ← dq]
      have : len2 G q e - len2 G p e = 0 := by grind
      exact this)
  rw [sum_congr (g := fun c => (sum fun b => T c b * (p (i, b) - p (j, b))) * sum fun b => T c b * (p (i, b) - p (j, b)))
    fun c => by rw [aff i j c], image fun b => p (i, b) - p (j, b)]
  refine sum_congr fun a => congrArg _ ?_
  rw [sum_congr (g := fun b => if b = a then p (i, b) - p (j, b) else 0) fun b => by
    have := M0 a b
    by_cases e : b = a
    · subst e; simp only [ite_true] at *; grind
    · simp only [e, ite_false] at *; grind]
  exact sum_ite_eq a fun b => p (i, b) - p (j, b)

/-- Positive semidefinite stress matrices make `p` a global minimum of the elastic energy. -/
theorem elastic_global {η : Type} [Enum η] {G : Graph V ε} {p : V × Fin d → K} {w c : ε → K} {g : η → K}
    {z : η → V → K} (hw : Stress G p w) (sq : SquareSum G w g z) (hg : ∀ k, 0 ≤ g k) (hc : ∀ e, 0 ≤ c e)
    (q : V × Fin d → K) : 0 ≤ elastic G p w c q := by
  rw [show q = fun x => p x + (q x - p x) from funext fun x => by grind, elastic_shift hw]
  have a : 0 ≤ energy G w fun x => q x - p x := by
    rw [energy_squares sq]
    exact sum_nonneg fun c => sum_nonneg fun k => mul_nonneg (hg k) (sq_nonneg _)
  have b := sum_nonneg (f := fun e => c e / 4 *
    ((2 * dot (diff G p e) (diff G (fun x => q x - p x) e) + len2 G (fun x => q x - p x) e) *
      (2 * dot (diff G p e) (diff G (fun x => q x - p x) e) + len2 G (fun x => q x - p x) e))) fun e =>
    mul_nonneg (by have := hc e; grind) (sq_nonneg _)
  grind

end Tensegrity
end RigidityCollapse
