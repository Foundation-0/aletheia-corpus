/- Reading edition
Develops closure rules for families whose entries are bounded by a fixed power of a
parameter, covering sums, products, blocks and transposes, and bounds the inverse of a
positive definite quadratic form.
-/

import P.Siegel.S.SiegelChainAndBlockDefinitions
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

def NormBoundedByPower {ι E : Type} [Norm E] (B : ι → ℝ) (f : ι → E) : Prop := ∃ c : ℕ, ∀ i, ‖f i‖ ≤ B i ^ c
def BoundedEntries {ι m n E : Type} [Norm E] (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, NormBoundedByPower B fun i => F i p q
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E}
theorem NormBoundedByPower.of_le2 {f' : ι → E'} (h : NormBoundedByPower B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : NormBoundedByPower B f' :=
  let ⟨c, h⟩ := h; ⟨c, fun i => (e i).trans (h i)⟩
theorem NormBoundedByPower.self (h : ∀ i, ‖f i‖ ≤ B i) : NormBoundedByPower B f := ⟨1, fun i => by simpa using h i⟩
theorem NormBoundedByPower.mul (h : NormBoundedByPower B f) (h' : NormBoundedByPower B f') : NormBoundedByPower B fun i => f i * f' i :=
  let ⟨c, h⟩ := h; let ⟨c', h'⟩ := h'
  ⟨c + c', fun i => (norm_mul_le _ _).trans (by
    rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩
theorem BoundedEntries.congr {F F' : ι → Matrix m n E} (h : BoundedEntries B F) (e : ∀ i, F' i = F i) : BoundedEntries B F' := by rwa [funext e]
theorem BoundedEntries.neg2 {F : ι → Matrix m n E} (h : BoundedEntries B F) : BoundedEntries B fun i => -F i := fun p q =>
  (h p q).of_le2 fun _ => (norm_neg _).le
theorem BoundedEntries.translateWitt {F : ι → Matrix m n E} (h : BoundedEntries B F) : BoundedEntries B fun i => (F i)ᵀ := fun p q => h q p
theorem BoundedEntries.sub' {F : ι → Matrix m n E} (h : BoundedEntries B F) (a : l → m) (b : k → n) : BoundedEntries B fun i => (F i).submatrix a b :=
  fun _ _ => h _ _
theorem BoundedEntries.map {F : ι → Matrix m n E} (h : BoundedEntries B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : BoundedEntries B fun i => (F i).map φ :=
  fun p q => (h p q).of_le2 fun _ => e _
theorem BoundedEntries.from_blocks {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : BoundedEntries B F₁) (h₂ : BoundedEntries B F₂) (h₃ : BoundedEntries B F₃) (h₄ : BoundedEntries B F₄) : BoundedEntries B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [h₁ p q, h₂ p q, h₃ p q, h₄ p q]
theorem BoundedEntries.from_cols2 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : BoundedEntries B F₁) (h₂ : BoundedEntries B F₂) :
    BoundedEntries B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [h₁ p q, h₂ p q]
variable (hB : ∀ i, 2 ≤ B i)
include hB
theorem NormBoundedByPower.const (x : E) : NormBoundedByPower B fun _ => x :=
  let ⟨c, h⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  ⟨c, fun i => h.le.trans (pow_le_pow_left₀ zero_le_two (hB i) c)⟩
theorem NormBoundedByPower.add (h : NormBoundedByPower B f) (h' : NormBoundedByPower B f') : NormBoundedByPower B fun i => f i + f' i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun i => (norm_add_le _ _).trans ?_⟩
  have hOneLeBi : 1 ≤ B i := one_le_two.trans (hB i)
  have a1 := (h i).trans (pow_le_pow_right₀ hOneLeBi (Nat.le_add_right c c'))
  have a2 := (h' i).trans (pow_le_pow_right₀ hOneLeBi (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hB i, (norm_nonneg _).trans a1]
theorem NormBoundedByPower.pow (h : NormBoundedByPower B f) (c : ℕ) : NormBoundedByPower B fun i => f i ^ c := by
  induction c with
  | zero => simpa using NormBoundedByPower.const hB (1 : E)
  | succ c ih => simpa only [pow_succ] using ih.mul h
theorem NormBoundedByPower.sum2 (s : Finset m) {F : m → ι → E} (h : ∀ a, NormBoundedByPower B (F a)) : NormBoundedByPower B fun i => ∑ a ∈ s, F a i := by
  induction s using Finset.cons_induction with
  | empty => simpa using NormBoundedByPower.const hB (0 : E)
  | cons a s ha ih => simpa only [Finset.sum_cons] using NormBoundedByPower.add hB (h a) ih
theorem BoundedEntries.const (A : Matrix m n E) : BoundedEntries B fun _ => A := fun _ _ => NormBoundedByPower.const hB _
theorem BoundedEntries.add {F F' : ι → Matrix m n E} (h : BoundedEntries B F) (h' : BoundedEntries B F') : BoundedEntries B fun i => F i + F' i := fun p q =>
  NormBoundedByPower.add hB (h p q) (h' p q)
theorem BoundedEntries.sub2 {F F' : ι → Matrix m n E} (h : BoundedEntries B F) (h' : BoundedEntries B F') : BoundedEntries B fun i => F i - F' i :=
  (BoundedEntries.add hB h h'.neg2).congr fun _ => sub_eq_add_neg _ _
theorem BoundedEntries.smul (x : E) {F : ι → Matrix m n E} (h : BoundedEntries B F) : BoundedEntries B fun i => x • F i := fun p q =>
  (NormBoundedByPower.const hB x).mul (h p q)
theorem BoundedEntries.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : BoundedEntries B F) (h' : BoundedEntries B F') :
    BoundedEntries B fun i => F i * F' i := fun p q =>
  NormBoundedByPower.sum2 hB Finset.univ (F := fun a i => F i p a * F' i a q) fun a => (h p a).mul (h' a q)
theorem BoundedEntries.rowSchedule [Fintype m] [Fintype n] {F : ι → Matrix m n E} (h : BoundedEntries B F) : ∃ c : ℕ, ∀ i, Control (B i ^ c) (F i) := by
  choose c hc using h
  exact ⟨∑ x : m × n, c x.1 x.2, fun i p q => (hc p q i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i))
    (Finset.single_le_sum (f := fun x : m × n => c x.1 x.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p, q))))⟩
end

theorem inv_bound_of_coord_sq_le {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x a, x a ^ 2 ≤ K * (x ⬝ᵥ Q *ᵥ x)) : Control K Q⁻¹ := by
  intro a j
  have e : (fun a => Q⁻¹ a j) ⬝ᵥ Q *ᵥ (fun a => Q⁻¹ a j) = Q⁻¹ j j := by
    have : (Q *ᵥ fun a => Q⁻¹ a j) = Pi.single j 1 := by
      funext b
      have := congrFun (congrFun (mul_nonsing_inv Q ((isUnit_iff_isUnit_det _).1 hQ.isUnit)) b) j
      rw [Pi.single_apply, ← one_apply, ← this]; rfl
    rw [this, dotProduct_single, mul_one]
  have h1 := h (fun a => Q⁻¹ a j) a
  have h2 := h (fun a => Q⁻¹ a j) j
  rw [e] at h1 h2
  have h3 : Q⁻¹ j j ≤ K := by
    by_contra hc
    push Not at hc
    nlinarith
  exact abs_le_of_sq_le_sq (by nlinarith) hK

theorem quadratic_form_le_of_entry_bounds {n : Type} [Fintype n] {Q : Matrix n n ℝ} {M t : ℝ} (hQ : Control M Q) {x : n → ℝ} (h : ∀ a, x a ^ 2 ≤ t) :
    x ⬝ᵥ Q *ᵥ x ≤ Fintype.card n * (Fintype.card n * (M * t)) := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  have h1 : |x a * x b| ≤ t := abs_le.2 ⟨by nlinarith [h a, h b, sq_nonneg (x a + x b)],
    by nlinarith [h a, h b, sq_nonneg (x a - x b)]⟩
  calc x a * (Q a b * x b) = Q a b * (x a * x b) := by ring
    _ ≤ |Q a b| * |x a * x b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ M * t := mul_le_mul (hQ a b) h1 (abs_nonneg _) ((norm_nonneg _).trans (hQ a b))
end MixedShimura2.Special2
