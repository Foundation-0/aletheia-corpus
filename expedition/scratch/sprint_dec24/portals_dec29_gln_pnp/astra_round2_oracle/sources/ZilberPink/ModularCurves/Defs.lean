import Mathlib
import ZilberPink.ModularCurves.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves

open UpperHalfPlane Metric

noncomputable section

def ee (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def UpperHalfPlaneSet₅ : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def modularJComplex₂ (z : ℂ) : ℂ := modularJ (UpperHalfPlane.ofComplex z)

def modularJTuple₂ {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => modularJComplex₂ (z k)

def aC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure Piece (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  y0 : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  y0_pos : 0 < y0
  im_ge : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, y0 ≤ (φ k q).im

def Piece.β {n : ℕ} (P : Piece n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (ee u)

def ZeroSet {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure Curve (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  Gik : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ ZeroSet G, x k = c k
  Gik_ne : ∀ i ∈ S, ∀ k ∈ S, Gik i k ≠ 0
  Gik_zero : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ ZeroSet G, Polynomial.evalEval (x i) (x k) (Gik i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ ZeroSet G ∧ x i = a}.Finite

def Curve.V {n : ℕ} (C : Curve n) : Set (Fin n → ℂ) := ZeroSet C.G

def Over {n : ℕ} (P : Piece n) (C : Curve n) : Prop :=
  (∀ u ∈ UpperHalfPlaneSet₅, modularJTuple₂ (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ UpperHalfPlaneSet₅, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ UpperHalfPlaneSet₅, P.β u k = z

def IndepFn {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ UpperHalfPlaneSet₅, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : Piece n) (S : Finset (Fin n)) : Prop := IndepFn P.β S

def MobiusRel (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def Class {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def Cov {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, Class c r η (W j) ∨ (W j).Subsingleton

def Class_mono : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → Class c r η U → Class c r' η' U'

def Cov_mono : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      Cov c r η U N → Cov c r' η' U' N'

def Cov_union : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), Cov c r η U N → Cov c r η U' N' →
      Cov c r η (U ∪ U') (N + N')

def Cov_iUnion : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, Cov c r η (U j) (N j)) →
      Cov c r η (⋃ j, U j) (∑ j, N j)

def moebiusActionComplex (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def act {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => moebiusActionComplex (γ k) (z k)

def Rel {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  ModRel N (x i) (x k) ∧ (i = k → 2 ≤ N)

def CountSet {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ ComplexZeroSet p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ Rel N x i k ∧ Rel N' x i' k'}

def NotSpecialOn {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, IsCMValue c → ∃ x ∈ ZeroLocusPoints p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ ZeroLocusPoints p, ¬ ModRel N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def CurvePointCount : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → NotSpecialOn {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (CountSet p i k i' k' X).Finite ∧ ((CountSet p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def LargeGaloisOrbits : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → IsogenyEstimate.AbcPoly A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMValue x → ModRel N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → IsCMValue x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ ModRel N x x

theorem norm_expTwoPiI₄ (u : ℂ) : ‖ee u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold ee
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem qParamOne_add_one (u : ℂ) : ee (u + 1) = ee u := by
  unfold ee
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem ee_eq_qParam_one (u : ℂ) : ee u = Function.Periodic.qParam 1 u := by
  unfold ee Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem I_mem_R : Complex.I ∈ R := by
  simp [R]

theorem R_subset_Hc : R ⊆ UpperHalfPlaneSet₅ := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem jC_coe_eq_jF (τ : ℍ) : modularJComplex₂ (τ : ℂ) = modularJ τ := by
  unfold modularJComplex₂
  rw [UpperHalfPlane.ofComplex_apply]

theorem supNorm_le_iff {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem Piece.β_add_one {n : ℕ} (P : Piece n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [Piece.β, qParamOne_add_one]
  ring

def Piece.constI (n : ℕ) : Piece n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  y0 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  y0_pos := one_pos
  im_ge := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (Piece n) := ⟨Piece.constI n⟩

theorem mRel_one (z : ℂ) : MobiusRel 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem Rel.one_le {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : Rel N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (not_modRel_zero _ _)
  · exact h0

theorem cov_subsingleton {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : Cov c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem cov_empty {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : Cov c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem subset_VC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ ZeroLocusPoints p) : (fun k => algebraMap K ℂ (x k)) ∈ ComplexZeroSet p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end ZilberPinkModularCurves
