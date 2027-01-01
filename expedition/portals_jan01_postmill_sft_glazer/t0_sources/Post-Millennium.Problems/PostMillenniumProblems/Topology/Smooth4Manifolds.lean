/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geography and Botany of Smooth 4-Manifolds (Post-Millennium Problem 6)

Formalizes the invariants and statement of John Baez's Post-Millennium Problem 6
(<https://johncarlosbaez.wordpress.com/2026/12/30/post-millennium-problem-6/>):
1. **Geography:** Prove or disprove the $\frac{11}{8}$-conjecture ($8 b_2(M) \ge 11 |\sigma(M)|$)
   for smooth, closed, simply-connected 4-manifolds with even intersection form.
2. **Botany:** Classify smooth, closed, simply-connected 4-manifolds with a given
   intersection form up to diffeomorphism.

Also proves (`sorry`-free) the arithmetic consequences of the $\frac{11}{8}$-bound
with Rokhlin's theorem ($16 \mid \sigma$) and verifies sharpness on the K3 surface
($b_2 = 22$, $\sigma = -16$, $b_2^+ = 3$, $b_2^- = 19$).
-/

namespace PostMillenniumProblems.Topology

/-- Topological invariants $(b_2^+, b_2^-)$ of a closed, simply-connected 4-manifold. -/
structure FourManifoldInvariants where
  /-- Dimension of a maximal positive-definite subspace for the intersection form. -/
  b2Plus : ℕ
  /-- Dimension of a maximal negative-definite subspace for the intersection form. -/
  b2Minus : ℕ
  /-- Whether the intersection form is even (spin). -/
  isEven : Bool

namespace FourManifoldInvariants

/-- Second Betti number $b_2 = b_2^+ + b_2^-$. -/
def b2 (inv : FourManifoldInvariants) : ℕ := inv.b2Plus + inv.b2Minus

/-- Signature $\sigma = b_2^+ - b_2^-$. -/
def signature (inv : FourManifoldInvariants) : ℤ :=
  (inv.b2Plus : ℤ) - (inv.b2Minus : ℤ)

/-- The $\frac{11}{8}$-inequality $8 b_2 \ge 11 |\sigma|$. -/
def satisfiesElevenEighths (inv : FourManifoldInvariants) : Prop :=
  11 * |inv.signature| ≤ 8 * (inv.b2 : ℤ)

/-- **Sharpness on K3:** the K3 surface ($b_2^+ = 3$, $b_2^- = 19$, even) satisfies
$8 b_2 = 176 = 11 |\sigma|$ with equality. -/
def k3Invariants : FourManifoldInvariants :=
  { b2Plus := 3, b2Minus := 19, isEven := true }

theorem k3_satisfies_elevenEighths :
    11 * |k3Invariants.signature| = 8 * (k3Invariants.b2 : ℤ) := by
  decide

/-- Connected sum of $k$ copies of the K3 surface ($b_2^+ = 3k$, $b_2^- = 19k$, even). -/
def k3ConnectedSum (k : ℕ) : FourManifoldInvariants :=
  { b2Plus := 3 * k, b2Minus := 19 * k, isEven := true }

/-- Every connected sum of $k$ copies of K3 achieves equality in the $\frac{11}{8}$-bound. -/
theorem k3ConnectedSum_satisfies_elevenEighths (k : ℕ) :
    11 * |(k3ConnectedSum k).signature| = 8 * ((k3ConnectedSum k).b2 : ℤ) := by
  unfold k3ConnectedSum signature b2
  push_cast
  have h_neg : (3 * k : ℤ) - (19 * k : ℤ) ≤ 0 := by omega
  rw [abs_of_nonpos h_neg]
  omega

/-- $\sigma \equiv b_2 \pmod 2$ for any `FourManifoldInvariants`. -/
theorem signature_add_b2_even (inv : FourManifoldInvariants) :
    (2 : ℤ) ∣ inv.signature + (inv.b2 : ℤ) := by
  unfold signature b2
  exact ⟨inv.b2Plus, by omega⟩

/-- If $16 \mid \sigma$ (Rokhlin's theorem), then $b_2$ is even. -/
theorem b2_even_of_rokhlin (inv : FourManifoldInvariants) (h_rok : (16 : ℤ) ∣ inv.signature) :
    (2 : ℤ) ∣ (inv.b2 : ℤ) := by
  obtain ⟨a, ha⟩ := dvd_trans (by decide : (2 : ℤ) ∣ 16) h_rok
  obtain ⟨b, hb⟩ := signature_add_b2_even inv
  exact ⟨b - a, by omega⟩

/-- **Lower bound attained by K3 under Rokhlin + $\frac{11}{8}$:**
if $16 \mid \sigma$, $\sigma \neq 0$, and $8 b_2 \ge 11 |\sigma|$, then
$b_2 \ge 22$, $b_2^+ \ge 3$, and $b_2^- \ge 3$ (a bound attained by K3). -/
theorem elevenEighths_minimal_nonzero_signature (inv : FourManifoldInvariants)
    (h_rok : (16 : ℤ) ∣ inv.signature) (h_nz : inv.signature ≠ 0)
    (h118 : inv.satisfiesElevenEighths) :
    22 ≤ inv.b2 ∧ 3 ≤ inv.b2Plus ∧ 3 ≤ inv.b2Minus := by
  have h_abs16 : 16 ≤ |inv.signature| := by
    obtain ⟨k, hk⟩ := h_rok
    have hk0 : k ≠ 0 := fun h0 => h_nz (by rw [hk, h0, mul_zero])
    rw [hk]
    rcases le_or_gt 0 k with hk_pos | hk_neg
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  have hb2 : 22 ≤ (inv.b2 : ℤ) := by
    have : 11 * 16 ≤ 8 * (inv.b2 : ℤ) := le_trans (by omega) h118
    omega
  have hb2_eq : (inv.b2 : ℤ) = (inv.b2Plus : ℤ) + (inv.b2Minus : ℤ) := by
    unfold b2; omega
  have hsig_eq : inv.signature = (inv.b2Plus : ℤ) - (inv.b2Minus : ℤ) := rfl
  unfold satisfiesElevenEighths at h118
  have hp' : 3 ≤ (inv.b2Plus : ℤ) := by
    rcases abs_choice inv.signature with h_pos | h_neg <;> omega
  have hm' : 3 ≤ (inv.b2Minus : ℤ) := by
    rcases abs_choice inv.signature with h_pos | h_neg <;> omega
  exact ⟨by omega, by omega, by omega⟩

/-- **Even definite forms under $\frac{11}{8}$:** if an intersection form is definite
($b_2^+ = 0$ or $b_2^- = 0$) and satisfies $8 b_2 \ge 11 |\sigma|$, then $b_2 = 0$. -/
theorem definite_b2_eq_zero_of_elevenEighths (inv : FourManifoldInvariants)
    (h_def : inv.b2Plus = 0 ∨ inv.b2Minus = 0)
    (h118 : inv.satisfiesElevenEighths) : inv.b2 = 0 := by
  unfold satisfiesElevenEighths b2 signature at *
  rcases h_def with hp | hm
  · rw [hp] at h118 ⊢
    simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at h118
    omega
  · rw [hm] at h118 ⊢
    simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg _)] at h118
    omega

/-- **$\frac{11}{8}$ bound on $b_2^+$ and $b_2^-$:** if $8 b_2 \ge 11 |\sigma|$ and
$16 \mid \sigma$, then $16 b_2^+ \ge 3 |\sigma|$ and $16 b_2^- \ge 3 |\sigma|$. -/
theorem elevenEighths_implies_b2Plus_b2Minus_ge (inv : FourManifoldInvariants)
    (h118 : inv.satisfiesElevenEighths) :
    3 * |inv.signature| ≤ 16 * (inv.b2Plus : ℤ) ∧
    3 * |inv.signature| ≤ 16 * (inv.b2Minus : ℤ) := by
  have hb2 : (inv.b2 : ℤ) = (inv.b2Plus : ℤ) + (inv.b2Minus : ℤ) := by
    unfold b2; omega
  have hsig : inv.signature = (inv.b2Plus : ℤ) - (inv.b2Minus : ℤ) := rfl
  have h118' : 11 * |inv.signature| ≤ 8 * ((inv.b2Plus : ℤ) + (inv.b2Minus : ℤ)) := by
    rw [← hb2]; exact h118
  rcases abs_choice inv.signature with h_pos | h_neg
  · rw [h_pos] at h118' ⊢
    rw [hsig] at h118' ⊢
    exact ⟨by omega, by omega⟩
  · rw [h_neg] at h118' ⊢
    rw [hsig] at h118' ⊢
    exact ⟨by omega, by omega⟩

/-- Connected sum of intersection-form invariants: $b_2^\pm$ add, and the form is even
iff both summands are even. -/
def connectedSum (inv₁ inv₂ : FourManifoldInvariants) : FourManifoldInvariants where
  b2Plus := inv₁.b2Plus + inv₂.b2Plus
  b2Minus := inv₁.b2Minus + inv₂.b2Minus
  isEven := inv₁.isEven && inv₂.isEven

theorem b2_connectedSum (inv₁ inv₂ : FourManifoldInvariants) :
    (connectedSum inv₁ inv₂).b2 = inv₁.b2 + inv₂.b2 := by
  simp [b2, connectedSum]; omega

theorem signature_connectedSum (inv₁ inv₂ : FourManifoldInvariants) :
    (connectedSum inv₁ inv₂).signature = inv₁.signature + inv₂.signature := by
  simp [signature, connectedSum]; omega

/-- The $\frac{11}{8}$-inequality is preserved at the level of invariants under `connectedSum`
(given additivity of $b_2^\pm$). -/
theorem satisfiesElevenEighths_connectedSum {inv₁ inv₂ : FourManifoldInvariants}
    (h₁ : inv₁.satisfiesElevenEighths) (h₂ : inv₂.satisfiesElevenEighths) :
    (connectedSum inv₁ inv₂).satisfiesElevenEighths := by
  unfold satisfiesElevenEighths at *
  rw [b2_connectedSum, signature_connectedSum]
  have h_abs : |inv₁.signature + inv₂.signature| ≤ |inv₁.signature| + |inv₂.signature| :=
    abs_add_le _ _
  omega

/-- Rokhlin's divisibility $16 \mid \sigma$ is preserved under connected sum. -/
theorem rokhlin_connectedSum {inv₁ inv₂ : FourManifoldInvariants}
    (h₁ : (16 : ℤ) ∣ inv₁.signature) (h₂ : (16 : ℤ) ∣ inv₂.signature) :
    (16 : ℤ) ∣ (connectedSum inv₁ inv₂).signature := by
  rw [signature_connectedSum]
  exact Int.dvd_add h₁ h₂

theorem connectedSum_comm (inv₁ inv₂ : FourManifoldInvariants) :
    connectedSum inv₁ inv₂ = connectedSum inv₂ inv₁ := by
  simp [connectedSum, Nat.add_comm, Bool.and_comm]

theorem connectedSum_assoc (inv₁ inv₂ inv₃ : FourManifoldInvariants) :
    connectedSum (connectedSum inv₁ inv₂) inv₃ =
      connectedSum inv₁ (connectedSum inv₂ inv₃) := by
  simp [connectedSum, Nat.add_assoc, Bool.and_assoc]

theorem k3ConnectedSum_add (k₁ k₂ : ℕ) :
    connectedSum (k3ConnectedSum k₁) (k3ConnectedSum k₂) = k3ConnectedSum (k₁ + k₂) := by
  simp [connectedSum, k3ConnectedSum, Nat.mul_add]

end FourManifoldInvariants

section ProblemStatement

/-- Abstract model of smooth, closed, simply-connected 4-manifolds with their
intersection-form invariants and diffeomorphism relation. -/
structure Smooth4ManifoldModel where
  /-- Type of smooth, closed, simply-connected 4-manifolds. -/
  Manifold : Type*
  /-- Intersection-form invariants $(b_2^+, b_2^-, \text{isEven})$. -/
  invariants : Manifold → FourManifoldInvariants
  /-- Homeomorphism equivalence relation. -/
  isHomeomorphic : Manifold → Manifold → Prop
  /-- Diffeomorphism equivalence relation. -/
  isDiffeomorphic : Manifold → Manifold → Prop
  /-- Smoothness implies Rokhlin's theorem: if the intersection form is even, $16 \mid \sigma$. -/
  rokhlin : ∀ M : Manifold, (invariants M).isEven = true → (16 : ℤ) ∣ (invariants M).signature

/-- **Geography ($\frac{11}{8}$-conjecture):** every smooth, closed, simply-connected
4-manifold with even intersection form satisfies $8 b_2(M) \ge 11 |\sigma(M)|$. -/
def ElevenEighthsConjecture (S : Smooth4ManifoldModel) : Prop :=
  ∀ M : S.Manifold, (S.invariants M).isEven = true →
    (S.invariants M).satisfiesElevenEighths

/-- **Botany:** classification of smooth, closed, simply-connected 4-manifolds with
given intersection-form invariants up to diffeomorphism. -/
def BotanyClassification (S : Smooth4ManifoldModel) (InvClass : Type*)
    (classify : S.Manifold → InvClass) : Prop :=
  ∀ M₁ M₂ : S.Manifold, S.invariants M₁ = S.invariants M₂ →
    (S.isDiffeomorphic M₁ M₂ ↔ classify M₁ = classify M₂)

/-- Under the $\frac{11}{8}$-conjecture and Rokhlin's theorem, any smooth, closed,
simply-connected 4-manifold with even intersection form and non-zero signature satisfies
$b_2 \ge 22$, $b_2^+ \ge 3$, and $b_2^- \ge 3$ (the K3 surface bounds). -/
theorem eleven_eighths_nonvanishing_sig_bounds (S : Smooth4ManifoldModel)
    (hconj : ElevenEighthsConjecture S) (M : S.Manifold)
    (heven : (S.invariants M).isEven = true)
    (hsig : (S.invariants M).signature ≠ 0) :
    22 ≤ (S.invariants M).b2 ∧
    3 ≤ (S.invariants M).b2Plus ∧
    3 ≤ (S.invariants M).b2Minus :=
  FourManifoldInvariants.elevenEighths_minimal_nonzero_signature (S.invariants M)
    (S.rokhlin M heven) hsig (hconj M heven)

/-- Model-level Rokhlin divisibility for connected-sum invariants. -/
theorem rokhlin_connectedSum_model (S : Smooth4ManifoldModel) (M₁ M₂ : S.Manifold)
    (heven₁ : (S.invariants M₁).isEven = true)
    (heven₂ : (S.invariants M₂).isEven = true) :
    (16 : ℤ) ∣ (FourManifoldInvariants.connectedSum (S.invariants M₁) (S.invariants M₂)).signature :=
  FourManifoldInvariants.rokhlin_connectedSum (S.rokhlin M₁ heven₁) (S.rokhlin M₂ heven₂)

/-- **Smooth Poincaré Conjecture in Dimension 4 (Problem 9):** every smooth 4-manifold
homeomorphic to $S^4$ is diffeomorphic to $S^4$. -/
def SmoothPoincare4D (S : Smooth4ManifoldModel) (sphere4 : S.Manifold) : Prop :=
  ∀ M : S.Manifold, S.isHomeomorphic M sphere4 → S.isDiffeomorphic M sphere4

/-- **Smooth Poincaré Conjecture in Dimension 4** (concrete statement using Mathlib's
`Homeomorph` and `Diffeomorph` on smooth 4-manifolds): every smooth closed 4-manifold
homeomorphic to `S⁴` is diffeomorphic to `S⁴`. -/
def SmoothPoincare4DConcrete (S4 : Type*) [TopologicalSpace S4]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) S4]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ⊤ S4] : Prop :=
  ∀ (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ⊤ M],
    Nonempty (M ≃ₜ S4) →
    Nonempty (Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) M S4 ⊤)

/-- **Smooth Poincaré Conjecture in Dimension 4** instantiated at the standard unit 4-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`. -/
def SmoothPoincare4DStandard : Prop :=
  SmoothPoincare4DConcrete.{0, 0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

end ProblemStatement

end PostMillenniumProblems.Topology
