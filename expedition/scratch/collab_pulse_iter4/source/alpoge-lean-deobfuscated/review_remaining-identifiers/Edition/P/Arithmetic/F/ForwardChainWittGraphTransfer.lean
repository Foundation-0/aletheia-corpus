/- Reading edition
Defines localized Witt evaluation and forward chain conditions, establishes numerical
bounds, and transfers denominator-cleared identities to a bounded submodule of augmented
graph relations.
-/

import P.Arithmetic.W.WittChainTransferStatements
import P.Vojta.F.FrobeniusRelationsAndHouseBounds
import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

structure Data2 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (ResidueClosureWittVectors p)
  num : β → MvPolynomial α (ResidueClosureWittVectors p)
  ρ : κ → MvPolynomial α (ResidueClosureWittVectors p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  nPos : 0 < n
  derivation_X_recursion : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  cubeLe : c ^ 3 ≤ k'
  denLe : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  deg_le : ∀ i, (ρ i).totalDegree ≤ N
  tauBounds : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  denNeZero : denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den ≠ 0
  T : WittCoordinatePolynomial (PrimeFieldClosure p) n (α ⊕ β) →ₗ[PrimeFieldClosure p] WittCoordinatePolynomial (PrimeFieldClosure p) n (α ⊕ β)
  pullCommute : ∀ F A, T (pull p (PrimeFieldClosure p) n .inl F * A) = pull p (PrimeFieldClosure p) n .inl F * T A
  T_one : T 1 = denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den ^ n
  weightBound8 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ weightAtMost p _ (PrimeFieldClosure p) ω δ →
    T A ∈ weightAtMost p _ (PrimeFieldClosure p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  transfer_bound2 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b → VanishesOnGraph p (PrimeFieldClosure p) n den num A →
    denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      relationSpace p (PrimeFieldClosure p) n b (rel p (PrimeFieldClosure p) n den num) * weightAtMost p _ (PrimeFieldClosure p) 1 (b + n * N * b : ℕ)
  split_gadget_property_all_levels : HasInjectivePullbackProperties p (PrimeFieldClosure p) n
  localData18 : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement
  generic2 : VanishingAtPolesCriterion

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

def denominatorFrobeniusPower2 : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α := (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p _ (PrimeFieldClosure p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α)

def localizedUniversal : CoordinateFamily p α D.Field := fun a =>
  WittVector.map (algebraMap (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field) (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a)

def inverseDenominator : WittVector p D.Field := Ring.inverse (evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal D.den)

def trivialAbelianVariety : CoordinateFamily p (α ⊕ β) D.Field := Sum.elim D.localizedUniversal fun l =>
    D.inverseDenominator * evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.num l)

def graphEval2 : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] D.Field := ev (PrimeFieldClosure p) _ D.trivialAbelianVariety

def localizedEvalSpace (b : ℝ) : Submodule (PrimeFieldClosure p) D.Field :=
  evalSpace p (PrimeFieldClosure p) D.n (fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) b

def differenceChartEquations : Submodule (PrimeFieldClosure p) D.Field :=
  positiveFilteredSpan p (PrimeFieldClosure p) D.n D.k fun i => evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.ρ i)

def IsForwardChain (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.localizedEvalSpace D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β), P ∈ weightAtMost p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weightAtMost p _ _ 1 D.k ∧
        R ∈ weightAtMost p _ _ 1 D.k ∧
      q ∈ Submodule.span (PrimeFieldClosure p) {D.graphEval2 P} * D.localizedEvalSpace D.k ⊔ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k ∧
      D.graphEval2 (P - leftVariableFrobeniusPower p (PrimeFieldClosure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k

def auxiliaryPolys : CoordinateFamily p (Option (β ⊕ κ)) (WittCoordinatePolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (wittVariables p _ (PrimeFieldClosure p)) (augmentedGraphEquations D.den D.num D.ρ i)

def stageFactor (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def to_exp_poly (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def scaledGermValuation (j : ℕ) : Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) :=
  wittNullSpace p D.n D.k' (augmentedGraphEquations D.den D.num D.ρ) D.stageFactor D.to_exp_poly D.τ D.bound j

def relationSubmodule3 : Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := relationSpace p (PrimeFieldClosure p) D.n D.k' D.auxiliaryPolys

def pullLeft : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α →ₐ[PrimeFieldClosure p] WittCoordinatePolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (PrimeFieldClosure p) D.n fun a => .inl (.inl a)

def liftGraphVars : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] WittCoordinatePolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (PrimeFieldClosure p) D.n .inl

def baseWeight : ℕ := (D.N + 2) * (D.k + 1)

def spanLevel (a : ℕ) : ℕ := D.baseWeight * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.baseWeight *
    (D.H + 2) ^ D.len

def globalWeightBound : ℕ := 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len)

def denominatorExponent3 : ℕ := D.n * D.globalWeightBound

def CoverStage (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.differenceChartEquations) ^ ((D.H + 2) ^ a) * D.localizedEvalSpace (D.spanLevel a), ∀ Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * y →
    D.pullLeft Q ∈ (D.scaledGermValuation (3 * a) ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ)

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace AdmissibleBounds

theorem totalDegree_le3 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have hH2LeH10 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have hOneLeH2 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have hNineLeS4 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have hS2LeS5 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans hS2LeS5 (Nat.le_mul_of_pos_right _ hOneLeH2)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hNineLeS4) hH2LeH10
    _ = (s * h) ^ 10 := by ring

end AdmissibleBounds

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

theorem four_le_c : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.derivation_X_recursion]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem four_mul_c_sq_le_kPrime : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.four_le_c
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.cubeLe

theorem transfer_bound_le_c :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.derivation_X_recursion]
  exact AdmissibleBounds.totalDegree_le3 D.N D.n D.k D.t D.H D.len

theorem stage_bound_succ_add_cost_le {a : ℕ} (ha : a < D.len) :
    D.spanLevel (a + 1) + D.baseWeight * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.spanLevel a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold spanLevel
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.baseWeight * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem stage_bound_add_power_cost_le_global {a : ℕ} (ha : a ≤ D.len) :
    D.spanLevel a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.globalWeightBound := by
  have hk : (D.N + 1) * D.k ≤ D.baseWeight := by unfold baseWeight; nlinarith
  unfold spanLevel globalWeightBound
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.baseWeight * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.baseWeight * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.baseWeight * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.baseWeight * (D.H + 2) ^ D.len +
          D.baseWeight * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.baseWeight ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.baseWeight * (D.H + 2) ^ (D.len + 1) + D.baseWeight * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.baseWeight * (D.H + 2) ^ (2 * D.len) + D.baseWeight * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := by ring

theorem terminal_power_mul_k_le_stage_bound : (D.H + 2) ^ D.len * D.k ≤ D.spanLevel D.len := by
  have hk : D.k ≤ D.baseWeight := by unfold baseWeight; nlinarith
  unfold spanLevel
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.baseWeight]
  exact Nat.mul_le_mul_left _ hk

theorem succ_power_mul_step_bound_le_global {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.baseWeight ≤
    D.globalWeightBound := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold globalWeightBound
  calc (D.H + 2) ^ (a + 1) * D.baseWeight ≤ (D.H + 2) ^ (2 * D.len) * D.baseWeight :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.baseWeight) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := by ring

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem graph_family_inl_eq_localized : D.trivialAbelianVariety ∘ Sum.inl = D.localizedUniversal := rfl

private theorem localized_eval_eq_algebra_map (F : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) :
    ev (PrimeFieldClosure p) (fun _ : α => D.n) D.localizedUniversal F = algebraMap _ D.Field F := by
  have h : ev (PrimeFieldClosure p) (fun _ : α => D.n) D.localizedUniversal =
      IsScalarTower.toAlgHom (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_X, IsScalarTower.coe_toAlgHom', localizedUniversal, WittVector.map_coeff]
    simp [wittVariables, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem localized_witt_eval_eq_map (P : MvPolynomial α (ResidueClosureWittVectors p)) :
    evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal P =
      WittVector.map (algebraMap (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field)
          (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p _ (PrimeFieldClosure p)) P) := by
  rw [evalWittPolynomial, evalWittPolynomial, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pull_denominator_frobenius_power : pull p (PrimeFieldClosure p) D.n .inl D.denominatorFrobeniusPower2 = denominatorFrobeniusPower p (PrimeFieldClosure p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.map_pull_eval_wittVariables (p := p) (K := PrimeFieldClosure p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [denominatorFrobeniusPower2, map_pow, denominatorFrobeniusPower, evalWittPolynomial, evalWittPolynomial, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem graph_den_coeff_zero_ne_zero : (evalWittPolynomial p (PrimeFieldClosure p) (D.trivialAbelianVariety ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [graph_family_inl_eq_localized, localized_witt_eval_eq_map, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.denNeZero ?_
  rw [← pull_denominator_frobenius_power, denominatorFrobeniusPower2, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem den_mul_inverse_den_eq_one : evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal D.den * D.inverseDenominator = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.graph_den_coeff_zero_ne_zero)

theorem den_mul_graph_coord_eq_num (l : β) :
    evalWittPolynomial p (PrimeFieldClosure p) (D.trivialAbelianVariety ∘ .inl) D.den * D.trivialAbelianVariety (.inr l) =
        evalWittPolynomial p (PrimeFieldClosure p) (D.trivialAbelianVariety ∘ .inl) (D.num l) := by
  rw [graph_family_inl_eq_localized, show D.trivialAbelianVariety (.inr l) =
      D.inverseDenominator * evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.num l) from rfl,
    ← mul_assoc, den_mul_inverse_den_eq_one, one_mul]

theorem gen_succ_pull (F : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) : D.graphEval2 (pull p (PrimeFieldClosure p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [graphEval2, (D.split_gadget_property_all_levels Sum.inl Sum.inl_injective).2.2.1, graph_family_inl_eq_localized, localized_eval_eq_algebra_map]

theorem graph_base_eval_injective : Function.Injective (ev (PrimeFieldClosure p) (fun _ : α => D.n) (D.trivialAbelianVariety ∘ .inl)) := by
  intro F G h
  rw [graph_family_inl_eq_localized, localized_eval_eq_algebra_map, localized_eval_eq_algebra_map] at h
  exact IsFractionRing.injective _ _ h

theorem exists_forward_chain (h : ForwardChain p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field, D.IsForwardChain 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.trivialAbelianVariety D.inverseDenominator D.den_mul_inverse_den_eq_one fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem lift_graph_pull_inl_eq_lift_base (F : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) : D.liftGraphVars (pull p (PrimeFieldClosure p) D.n .inl F) =
    D.pullLeft F := by
  have h1 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PrimeFieldClosure p) _ (fun s => wittVariables p (fun _ : α ⊕ β => D.n) (PrimeFieldClosure p) (Sum.inl s)) F := rfl
  rw [liftGraphVars, pullLeft, h1, ArithmeticCore.UniformSelection.IsSplitGadget.pull_ev]
  simp only [ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.map_pull_wittVariables]
  rfl

private theorem map_pull_rel (l : β) :
    WittVector.map (pull p (PrimeFieldClosure p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (PrimeFieldClosure p) D.n D.den D.num l) = D.auxiliaryPolys (some (.inl l)) := by
  simp only [rel, auxiliaryPolys, augmentedGraphEquations, evalWittPolynomial, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.map_pull_eval_wittVariables,
        ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.map_pull_wittVariables, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (hTwoBLeK : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)}
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α} (hA : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b) (hQ : Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b)
    (h : algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ e * D.graphEval2 A = algebraMap _ D.Field Q) :
    D.pullLeft D.denominatorFrobeniusPower2 ^ (e + D.n * (2 * b - 1)) * D.liftGraphVars (D.T A) -
      D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b)) * D.pullLeft Q ∈
        D.relationSubmodule3 * weightAtMost p _ (PrimeFieldClosure p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨pulledDen, hpd⟩ : ∃ pulledDen, pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) D.denominatorFrobeniusPower2 = pulledDen := ⟨_, rfl⟩
  have hDenEq : denominatorFrobeniusPower p (PrimeFieldClosure p) D.n (β := β) D.den = pulledDen := D.pull_denominator_frobenius_power.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = pulledDen ^ e * A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have hEvZero : ev (PrimeFieldClosure p) _ D.trivialAbelianVariety A' = 0 := by
    change D.graphEval2 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.gen_succ_pull, D.gen_succ_pull, h, sub_self]
  have hRelHolds : VanishesOnGraph p (PrimeFieldClosure p) D.n D.den D.num A' :=
    D.generic2 p (PrimeFieldClosure p) α β D.Field D.n D.den D.num D.trivialAbelianVariety A' D.nPos D.graph_base_eval_injective
        D.graph_den_coeff_zero_ne_zero
      D.den_mul_graph_coord_eq_num hEvZero
  have hPullInl := D.split_gadget_property_all_levels (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have hPullQMem : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b :=
    hPullInl.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have hPowMem : pulledDen ^ e ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (e * D.N : ℕ) := by
    have := pow_mem_weight_le (ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.denominator_frobenius_power_weight_bound (β := β) D.nPos D.denLe) e
    rw [hDenEq] at this
    simpa [Nat.cast_mul] using this
  have hAMem : A' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 (mul_mem_weightAtMost hPowMem hA) ?_)
      (ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 hPullQMem ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.transfer_bound2 (2 * b) A' (by omega) hAMem hRelHolds
  rw [hDenEq] at hT
  have hTA : D.T A' = pulledDen ^ e * D.T A - pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * pulledDen ^ D.n := by
    have hPullT : D.T (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q * pulledDen ^ D.n := by
      rw [← mul_one (pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) Q), D.pullCommute, D.T_one, mul_one, hDenEq]
    rw [hA', map_sub, hPullT, ← hpd, ← map_pow, D.pullCommute]
  have hScaledDiff : pulledDen ^ (e + D.n * (2 * b - 1)) * D.T A - pulledDen ^ (D.n * (2 * b)) * pull p (PrimeFieldClosure p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      pulledDen ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hTA, h2]
    ring
  have hRelMap : (relationSpace p (PrimeFieldClosure p) D.n (2 * b) (rel p (PrimeFieldClosure p) D.n D.den D.num)).map
      D.liftGraphVars.toLinearMap ≤ D.relationSubmodule3 :=
    ((D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.auxiliaryPolys (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.map_pull_rel l]).trans (ArithmeticCore.UniformSelection.IntegralCoefficientBound.relationSpace_mono9 hTwoBLeK _)
  have hMapWeightLe : ∀ c : ℝ, (weightAtMost p _ (PrimeFieldClosure p) 1 c).map D.liftGraphVars.toLinearMap ≤ weightAtMost p _ (PrimeFieldClosure p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.liftGraphVars.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hScaledDiff] at h1
  have h2 := mul_le_mul' hRelMap (hMapWeightLe _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.lift_graph_pull_inl_eq_lift_base,
    D.lift_graph_pull_inl_eq_lift_base] at h2
  exact h2

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction

end
