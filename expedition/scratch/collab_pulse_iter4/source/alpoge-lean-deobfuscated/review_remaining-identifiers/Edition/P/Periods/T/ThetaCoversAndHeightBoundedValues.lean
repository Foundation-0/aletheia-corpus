/- Reading edition
Defines analytic theta covers of abelian varieties with Galois action, bounded-height
complex numbers, and propositions asserting computable height bounds for normalized theta
values at torsion points.
-/

import P.Periods.B.BoundedProjectiveModelsOfAbelianVarieties
import P.Periods.E.EffectivePeriodAndPolarizationConditions
import P.Periods.T.ThetaTranslateSeparationByDuality

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois Height

def LowHeight (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure ThetaCoverData (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  siegelProof : CellAssignment Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = localShiftPoint l
  exponent : ∀ l, map (k • localShiftPoint l) = 0
  conjugate : ∀ σ : Γ, ∃ F, IsHolomorphicAtIdentity Ω 1 F ∧ (∀ l, map l = 0 → translateWitt 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (thetaChar Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace ThetaCoverData
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : ThetaCoverData g k C Γ)

def IsThetaForm2 (F : V (Fin g) → ℂ) : Prop := IsHolomorphicAtIdentity X.Ω 1 F ∧ ∀ l, X.map l = 0 → translateWitt 1 (16 • l) F = F

def IntertwinesGalois (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def val_translate (b : LayeredIndex (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 b) then translateWitt 1 (point2 b) (thetaChar X.Ω) else 0

structure IsAdmissible15 (M B : ℕ) (ω : ℂ) : Prop where
  low : LowHeight B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure AlgebraicBounded (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  hTorsionAlg : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → LowHeight B (F x)

structure IsAdapted5 {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.IsThetaForm2 (ψ i)
  galois_one : ∀ σ i, X.IntertwinesGalois σ (ψ i) (ψ i)
  hSpan35 : ∀ b, X.val_translate b ∈ Submodule.span ℂ (Set.range ψ)

structure ProjectiveEmbedding {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : IsProjectiveLatticeEmbedding f Λ
  mem_iff : ∀ a, remaining_condition X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (remaining_condition X.Ω a) = c • fun i => ψ i (16 • a)

end ThetaCoverData

def nestedBound3 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def UniformizationData.IsUniformizedBy {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ} (F : UniformizationData A e g)
    (X : ThetaCoverData g k (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ remaining_condition X.Ω a)) ∧
    ∀ σ P, (X.action σ P).schemeHom = CategoryTheory.CategoryStruct.comp (specMap2 (σ.1 : ℂ →+* ℂ)) P.schemeHom

variable (β : ℕ → ℕ)

def UniformTorsionCoverBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, HoldsForBoundedFields (β n) n fun {_ _ _ g} F =>
  ∃ X : ThetaCoverData g (H n).factorial _ _, F.IsUniformizedBy X

def ComputableThetaValueHeights : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, HoldsForBoundedFields (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : ThetaCoverData g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.IsUniformizedBy X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.IsAdmissible15 M (H n t) ω ∧ ∀ b, X.AlgebraicBounded M (H n t) (c • X.val_translate b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.val_translate b x) = c * X.val_translate b x

end PeriodLatticeRealization
