/- Reading edition
Defines filtered coordinate charts linked by polynomial relations with invertible partial
derivatives, compatible Witt vector families and substitutions induced by Witt powers.
-/

import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup
import P.CoordinateModels.W.WeightedWittCoordinatePolynomials

section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure filtrationScore (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev ChartPolynomial (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def rowPrimePowerWeight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def chartVariableWeight {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def evalConstantCoeff2 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def evalWittPolynomial2 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittAuxiliary.constantLift p K A) x P
def wittVectorOfFiniteTail {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure ImplicitChartRelation {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H) (g : ℕ) (y : R)
    (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def ImplicitChartRelation.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtrationScore K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : ImplicitChartRelation p K Φ g y ξ) : R :=
        -(E.u * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
structure FilteredChartTree {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H) (g : ℕ)
    (B : Type) where
  ξ : B → Fin s → R
  xiInv : B → Fin s → R
  inv : ∀ β i, ξ β i * xiInv β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ xiInv β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  rk_le : ∀ β, rk β ≤ s
  rk_root : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → ImplicitChartRelation p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  jac_root : jac root = 1
  jac_step : ∀ β h, jac β = jac (par β) * (E β h).M
structure FilteredChartTree.CoordinateFamily {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtrationScore K R s H} {g : ℕ}
    {B : Type} (𝒯 : FilteredChartTree p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  level2 : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  target_matches : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (evalWittPolynomial2 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β))
      (𝒯.E β h).P).coeff j = 0
def wittPowerSubstitution (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    ChartPolynomial R s m →ₐ[R] ChartPolynomial R s m :=
  aeval fun v => ((wittVectorOfFiniteTail p (A := ChartPolynomial R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else wittVectorOfFiniteTail p (A := ChartPolynomial R s m) 1 fun j => X (v.1, j)) :
        WittVector p (ChartPolynomial R s m))).coeff (v.2 + 1)

end ArithmeticCore.UniformSelection.AuxVar
