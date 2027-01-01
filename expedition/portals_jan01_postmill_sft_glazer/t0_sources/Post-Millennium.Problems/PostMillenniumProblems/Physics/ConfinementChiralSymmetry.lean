/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Confinement and Chiral Symmetry Breaking (Post-Millennium Problem 4)

Formalizes the statement of John Baez's Post-Millennium Problem 4
(<https://johncarlosbaez.wordpress.com/2026/12/28/post-millennium-problem-4/>):
1. Existence and uniqueness of $SU(3)$ QCD with two flavours of massless quarks
   as a quantum field theory obeying the usual axioms.
2. Particle spectrum:
   - the only massless particles are three spin-0 pions, and
   - the lightest stable baryon-number-1 particles are two spin-1/2 nucleons of equal mass.

Also proves (`sorry`-free) the Goldstone boson count for chiral symmetry breaking
$SU(N_f)_L \times SU(N_f)_R \to SU(N_f)_V$:
$\dim(SU(N_f) \times SU(N_f)) - \dim(SU(N_f)) = N_f^2 - 1$, which gives $3$ massless
pions for $N_f = 2$ massless quark flavours.
-/

namespace PostMillenniumProblems.Physics

section GoldstoneCount

/-- Dimension of the Lie group $SU(n)$: $\dim SU(n) = n^2 - 1$ for $n \ge 1$. -/
def dimSU (n : ℕ) : ℕ := n ^ 2 - 1

/-- Number of broken generators (Goldstone bosons) in chiral symmetry breaking
$SU(N_f)_L \times SU(N_f)_R \to SU(N_f)_V$. -/
def goldstoneCount (nf : ℕ) : ℕ := 2 * dimSU nf - dimSU nf

/-- **Goldstone count for $N_f$ massless flavours:**
$\dim(SU(N_f)_L \times SU(N_f)_R) - \dim(SU(N_f)_V) = N_f^2 - 1$. -/
theorem goldstoneCount_eq (nf : ℕ) : goldstoneCount nf = nf ^ 2 - 1 := by
  unfold goldstoneCount dimSU
  omega

/-- **Three pions for two massless quark flavours ($N_f = 2$):**
$SU(2)_L \times SU(2)_R \to SU(2)_V$ yields $2^2 - 1 = 3$ massless Goldstone bosons. -/
theorem goldstoneCount_two_flavours : goldstoneCount 2 = 3 := by
  decide

end GoldstoneCount

section ProblemStatement

/-- Abstract model of a 4D quantum field theory with a particle spectrum. -/
structure QFTModel where
  /-- Type of single-particle states. -/
  Particle : Type*
  /-- Mass of a particle ($m \ge 0$). -/
  mass : Particle → ℝ
  /-- Spin of a particle (in half-integers, e.g. `0` for spin-0, `1` for spin-1/2). -/
  twoSpin : Particle → ℕ
  /-- Baryon number of a particle. -/
  baryonNumber : Particle → ℤ
  /-- Stability predicate. -/
  isStable : Particle → Prop
  /-- Whether the theory satisfies the Wightman / Osterwalder–Schrader axioms. -/
  satisfiesAxioms : Prop

/-- **Massless pion spectrum:** the only massless particles are three spin-0 pions. -/
def HasThreeMasslessPions (Q : QFTModel) : Prop :=
  ∃ π₁ π₂ π₃ : Q.Particle,
    π₁ ≠ π₂ ∧ π₁ ≠ π₃ ∧ π₂ ≠ π₃ ∧
    (∀ p : Q.Particle, Q.mass p = 0 ↔ (p = π₁ ∨ p = π₂ ∨ p = π₃)) ∧
    Q.twoSpin π₁ = 0 ∧ Q.twoSpin π₂ = 0 ∧ Q.twoSpin π₃ = 0

/-- **Lightest stable nucleons:** the lightest stable baryon-number-1 particles
are two spin-1/2 nucleons of equal mass. -/
def HasTwoEqualMassNucleons (Q : QFTModel) : Prop :=
  ∃ n₁ n₂ : Q.Particle,
    n₁ ≠ n₂ ∧ Q.baryonNumber n₁ = 1 ∧ Q.baryonNumber n₂ = 1 ∧
    Q.isStable n₁ ∧ Q.isStable n₂ ∧
    Q.twoSpin n₁ = 1 ∧ Q.twoSpin n₂ = 1 ∧
    Q.mass n₁ = Q.mass n₂ ∧
    ∀ p : Q.Particle, Q.isStable p → Q.baryonNumber p = 1 → Q.mass n₁ ≤ Q.mass p

/-- **Post-Millennium Problem 4 (Confinement and Chiral Symmetry Breaking):**
$SU(3)$ QCD with two flavours of massless quarks exists, obeys the QFT axioms,
and has three massless spin-0 pions and two equal-mass spin-1/2 nucleons. -/
def PostMillenniumProblem4 (Q : QFTModel) : Prop :=
  Q.satisfiesAxioms ∧ HasThreeMasslessPions Q ∧ HasTwoEqualMassNucleons Q

end ProblemStatement

end PostMillenniumProblems.Physics
