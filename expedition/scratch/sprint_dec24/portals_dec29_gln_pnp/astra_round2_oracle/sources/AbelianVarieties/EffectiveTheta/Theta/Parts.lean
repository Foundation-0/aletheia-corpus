import AbelianVarieties.EffectiveTheta.Theta.GaussMapStatement
import AbelianVarieties.ThetaFunctions.ThetaSeries.Defs

namespace ThetaBound

open AnalyticThetaSeries.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def nulls (M : ℕ) (Ω : Matrix ν ν ℂ) (b : ThetaIndex ν M) : ℂ := ThetaSeriesValue Ω (pt b)

noncomputable def jet (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ cx a.2)

noncomputable def frame (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (ThetaIndex ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (pt b) a) * jet Ω (a + pt b) j

noncomputable def point (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : ThetaIndex ν N) : ℂ := frame N Ω a b none

noncomputable def tangent (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → ThetaIndex ν N) : ℂ :=
  ((frame N Ω a).submatrix I id).det

noncomputable def torsion (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • lat l

end

def Represents {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure NullPoint (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : ThetaIndex (Fin g) M → L
  siegel : InSiegelHalfSpace₂ Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  represents : Represents i y (nulls M Ω)

def ThetaAt (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : NullPoint g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def ThetaWith (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ThetaAt g (M g) (C g)

def Immersion (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, InSiegelHalfSpace₂ Ω → ∀ a, tangent N Ω a ≠ 0

def TangentHeight (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : NullPoint g M L) l w,
  Represents z.i w (tangent N z.Ω (torsion M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def TangentBound : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ Immersion g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, TangentHeight g N M c

def TangentBoundEff : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ Immersion g (N g) ∧ ∀ M ≠ 0, N g ∣ M → TangentHeight g (N g) M (c g M)

def TangentKernel : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (ThetaIndex (Fin g) N) ℂ), InSiegelHalfSpace₂ Ω →
  Q.IsHomogeneous k → (∀ a, eval (point N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (point N Ω a) (pderiv b Q) * frame N Ω a b j = 0

def TorsionRational : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : NullPoint g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, Represents z.i x (point N z.Ω (torsion M l)) ∧ logHeight x ≤ logHeight z.y

def TorsionDense : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × ThetaIndex (Fin g) N) ℂ)), InSiegelHalfSpace₂ Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => point N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => point N Ω (torsion M (l v.1)) v.2) H ≠ 0

def Equations (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : NullPoint g M L),
  Even N → Immersion g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → ThetaIndex (Fin g) N) (d : ℕ) (ρ : ThetaIndex (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (point N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (point N z.Ω a) Q = 0) ∧ ∃ a, eval (point N z.Ω a) (pderiv b Q) ≠ 0

def Descent : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, GaussHyp.GaussWith e C → TangentKernel →
    TorsionRational → TorsionDense → Equations k → ∀ g N c, N ≠ 0 → Even N → Immersion g N →
      TangentHeight g N (N * (m g N + 1)) c →
        ThetaAt g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def Statement : Prop := ∀ e C, GaussHyp.GaussWith e C →
  (∃ M C', ThetaWith M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ ThetaWith M C')

end ThetaBound
