import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree HCone

def PlaneActsByMkU : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FiniteLengthSystem.{0} (JetTheory.Kb p)} {κ : ℝ}
  (X : ExactModuleSystem m Ω κ) {Φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : WittVectorAction (n := m + 1) (fun z => (X.plane z).map h) D c,
      ∀ ξ, u.U ξ = mkU (fun z => (X.plane z).map h) D ξ

def JointOfPlanes : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)) (d : Dat ζ κ j E)
  (D c : ℕ) (u : ∀ β, WittVectorAction (d.lw β) D c),
    ∃ w : PolynomialUnitFamily d.geo D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = orderedBlockProd fun β => ((u β).U (ξ β)).1

def FrameAtPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → Witt p), IsFrame (Matrix.of (G.fr dep y fun α : G.BlockVariableName dep => Pi.single α (1 : Witt p)))

def ContConeSplit : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n)
  (ξ : CombOver W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n))
  (y : ι → Witt p) (hj : ∀ β : WittPolynomials.Var dep, β.1.2 < n), IsFrameRule ζ ξ κ → Unif (fun ω α => E α ω) →
    IsFrame (Matrix.of (G.fr dep y fun α : G.BlockVariableName dep => Pi.single α (1 : Witt p))) →
    contCone ξ E y ∅ = 0 ∧ ∀ (β : WittPolynomials.Var dep) (T : Finset (WittPolynomials.Var dep)), β ∉ T →
      contCone ξ E y (insert β T) =
        ξ E (lineRow β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ contCone ξ E y T

def MovedCone : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → NameSampleSpace → ZMod (p ^ n)) (d : Dat ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, WittVectorAction (d.lw β) D c) (ξ : WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, Shifts ((u β).U (ξ β)).1 (d.lw β 0).up (t β) ε) →
    ∀ T, Shifts (orderedBlockProd fun β => ((u β).U (ξ β)).1) (conePoint₂ ζ j E 0 (chi T) 0) (cone T) (T.card * ε)

def BlockOperatorsOf : Prop :=
  PlaneActsByMkU → JointOfPlanes → FrameAtPoint → ContConeSplit → MovedCone → BlockOperators

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
