module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def levelComponent (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : Jet K (m + 1) ι :=
  (wittEval p K (uni p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def jetValues (x : Pt p ι Ω) (v : Var fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def freeSpecialization (T : Finset ι) (x : Pt p ι Ω) :
    Jet K (m + 1) ι →ₐ[K] MvPolynomial (Var fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (jetValues (m := m) x v) else X v
end Defs

def LevelComponentDerivative : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (levelComponent (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def GenericDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (Jet K (m + 1) ι)) (f : Jet K (m + 1) ι) (s : MvPolynomial (Var fun _ : ι => m + 1) Ω),
    eval (jetValues x) s ≠ 0 →
    s * freeSpecialization T x f ∈ Ideal.span (freeSpecialization T x '' G) →
    ∃ s' : Jet K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def GenericSlidesOfParts : Prop := LevelComponentDerivative → GenericDescent → GenericSlidesOf

end AbcNumberFields.V.Four
