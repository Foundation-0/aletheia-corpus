import AbcConjecture.NumberFields.CurveHeightBound.Statement
import AbcConjecture.NumberFields.Foundations.UniformReduction

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

section
variable {R : Type} [CommRing R]
def toRel (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def rho (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![toRel G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure IsMonicWeightedForm {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure IrreducibleCurveData {K : Type} [Field K] (a N : ℕ) (G : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : Form a N G
  lamIsHomogeneous : lam.IsHomogeneous (a - 1)
  irr : Irreducible G
  R : ∀ h : BinaryFormRing K, h ∣ res G (derivative G) → h ∣ res G (fD G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def TT (a N : ℕ) : ℕ := 8 * a * N ^ 2
def n0 (a N : ℕ) : ℕ := TT a N * (a * N + 2) + 2 * a * (N - 1)
def kP (a N : ℕ) : ℕ := n0 a N + 100 * a ^ 2 * N ^ 4 + 5
def kD (a N d : ℕ) : ℕ := 2 * (d + 1) * kP a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev depthTwo : Fin 5 → ℕ := fun _ => 2
def wittReduction {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def AlgOne : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], kP a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (Kb p)))[X]) (m0 : WittVector p (Kb p)) (ζ : Fin 5 → WittVector p (Kb p))
    (α β : Kb p) (lam : BinaryFormRing (Kb p)), IsMonicWeightedForm a N G →
    IrreducibleCurveData a N (G.map (MvPolynomial.map wittReduction)) α β lam →
    MvPolynomial.eval ![0, 1] (res (G.map (MvPolynomial.map wittReduction)) (derivative (G.map (MvPolynomial.map wittReduction)))) ≠ 0 →
    MvPolynomial.eval ![wittReduction (ζ 0), wittReduction (ζ 2)]
      (res (G.map (MvPolynomial.map wittReduction)) (derivative (G.map (MvPolynomial.map wittReduction)))) ≠ 0 →
    wittReduction (ζ 0) ≠ 0 → wittReduction m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (rho G m0 q) = 0) →
    ∃ P : O (Kb p) depthTwo, P ∈ weightedDegreeLE p depthTwo (Kb p) 1 (kP a N) ∧ P ∈ weightedDegreeLE p depthTwo (Kb p) (wt a) (n0 a N) ∧
      P ∈ (Submodule.span (Kb p) {bar p depthTwo (Kb p) (MvPolynomial.X 0) ^ (n0 a N + 1)} ⊔
          null₀ p (Kb p) 2 (kP a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (uni p depthTwo (Kb p)) (rho G m0 q))) *
        weightedDegreeLE p depthTwo (Kb p) 1 (kP a N) ∧
      ev (Kb p) depthTwo ζ P ≠ 0

def ConjugateProductNonvanishing : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (Kb p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (τx : ℝ), 0 ≤ τx → 2 * d * kP a N ≤ k →
    (∀ i, ∃ P : O (Kb p) depthTwo, P ∈ weightedDegreeLE p depthTwo (Kb p) 1 (kP a N) ∧ P ∈ weightedDegreeLE p depthTwo (Kb p) (wt a) (n0 a N) ∧
      P ∈ (Submodule.span (Kb p) {bar p depthTwo (Kb p) (MvPolynomial.X 0) ^ (n0 a N + 1)} ⊔
          null₀ p (Kb p) 2 (kP a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (uni p depthTwo (Kb p))
            (rho (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weightedDegreeLE p depthTwo (Kb p) 1 (kP a N) ∧
      ev (Kb p) depthTwo (fun l => σ i (z l)) P ≠ 0) →
    ∃ Gd ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (Kb p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => uni p (fun _ : Fin 5 × Fin d => 2) (Kb p) (l, q.2)) (rho G m0 q.1))
        (fun q => (fun l => τx * wt a l) q.1) (fun _ => d * n0 a N * τx)
        (fun j _ => (∏ i, bar p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => n0 a N + 1) j) 1,
      ev (Kb p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) Gd ≠ 0

def FieldD (cD : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((cD a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam + Real.log |(discr F : ℝ)|) < AbcVojtaHyperbolicity.ht t →
    ∃ (J : ℝ) (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (τx : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ τx ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ τx * wt a l * J ∧ τx * wt a l ≤ 1 / 5) ∧
      (∀ i, (rho Gi m0 i).totalDegree ≤ kD a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((rho Gi m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (rho Gi m0 i) = 0) ∧
      lp (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * n0 a N * τx : ℝ) + 1 / kD a N d ≤ (n0 a N + 1 : ℕ) * (lp (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ lp M ≤ kD a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ M → kD a N d < p →
        ∃ (α' β' : Kb p) (lam' : BinaryFormRing (Kb p)), IsMonicWeightedForm a N (Gi.map (MvPolynomial.map σ)) ∧
          IrreducibleCurveData a N ((Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction)) α' β' lam' ∧
          MvPolynomial.eval ![0, 1] (res ((Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))
            (derivative ((Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction)))) ≠ 0 ∧
          MvPolynomial.eval ![wittReduction (σ (z 0)), wittReduction (σ (z 2))]
            (res ((Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))
              (derivative ((Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction)))) ≠ 0 ∧
          wittReduction (σ (z 0)) ≠ 0 ∧ wittReduction (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho (Gi.map (MvPolynomial.map σ)) (σ m0) q) = 0

end AbcNumberFields.D
