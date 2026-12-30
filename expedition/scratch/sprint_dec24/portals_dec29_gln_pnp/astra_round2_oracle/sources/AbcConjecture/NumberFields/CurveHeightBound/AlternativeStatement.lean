import AbcConjecture.NumberFields.CurveHeightBound.Assembly

namespace AbcNumberFields.HypD
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure Form (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def res (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def dv (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def fD (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * dv 0 G + C (MvPolynomial.C β) * dv 1 G + C lm * derivative G
structure Data (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : Form a N G
  lam : lm.IsHomogeneous (a - 1)
  irr : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ res G (derivative G) → h ∣ res G (fD G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def hP (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcVojtaHyperbolicity.ht (P.coeff m)
noncomputable def hG (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, hP (G.coeff i)
end
def CurveAt (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), Data a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcVojtaHyperbolicity.ht t ≤ A * (1 + hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lm + Real.log |(discr F : ℝ)|)
def CurveUnif : Prop := ∀ a N d : ℕ, ∃ A : ℝ, CurveAt a N d A
def CurveEff : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, CurveAt a N d (A (a, N, d))

theorem curveAt_of {a N d : ℕ} {A : ℝ} (h : AbcNumberFields.D.CurveAt a N d A) : CurveAt a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.irr, hD.R⟩ s t hst

theorem curveUnif_of (h : AbcNumberFields.D.CurveBound) : CurveUnif := fun a N d => (h a N d).imp fun _ => curveAt_of

theorem curveEff_of (h : AbcNumberFields.D.CurveBoundEff) : CurveEff := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => curveAt_of (hc a N d)⟩

end AbcNumberFields.HypD
