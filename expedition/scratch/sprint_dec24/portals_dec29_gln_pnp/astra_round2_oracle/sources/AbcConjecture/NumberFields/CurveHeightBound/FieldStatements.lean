import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

def dataHt {F : Type} [Field F] [NumberField F] (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : ℝ :=
  1 + hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam + Real.log |(discr F : ℝ)|

abbrev toFieldPoly {F : Type} [Field F] [NumberField F] (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BinaryFormRing F)[X] :=
  Gi.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev reduceAt {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p))
    (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BinaryFormRing (Kb p))[X] :=
  (Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction)

def IntegralModel (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ dataHt G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ dataHt G α β lam ∧
    (AbcVojtaHyperbolicity.ht t ≤ c1 a N d * dataHt G α β lam ∨
     ∃ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      IsMonicWeightedForm a N Gi ∧ Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam ∧
      (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam ∧
      (∀ i, (rho Gi m0 i).totalDegree ≤ kD a N d ∧
        (∀ m, Real.log (max 1 (house (((rho Gi m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam) ∧
        MvPolynomial.eval z (rho Gi m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam)) ∧
      (d : ℝ) * (AbcVojtaHyperbolicity.ht t - c1 a N d * dataHt G α β lam) ≤ lp (Algebra.norm ℤ (z 0)) ∧
      lp (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0)

def RankReduction : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ lp E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def DataReduction (c3 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    IsMonicWeightedForm a N Gi → Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ lp E ≤ c3 a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ E → kD a N d < p →
        IrreducibleCurveData a N (reduceAt σ Gi) (wittReduction (σ α₁)) (wittReduction (σ β₁)) (lam₁.map (wittReduction.comp σ))

def PointReduction (c5 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    IsMonicWeightedForm a N Gi → (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (rho Gi m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ lp E ≤ lp E₃ + c5 a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ E →
        IsMonicWeightedForm a N (Gi.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (res (reduceAt σ Gi) (derivative (reduceAt σ Gi))) ≠ 0 ∧
        MvPolynomial.eval ![wittReduction (σ (z 0)), wittReduction (σ (z 2))] (res (reduceAt σ Gi) (derivative (reduceAt σ Gi))) ≠ 0 ∧
        wittReduction (σ (z 0)) ≠ 0 ∧ wittReduction (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho (Gi.map (MvPolynomial.map σ)) (σ m0) q) = 0


def resultantOverRing {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def ResMap : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (resultantOverRing G H) = resultantOverRing (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def ResSz (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → IsMonicWeightedForm a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((resultantOverRing G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def dT {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def dZero {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * dT u - dT G * derivative u

def KernelCharZero : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * dZero G u - u * dZero G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def IrrReduction (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    IsMonicWeightedForm a N Gi → Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ lp E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ E → kD a N d < p →
        Irreducible (reduceAt σ Gi)

def GcdReduction (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    IsMonicWeightedForm a N Gi → Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ lp E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ E → kD a N d < p →
        ∀ h : BinaryFormRing (Kb p), h ∣ res (reduceAt σ Gi) (derivative (reduceAt σ Gi)) →
          h ∣ res (reduceAt σ Gi) (fD (reduceAt σ Gi) (wittReduction (σ α₁)) (wittReduction (σ β₁)) (lam₁.map (wittReduction.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def ModelStage (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcVojtaHyperbolicity.ht t ≤ cm a N d * dataHt G α β lam ∨
    ∃ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      IsMonicWeightedForm a N Gi ∧ Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * dataHt G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * dataHt G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * dataHt G α β lam ∧
      (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ cm a N d * dataHt G α β lam) ∧
      MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 ∧
      (toFieldPoly Gi).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      AbcVojtaHyperbolicity.ht t ≤ AbcVojtaHyperbolicity.ht t' + cm a N d * dataHt G α β lam ∧
      AbcVojtaHyperbolicity.ht t' ≤ AbcVojtaHyperbolicity.ht t + cm a N d * dataHt G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def PointStage (cq : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → IsMonicWeightedForm a N Gi →
    (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (toFieldPoly Gi).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (rho Gi m0 i).totalDegree ≤ kD a N d ∧
        (∀ m, Real.log (max 1 (house (((rho Gi m0 i).coeff m : 𝓞 F) : F))) ≤
          cq a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (rho Gi m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ cq a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (AbcVojtaHyperbolicity.ht t' + cq a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (AbcVojtaHyperbolicity.ht t' - cq a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ lp (Algebra.norm ℤ (z 0)) ∧
      lp (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcVojtaHyperbolicity.ht t' + cq a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0

def fieldConst (c1 c3 c5 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (c3 a N d + c5 a N d + 1) * (4 * n0 a N + 4)

def HeightNumbers (c1 c3 c5 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (c3 a N d : ℝ) * (1 + c1 a N d * X) + c5 a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * n0 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / kD a N d ≤
      (n0 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ kD a N d * ((10 * max a d : ℕ) * h)


theorem fieldD_of {cm cq cr cg ci c1 c3 c5 : ℕ → ℕ → ℕ → ℕ} (hm : ModelStage cm) (hq : PointStage cq) (hr : ResMap)
    (hs : ResSz cr)
    (h1' : ModelStage cm → PointStage cq → IntegralModel c1) (h2 : RankReduction) (hk : KernelCharZero)
    (hg : RankReduction → ResMap → ResSz cr → GcdReduction cg) (hw : WeightOfFactor)
    (hi : RankReduction → ResMap → ResSz cr → KernelCharZero → WeightOfFactor → IrrReduction ci)
    (h3' : GcdReduction cg → IrrReduction ci → DataReduction c3) (h4 : HeightNumbers c1 c3 c5)
    (h5' : ResMap → ResSz cr → PointReduction c5) :
    FieldD (fieldConst c1 c3 c5) := by
  have h1 := h1' hm hq
  have h3 := h3' (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h5' hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst norms_le_uniformBound
  obtain ⟨hd1, hX1, hXD, hsm⟩ := h1 a N d F hd G α β lam hD s t hst
  have hbig' : ((fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * dataHt G α β lam < AbcVojtaHyperbolicity.ht t := norms_le_uniformBound
  have hcN : c1 a N d ≤ fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) := by
    unfold fieldConst
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((c3 a N d + c5 a N d + 1) * (4 * n0 a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * dataHt G α β lam ≤ ((fieldConst c1 c3 c5 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * dataHt G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcN) (by linarith)
  rcases hsm with hsmall | ⟨Gi, α₁, β₁, lam₁, m0, z, hFR, hDat, hcG, hcα, hcβ, hcl, hcm, hrho, hz, hlo, hup, hm0, hz0,
    h01, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * dataHt G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam := by linarith
  obtain ⟨E₃, hE3, hlE3, hE3p⟩ := h3 a N d F hd Gi α₁ β₁ lam₁ _ hΛ hFR hDat h01 hcG hcα hcβ hcl
  have hz0' : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam := by
    simpa [wt] using hz 0
  have hz2' : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, hE0, hE3E, hlE, hEp⟩ := h5 a N d F hd Gi m0 z E₃ _ _ hΛ hL hE3 hFR hcG hcm hz0' hz2' hm0 hz0 h01 hxz
    (fun q => (hrho q).2.2)
  obtain ⟨hJpos, hJ0, hQX, hQc, hτ0, hτJ, hτ5, hτa, hlx, hmar, hlE'⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 hd1 (dataHt G α β lam) (AbcVojtaHyperbolicity.ht t) (lp (Algebra.norm ℤ (z 0))) (lp E) hX1 hbig' hlo hup
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcVojtaHyperbolicity.ht t = J at *
  generalize (AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam) / J = τ at *
  refine ⟨J, Gi, m0, z, τ, E, hJ0, ?_, hτ0, ?_, ?_, hlx, hmar, hE0, hlE', ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) hQX
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * hτJ
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hrho i).1, fun m => ?_, (hrho i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hrho i).2.1 m) (Nat.cast_nonneg Q)) hQc
  · intro p _ σ hpM hkp
    obtain ⟨hFRm, h01', hxz', hx', hm', hrel'⟩ := hEp p σ hpM
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => hpM (dvd_trans h hE3E)
    exact ⟨_, _, _, hFRm, hE3p p σ hp3 hkp, h01', hxz', hx', hm', hrel'⟩

end AbcNumberFields.D
