import AbcConjecture.NumberFields.AlgebraAtPrime.Statement

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

def firstRelationRhs (r : ℕ) : MvPolynomial (FieldLetter r) ℤ := pw r 0 * (pw r 2 * X (FieldLetter.q 1) + X FieldLetter.be ^ r * pw r 1 * X (FieldLetter.q 2))
def secondRelationRhs (r : ℕ) : MvPolynomial (FieldLetter r) ℤ := pw r 1 * (pw r 2 * X (FieldLetter.q 0) - X FieldLetter.al ^ r * pw r 0 * X (FieldLetter.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def shearMap : O K (depOne r m) →ₐ[K] O K (depOne r m) :=
  ev (p := p) K (depOne r m) fun y => if y = FieldLetter.a0 then uni p (depOne r m) K FieldLetter.a0 + aeval (uni p (depOne r m) K) (firstRelationRhs r)
    else if y = FieldLetter.b0 then uni p (depOne r m) K FieldLetter.b0 + aeval (uni p (depOne r m) K) (secondRelationRhs r) else uni p (depOne r m) K y
def shearInv : O K (depOne r m) →ₐ[K] O K (depOne r m) :=
  ev (p := p) K (depOne r m) fun y => if y = FieldLetter.a0 then uni p (depOne r m) K FieldLetter.a0 - aeval (uni p (depOne r m) K) (firstRelationRhs r)
    else if y = FieldLetter.b0 then uni p (depOne r m) K FieldLetter.b0 - aeval (uni p (depOne r m) K) (secondRelationRhs r) else uni p (depOne r m) K y
end

def coordZero {r m : ℕ} (y : FieldLetter r) : Var (depOne r m) := ⟨(y, 0), Nat.succ_pos m⟩

def InDivSet (p r s l m : ℕ) (a : Mon (depOne r m)) : Prop :=
  1 ≤ deg p (towerIndicator {FieldLetter.a0, FieldLetter.b0}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ AbcFoundations.WittJets.PrimeClasses.ex r j →
      (AbcFoundations.WittJets.PrimeClasses.ex r j - 1) * (TT m * (l - (2 * s + 1))) * p ^ m ≤ a (coordZero (FieldLetter.u v j))

def ShearMapFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, shearInv p (AbcFoundations.JetTheory.Kb p) r m (shearMap p (AbcFoundations.JetTheory.Kb p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), shearInv p (AbcFoundations.JetTheory.Kb p) r m (X ⟨(FieldLetter.a0, j), hj⟩) = (relPointOne p _ r m 0).coeff j ∧
    shearInv p (AbcFoundations.JetTheory.Kb p) r m (X ⟨(FieldLetter.b0, j), hj⟩) = (relPointOne p _ r m 1).coeff j) ∧
  (∀ (y : FieldLetter r) (j : ℕ) (hj : j < m + 1), y ≠ FieldLetter.a0 → y ≠ FieldLetter.b0 →
    shearInv p (AbcFoundations.JetTheory.Kb p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), 0 ≤ x → Q ∈ weightedDegreeLE p (depOne r m) _ 1 x →
    shearInv p (AbcFoundations.JetTheory.Kb p) r m Q ∈ weightedDegreeLE p (depOne r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), 0 ≤ y → Q ∈ weightedDegreeLE p (depOne r m) _ 1 x →
    Q ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0, FieldLetter.b0}) y →
    shearMap p (AbcFoundations.JetTheory.Kb p) r m Q ∈ weightedDegreeLE p (depOne r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      shearMap p (AbcFoundations.JetTheory.Kb p) r m Q ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0, FieldLetter.b0}) y

def ShearSupport : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)))
  (Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ PolynomialClass p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P =
      (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt →
  ∀ a ∈ (shearMap p (AbcFoundations.JetTheory.Kb p) r m Pt).support, InDivSet p r s l m a

def KoszulMemOfShearSupport : Prop := BarRelMem → ShearMapFacts → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : O (AbcFoundations.JetTheory.Kb p) (depOne r m)),
  2 ≤ r → 2 * s + 1 ≤ l → koszulDeg r s l m ≤ k →
  Q ∈ weightedDegreeLE p (depOne r m) _ 1 (((r + 1) * (2 * TT m * (l + s)) : ℕ) : ℝ) →
  Q ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0, FieldLetter.b0}) ((2 * TT m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (shearMap p (AbcFoundations.JetTheory.Kb p) r m Q).support, InDivSet p r s l m a) →
  Q ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {barVar p _ r m FieldLetter.psi ^ (TT m * (l - (2 * s + 1)))} ⊔
    relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k) * weightedDegreeLE p (depOne r m) _ 1 (koszulDeg r s l m)

def FlatDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m)),
  2 ≤ r → 2 * s + 1 ≤ l → Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0}) ((TT m * (l + s) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.b0}) ((TT m * (l + s) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.al}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.be}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) 0 →
  Pt ∈ weightedDegreeLE p (depOne r m) _ 1 (((r + 1) * (2 * TT m * (l + s)) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0, FieldLetter.b0}) ((2 * TT m * (l + s) : ℕ) : ℝ)

def FlatQuotUnique : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (Pt Pt' : O (AbcFoundations.JetTheory.Kb p) (depOne r m)),
  (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ g * Pt = (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ g * Pt' → Pt = Pt'

theorem koszulMem_of (hR : BarRelMem) (hSh : ShearMapFacts) (hSu : ShearSupport) (hA : KoszulMemOfShearSupport) (hF : FlatDiv) (hFD : FlatDegree)
    (hU : FlatQuotUnique) : KoszulMem := by
  intro p _ r s l m k P Pt hr hl hp hk hP hE
  obtain ⟨Pt', hE', h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : Pt = Pt' := hU p r m (flatExp r s l m) Pt Pt' (hE.symm.trans hE')
  subst e
  obtain ⟨d1', d2'⟩ := hFD p r s l m Pt hr hl h1 h2 h3 h4 h5
  exact hA hR hSh p r s l m k Pt hr hl hk d1' d2' (hSu p r s l m P Pt hr hl hp hP hE)

end AbcNumberFields.A
