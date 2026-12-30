import AbcConjecture.NumberFields.AlgebraAtPrime.Defs

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

def SizeBounds : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < kA d r s l m κ ∧ κ < kA d r s l m κ ∧ koszulDeg r s l m ≤ kA d r s l m κ

def BarRelMem : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  bar p (depOne r m) (AbcFoundations.JetTheory.Kb p) (map (Int.castRingHom _) (rel r j)) ∈ relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k

def CopyMapFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k).map (copyMap p (AbcFoundations.JetTheory.Kb p) d r m i).toLinearMap ≤
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k ∧
    (∀ f : MvPolynomial (FieldLetter r) (AbcFoundations.JetTheory.Kb p), copyMap p _ d r m i (bar p (depOne r m) _ f) =
      bar p (depEmb d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : FieldLetter r → ℝ) (x : ℝ) (Q : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), Q ∈ weightedDegreeLE p (depOne r m) _ τ x →
      copyMap p _ d r m i Q ∈ weightedDegreeLE p (depEmb d r m) _ (fun y => τ y.1) x

def FlatDiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ PolynomialClass p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m),
    ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P =
      (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.a0}) ((TT m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.b0}) ((TT m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.al}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator {FieldLetter.be}) ((TT m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ weightedDegreeLE p (depOne r m) _ (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) 0

def KoszulMem : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)))
  (Pt : O (AbcFoundations.JetTheory.Kb p) (depOne r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → koszulDeg r s l m ≤ k →
  P ∈ PolynomialClass p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p (AbcFoundations.JetTheory.Kb p) r m) P =
      (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt →
  Pt ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {barVar p _ r m FieldLetter.psi ^ (TT m * (l - (2 * s + 1)))} ⊔
    relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k) * weightedDegreeLE p (depOne r m) _ 1 (koszulDeg r s l m)

def FirstStage : Prop := SizeBounds → BarRelMem → CopyMapFacts → FlatDiv → KoszulMem →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → kA d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (AbcFoundations.JetTheory.Kb p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  bar p _ (AbcFoundations.JetTheory.Kb p) h ∈ PolyClassMulDegLe p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : FieldLetter r → ℝ, (∀ x, 0 ≤ τ x) →
  bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ 0) ∈
    (conjugateCoordStage p (AbcFoundations.JetTheory.Kb p) d r m k τ (gam d r s l m κ τ) (gg d s l m κ) 1 ⊔
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k) * weightedDegreeLE p (depEmb d r m) _ 1 ((kA d r s l m κ / 2 : ℕ) : ℝ)

def LevelZeroForms : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (FieldLetter r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (FieldLetter.c, i) ^ δ * X (FieldLetter.m, i) ^ G =
      binFormAt K d r h i * Q₁ + X (FieldLetter.c, i) ^ G * Q₂ + relAt K d r 4 i * Q₃ + relAt K d r 5 i * Q₄

def StageStep : Prop := BarRelMem → CopyMapFacts → LevelZeroForms →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → kA d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (AbcFoundations.JetTheory.Kb p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ (j + 1)) ∈
    (Submodule.span (AbcFoundations.JetTheory.Kb p) {(∏ i, bar p (depEmb d r m) _ (X (FieldLetter.c, i))) ^ GG d κ (j + 1)} ⊔
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k ⊔
      Submodule.span (AbcFoundations.JetTheory.Kb p) {bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ j)}) *
    weightedDegreeLE p (depEmb d r m) _ 1 ((kA d r s l m κ / 2 : ℕ) : ℝ)

def StageFormDeg : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (AbcFoundations.JetTheory.Kb p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : FieldLetter r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ j) ∈ weightedDegreeLE p (depEmb d r m) _ 1 (kA d r s l m κ : ℝ) ∧
  bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ j) ∈
    weightedDegreeLE p (depEmb d r m) _ (fun x => τ x.1) (gam d r s l m κ τ j)

def StageChain : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k kk : ℕ) (τ : FieldLetter r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → O (AbcFoundations.JetTheory.Kb p) (depEmb d r m)), 1 ≤ d → 2 * kk ≤ k →
  F 0 ∈ (conjugateCoordStage p (AbcFoundations.JetTheory.Kb p) d r m k τ γ g 1 ⊔ relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k) *
    weightedDegreeLE p (depEmb d r m) _ 1 (kk : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {(∏ i, bar p (depEmb d r m) _ (X (FieldLetter.c, i))) ^ g (j + 1)} ⊔
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k ⊔ Submodule.span (AbcFoundations.JetTheory.Kb p) {F j}) * weightedDegreeLE p (depEmb d r m) _ 1 (kk : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ weightedDegreeLE p (depEmb d r m) _ 1 (k : ℝ) ∧ F j ∈ weightedDegreeLE p (depEmb d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ conjugateCoordStage p (AbcFoundations.JetTheory.Kb p) d r m k τ γ g (d + 1)

def StageFormLast : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  stageForm K d r h κ δ d = ∏ i, X (FieldLetter.c, i) ^ monoExpC d κ δ i * X (FieldLetter.m, i) ^ monoExpM d κ i

end AbcNumberFields.A
