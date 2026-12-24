/- Reading edition
States lemmas on null-space levels, Frobenius lifts, small integer shifts, homogenization,
common denominators and prime valuation sums, then combines them to produce nonzero
homogeneous integer relations of controlled height.
-/

module
public import P.Arithmetic.Q.QuantitativeWittRelationInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget

def TaylorSpanEstimate : Prop := QuantitativeInputs → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : UniformCoordPolynomial K n (α ⊕ β))
  (I : WittMultiIndex fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ weightAtMost p _ K 1 b →
  denominatorFrobeniusPower p K n den ^ e * A - C * Y ∈ squareThickening p K n (θ + 1 : ℕ) b (rel p K n den num) * weightAtMost p _ K 1 b → indexWeight p 1 I ≤ θ →
  denominatorFrobeniusPower p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ relationSpace p K n b (rel p K n den num)) *
      weightAtMost p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def slot_optional_label_card_le {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def WittFamilyDegreeEstimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : CoordinateFamily p κ (UniformCoordPolynomial K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : UniformCoordPolynomial K n ι) (u : φ → UniformCoordPolynomial K n ι) (𝒳 : Submodule K (UniformCoordPolynomial K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ relationSpace p K n k r * weightAtMost p _ K 1 k → a ∈ weightAtMost p _ K 1 1 → g ∈ weightAtMost p _ K 1 k → t ∈ weightAtMost p _ K 1 1 →
  w ∈ weightAtMost p _ K 1 1 → h ∈ weightAtMost p _ K 1 k → ℓ ∈ weightAtMost p _ K 1 1 → ℓ ∈ weightAtMost p _ K τ (γ 2) → 𝒳 ≤ weightAtMost p _ K 1 k → 𝒳 ≤ weightAtMost p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weightAtMost p _ K 1 k, X - u f * B ∈ weightAtMost p _ K 1 k ∧ X - u f * B ∈ weightAtMost p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ relationSpace p K n k r * weightAtMost p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ relationSpace p K n k r) * weightAtMost p _ K 1 k → ℓ - (t * h + v * w) ∈ relationSpace p K n k r →
  ℓ ∈ null p K n k' r τ γ (slot_optional_label_card_le v u) 3
def FrobeniusLiftProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, wittFrobeniusSubstitution p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (wittVariables p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : CoordinateFamily p κ (UniformCoordPolynomial K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ relationSpace p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    wittFrobeniusSubstitution p (fun _ : ι => n) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (integerWittPoint p K z) (wittFrobeniusSubstitution p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def PowerShiftStatement : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ integerLogHeight (1 + a * d ^ E) ∧ integerLogHeight (1 + a * d ^ E) ≤ X + E * integerLogHeight d + 2 ∧ integerLogHeight a ≤ X + 1
def HeightEvalBound : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, integerLogHeight (F.coeff a) ≤ A) → (∀ l, integerLogHeight (z l) ≤ B) → integerLogHeight (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev DegreeExponent2 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def SmallDeterminantLatticeExists : Prop := IntegerBoxStatement → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (DegreeExponent2 σ κ))
  (_ : DecidableEq (DegreeExponent2 σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, integerLogHeight (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ integerLogHeight v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ SmallHeight κ m J H ∧ eval x H = 0) →
    ∃ (t : DegreeExponent2 σ κ → ℤ) (w y : DegreeExponent2 σ κ → DegreeExponent2 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ integerLogHeight (Matrix.of y).det ≤ C * integerLogHeight v ∧
      ∀ b i, integerLogHeight (y b i) ≤ integerLogHeight v - J / (4 * m) ∧ integerLogHeight (t b) ≤ integerLogHeight v ∧ integerLogHeight (w b i) ≤ integerLogHeight v
def HasSmallVanishingForm (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → SmallHeight k Q J den → (∀ l, SmallHeight k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, integerLogHeight (z (.inl (u f))) / J → M ≠ 0 → integerLogHeight M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) τ γ,
      WittPolynomialConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ SmallHeight κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def WittSubspaceExistence (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : UniformCoordPolynomial K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    denominatorFrobeniusPower p K n (β := β) den ≠ 0 → WittPolynomialConditions p K n den num e u k P → ∃ 𝒳, WittSubspaceConditions p K n den num e u a t κ E k' P 𝒳

def SmallDeterminantLatticeAt (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (DegreeExponent2 σ κ)] [DecidableEq (DegreeExponent2 σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, integerLogHeight (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ integerLogHeight v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ SmallHeight κ m J H ∧ eval x H = 0) →
    ∃ (t : DegreeExponent2 σ κ → ℤ) (w y : DegreeExponent2 σ κ → DegreeExponent2 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ integerLogHeight (Matrix.of y).det ≤ C * integerLogHeight v ∧
      ∀ b i, integerLogHeight (y b i) ≤ integerLogHeight v - J / (4 * m) ∧ integerLogHeight (t b) ≤ integerLogHeight v ∧ integerLogHeight (w b i) ≤ integerLogHeight v

abbrev ExtendedVariable2 (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ DegreeExponent2 σ κ ⊕ DegreeExponent2 σ κ × DegreeExponent2 σ κ ⊕ DegreeExponent2 σ κ × DegreeExponent2 σ κ)
abbrev RelationIndex5 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ DegreeExponent2 σ κ × DegreeExponent2 σ κ)
def refactorParamBound (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def IntegerRelationAssembly : Prop := QuantitativeInputs → WittFamilyDegreeEstimate → FrobeniusLiftProperties → PowerShiftStatement → HeightEvalBound →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ tolerance3 baseBound7 innerBound2 : ℕ)
    [Fintype (DegreeExponent2 σ κ)] [DecidableEq (DegreeExponent2 σ κ)], 0 < n → 0 < k → 0 < m →
    WittSubspaceExistence (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → SmallDeterminantLatticeAt σ κ m k J₁ C₁ →
    RescaledPrimeSelectionBound (ExtendedVariable2 α β σ κ) (RelationIndex5 β σ κ) (Option φ) n 3 tolerance3 baseBound7 innerBound2 → refactorParamBound k κ E k' m C₁ (k * (k * t + 1)) ≤ tolerance3 →
    HasSmallVanishingForm α β σ φ n k κ m (baseBound7 + J₁ + k * Fintype.card α + 4 * innerBound2 + 1) (2 * innerBound2 + 1)

def IntegerStageFromLemmas : Prop := WittFamilyDegreeEstimate → FrobeniusLiftProperties → PowerShiftStatement → HeightEvalBound → SmallDeterminantLatticeExists → integerVanishingFromWittInputs

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def HomogenizationProperties : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → SmallHeight k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → IsTranslationBound k m J t
def PolynomialBoundRenameMonomial : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → SmallHeight k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  SmallHeight k' Q J (rename e F * monomial a 1) ∧ SmallHeight k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def CommonDenominatorBound : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ integerLogHeight N ≤ Fintype.card ι * B ∧ (∀ l, integerLogHeight (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def ScaledLevelEstimates : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      integerLogHeight (u f) ≤ integerLogHeight (a f) ∧ integerLogHeight (A f) ≤ integerLogHeight (a f) ∧ integerLogHeight (B f) ≤ integerLogHeight b ∧ integerLogHeight (lam f) ≤ integerLogHeight (a f) ∧ integerLogHeight (mu f) ≤ integerLogHeight b + integerLogHeight (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, integerLogHeight (u f)
def PrimeValuationSumScaling : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev GridBoundary (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev DependsOnAtMost (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def gridBoundaryMonomial (σ ν : Type) (T : Finset φ) : MvPolynomial (GridBoundary σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def boundaryIndexVar (σ : Type) (f : Option φ) : MvPolynomial (GridBoundary σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def gadgetDenominator : MvPolynomial (GridBoundary σ ν φ) ℤ := rename .inl (hom k D) * (boundaryIndexVar bi σ none * gridBoundaryMonomial σ ν Finset.univ)
def gadgetRelation : DependsOnAtMost ζ φ → MvPolynomial (GridBoundary σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * boundaryIndexVar bi σ none * gridBoundaryMonomial σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (gridBoundaryMonomial σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * boundaryIndexVar bi σ (some f) * X (.inr (.inl none)) ^ a
      else boundaryIndexVar bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def GadgetPolynomialExists : Prop := QuantitativeInputs → HomogenizationProperties → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n σ)
    (R : Option φ → UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weightAtMost p _ _ 1 k → (∀ f, R f ∈ weightAtMost p _ _ 1 k ∧ wittCertificateIdentity p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, WittPolynomialConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p (gadgetDenominator k D bi)) (fun l => up p (gadgetRelation k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weightAtMost p _ _ τ (t₀ * (n * k : ℕ))
def GadgetPolynomialAt (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n σ)
    (R : Option φ → UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weightAtMost p _ _ 1 k → (∀ f, R f ∈ weightAtMost p _ _ 1 k ∧ wittCertificateIdentity p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, WittPolynomialConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p (gadgetDenominator k D bi)) (fun l => up p (gadgetRelation k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weightAtMost p _ _ τ (t₀ * (n * k : ℕ))

def gadgetDegreeBound (n k k' leftDegree2 rightDegree2 coeffDegree2 extraDegree : ℕ) : ℕ :=
  8 * (n * k + 2) * (coeffDegree2 + 1) * (leftDegree2 + rightDegree2 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * extraDegree + n * k + 3

def GadgetReductionAssembly : Prop := HomogenizationProperties → PolynomialBoundRenameMonomial → CommonDenominatorBound → ScaledLevelEstimates → PrimeValuationSumScaling → HeightEvalBound →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' hkMAux κ m kBound outputBound : ℕ),
    0 < n → 0 < k → GadgetPolynomialAt σ ν ζ φ n k k' →
    HasSmallVanishingForm (GridBoundary σ ν φ) (DependsOnAtMost ζ φ) (Option σ) φ n hkMAux κ m kBound outputBound →
    gadgetDegreeBound n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ hkMAux →
    rationalPointCriterion σ ν ζ φ n k κ m (kBound + hkMAux * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * outputBound + 1)
      (3 * outputBound + 2 * n * k ^ 2 + 1)

def GadgetStageFromLemmas : Prop := GadgetReductionAssembly → HomogenizationProperties → PolynomialBoundRenameMonomial → CommonDenominatorBound → ScaledLevelEstimates → PrimeValuationSumScaling → HeightEvalBound → GadgetPolynomialExists → rationalBoundFromIntegerVanishing

end ArithmeticCore.UniformSelection.HasSmallRelation3
