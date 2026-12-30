import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

def exps (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def jetNorm {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def Deeper {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def Earlier {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  Deeper i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def normalJet {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def IsInverse {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, JetEq m (aeval Φ (aeval G η)) η ∧ JetEq m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure NormalForm (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  a_le : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  a_two : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  h_low : ∀ i, JetEq 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, JetEq m (taylorAt s P) (normalJet i₁ a h i)
def NormalForm.jet {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ} (N : NormalForm s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (normalJet i₁ N.a N.h i)
def Represents {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r) (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧ Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure PolyFlag (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, IsInverse m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (exps r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  step_ne : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  wt_le : ∀ μ ∈ exps r m, |wt μ| ≤ H
  shift : ∀ μ ∈ exps r m, ∀ N : ℤ, ∃ P, P ∈ relations s ∧ (aeval Φ (taylorAt s P)).coeff μ = N * step μ ∧
    (∀ ν ∈ exps r m, rank μ < rank ν → (aeval Φ (taylorAt s P)).coeff ν = 0) ∧
    PolyLe ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ exps r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def ExistsNormalForm : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, JetEq m (taylorAt s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), JetEq 2 (taylorAt s P) (X i - C a * X i₁)) →
  coverRadius F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (NormalForm s m i₁ i₂ β A)
def InverseCoordinates : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, JetEq 2 (h i) 0) → ∃ Φ, IsInverse m Φ (normalJet i₁ a h)
def CurveParameter : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : NormalForm s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, jetNorm ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧ constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.jet '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def SmallRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : NormalForm s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, Represents m i₁ i₂ N.jet Γ ∧ jetNorm ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ jetNorm ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → jetNorm ℓ (Γ i) ≤ 8 * Real.exp ℓ
def MonomialCoordinates : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r) (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → IsInverse m Φ G → Represents m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m → ¬ Deeper i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def ShiftJet : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : NormalForm s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → IsInverse m Φ (normalJet i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, JetEq m (taylorAt s P) (C γ * η)) → coverRadius F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ exps r m, ∀ M : ℤ, ∃ P, P ∈ relations s ∧
    (aeval Φ (taylorAt s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ exps r m, ν ≠ μ → ¬ Earlier i₁ i₂ ν μ → (aeval Φ (taylorAt s P)).coeff ν = 0) ∧
    JetLe ℓ m (taylorAt s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def OrderFacts : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r), (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (exps r m) ∧
    ∀ μ ∈ exps r m, ∀ ν ∈ exps r m, Earlier i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ exps r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (exps r m).card ≤ (r + 1) ^ m ∧
  ((exps r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def ExistsPolyFlag : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), IsPresentation s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (differentSize F) →
  (∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), JetEq 2 (taylorAt s P) (X i - C a * X i₁)) →
  Nonempty (PolyFlag s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + digits F))
    (m ^ 5 * differentSize F + 40 * m ^ 4 * (r + digits F) * (r + 1) ^ m))
def Polarise : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F) (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (PolyFlag s m k' ℓ H E) →
  Nonempty (JetFlag (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def ExistsPresentation : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * differentSize F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * digits F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    IsPresentation s ℓ (2 * 10 ^ 6 * digits F ^ 2 * (differentSize F + Real.log (K + 1)))

def ExistsPresentationOf : Prop := ExistsNumberSystem → CodeFrame → SystemExtend → ExistsPresentation
def KernelGeneratorsOf : Prop := NormFacts → ValueLift → KernelGenerators
def DifferentRelationOf : Prop := NormFacts → ValueLift → DifferentRelation
def LocalGeneratorsOf : Prop := MaximalGenerators → LocalGenerators
def PowerOfRelationsOf : Prop := LocalGenerators → PowerOfRelations
def SymbolLiftOf : Prop := NormFacts → ValueLift → KernelGenerators → DifferentRelation → PowerOfRelations → SymbolLift
def NearSectionOf : Prop := NormFacts → NearSection
def JetLiftOf : Prop := NormFacts → SymbolLift → NearSection → JetLift
def SmallRepresentativesOf : Prop := CurveParameter → SmallRepresentatives
def ShiftJetOf : Prop := SmallRepresentatives → MonomialCoordinates → ShiftJet
def ExistsPolyFlagOf : Prop := JetConductor → JetLift → ExistsNormalForm → InverseCoordinates → ShiftJet → OrderFacts →
  ExistsPolyFlag
def RemovalDataOf : Prop := ExistsPresentation → ValueLift → DifferentRelation → CyclicDifferential → ExistsPolyFlag →
  Polarise → ExistsRemovalData

end AbcNumberFields.DegreeFree
