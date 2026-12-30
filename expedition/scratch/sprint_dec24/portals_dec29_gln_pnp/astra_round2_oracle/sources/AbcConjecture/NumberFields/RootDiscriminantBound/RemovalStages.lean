import AbcConjecture.NumberFields.RootDiscriminantBound.DerivativeRemoval

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def InDual {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def NearDual {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, InDual b g ∧ house (x - g) ≤ ε
def IsEvenFrame (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def HasDenominator (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ InDual (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def taylorAt {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def JetEq {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def JetLe {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def PolyLe {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure IsPresentation {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  system : IsNumberSystem s Λ
  house_le : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ differentSize F + Real.log (basisLoss F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ IsEvenFrame (fun i => value s (c i)) G ∧
    ∀ i, WeightLe ℓ (c i) (2 * G)
end Defs

def CodeFrame : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * digits F * finrank ℚ F * coverRadius F ≤ g →
  ∃ (s : Fin (digits F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (digits F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    IsEvenFrame (fun i => value s (c i)) ((2 * g) ^ digits F * g) ∧
    ∀ i, WeightLe (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ digits F * g))
def RandomMultiplier : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  IsEvenFrame b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * differentSize F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, InDual b g → NearDual b ((s : F) * g) ε → HasDenominator g (Real.exp (7 * D)) ε D
def CommonDenominator : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * differentSize F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    HasDenominator (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, NearDual (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def FiniteDigits : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * digits F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ coverRadius F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ digits F * (Real.exp A + 2)
def InfiniteDigits : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → IsEvenFrame b G → a ≠ 0 → house (a : F) ≤ Real.exp A → differentSize F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (digits F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (digits F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, value t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * digits F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * digits F * A) * (1 + house ((a * x : 𝓞 F) : F))
def KernelCovering : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def NumberSystemOf : Prop := CodeFrame → RandomMultiplier → CommonDenominator → FiniteDigits → InfiniteDigits →
  KernelCovering → ExistsNumberSystem

def relations {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def NormFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, PolyLe ℓ k P B → JetLe ℓ m (taylorAt s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', PolyLe (r := r) ℓ k P B → PolyLe ℓ k' P' B' → PolyLe ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, WeightLe ℓ c B → ∃ P, PolyLe ℓ 1 P B ∧ aeval s P = value s c
def SystemExtend : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), IsNumberSystem s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → IsNumberSystem s' (10 * Λ + 5)
def ValueLift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), IsPresentation s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value s c = x ∧ WeightLe ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def KernelGenerators : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  IsPresentation s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = relations s ∧
    ∀ j, PolyLe ℓ 2 (κ j) (Real.exp (8 * Λ))
def DifferentRelation : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  IsPresentation s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ PolyLe ℓ 4 P (Real.exp (40 * Λ))
def JetConductor : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (value s) → (∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, JetEq m (taylorAt s P) (C (δ ^ m ^ 3) * η)
def MaximalGenerators : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def LocalGenerators : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value s) → M.IsMaximal → relations s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ relations s) ∧ ∃ t ∉ M, ∀ P ∈ relations s, t * P ∈ Ideal.span (Set.range f)
def PowerOfRelations : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value s) → (∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, JetEq a (taylorAt s P) 0 → P ∈ relations s ^ a
def SymbolLift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  1 ≤ B → ∀ P, JetEq a (taylorAt s P) 0 → JetLe ℓ (a + 1) (taylorAt s P) B →
    ∃ P', JetEq (a + 1) (taylorAt s P') (taylorAt s P) ∧ PolyLe ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def NearSection : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ η, JetLe ℓ m η B → ∃ P, JetLe ℓ m (η - taylorAt s P) (Real.exp (10 * m * Λ)) ∧
    PolyLe ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + digits F)) * B + Real.exp (3 * m * Λ))
def JetLift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ P, JetLe ℓ m (taylorAt s P) B → ∃ P', JetEq m (taylorAt s P') (taylorAt s P) ∧
    PolyLe ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + digits F)) * B + Real.exp (200 * m ^ 3 * Λ))
def CyclicDifferential : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ coverRadius F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value s) → (∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), JetEq 2 (taylorAt s P) (X i - C a * X i₁)

end AbcNumberFields.DegreeFree
