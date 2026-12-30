import ZilberPink.Siegel.AuxiliaryFunction.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open MvPolynomial

def SmallMonic {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (X : ℕ) : Prop :=
  p.Monic ∧ p.natDegree ≤ X ∧ ∀ k, PS (p.coeff k) X (2 ^ X)

def P1 : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), PS f D B →
  f.totalDegree ≤ D ∧ ∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B
def P2 : Prop := ∀ (σ : Type) [Fintype σ] (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), f.totalDegree ≤ D →
  (∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B) → PS f D (((D : ℝ) + 1) ^ Fintype.card σ * B)
def P3 : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) (i : σ),
  (PS f D B → PS (pderiv i f) D (2 ^ D * B)) ∧ (∀ m : ℕ, PS (X i ^ m * f) D B → PS f D B) ∧
  (f ≠ 0 → ∃ (a : ℕ) (J : MvPolynomial σ ℤ), f = X i ^ a * J ∧ ¬ X i ∣ J)
def SiegelLemmaRows : Prop := ∀ (ρ μ : Type) [Fintype μ] (A : ρ → μ → ℤ) (B : ℕ), 1 ≤ B → (∀ i k, |A i k| ≤ B) →
  (∃ x : μ → ℚ, x ≠ 0 ∧ ∀ i, ∑ k, (A i k : ℚ) * x k = 0) →
  ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ i, ∑ k, A i k * x k = 0) ∧ ∀ k, |x k| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ)
def InversionAlgebraicIndependent : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] (y : σ → L), AlgebraicIndependent ℚ y →
  AlgebraicIndependent ℚ (fun i => (y i)⁻¹) ∧ ∀ (G : MvPolynomial σ ℚ) (D : ℕ), (∀ i, G.degreeOf i ≤ D) ↔
    ∃ G' : MvPolynomial σ ℚ, aeval y G * (∏ i, (y i)⁻¹) ^ D = aeval (fun i => (y i)⁻¹) G'
def ShearLeadingCoefficient : Prop := ∀ (σ : Type) [Fintype σ] (P : MvPolynomial σ ℤ), P ≠ 0 → ∃ (c : σ → ℕ) (N : ℤ), N ≠ 0 ∧
  (∀ i, 1 ≤ c i ∧ c i ≤ P.totalDegree + 1) ∧
  let Q : Polynomial (MvPolynomial σ ℤ) :=
    aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) P
  Q.natDegree = P.totalDegree ∧ Q.coeff P.totalDegree = C N ∧
  ∀ (D : ℕ) (B : ℝ), PS P D B → ∀ k, PS (Q.coeff k) D (((D : ℝ) + 2) ^ D * B)

def IntegralHomExtension₂ : Prop := ∀ (A B F : Type) [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] (j : A →+* B) (φ : A →+* F),
  j.IsIntegral → RingHom.ker j ≤ RingHom.ker φ → ∃ ψ : B →+* F, ψ.comp j = φ
def H0 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
  (∀ t : σ → F, ∃ φ : IntegralClosureRat T →+* F, ∀ i, val φ (T i) = t i) ∧
  ∀ (φ : IntegralClosureRat T →+* F) (p : Polynomial L) (x : F), p.Monic → (∀ k, p.coeff k ∈ IntegralClosureRat T) →
    ∑ k ∈ Finset.range (p.natDegree + 1), val φ (p.coeff k) * x ^ k = 0 →
    ∃ a ∈ IntegralClosureRat T, p.eval a = 0 ∧ val φ a = x
def H3 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ a ∈ AZ T, ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧ p.natDegree = deg T a ∧
    p.map (intPolyEval T) = (minpoly (K0 T) a).map (algebraMap (K0 T) L) ∧
    ∀ (D : ℕ) (B : ℝ), 1 ≤ B → HasPolyHouseBound T a D B → ∀ k, PS (p.coeff k) ((deg T a - k) * D) ((2 * B) ^ deg T a)
def H4 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (a ∈ K0 T → HasPolyHouseBound T a D B → ∃ f : MvPolynomial σ ℤ, aeval T f = a ∧ PS f D B) ∧
  (∀ p : Polynomial L, p.Monic → p.eval a = 0 → (∀ k < p.natDegree, HasPolyHouseBound T (p.coeff k) ((p.natDegree - k) * D) B) →
    HasPolyHouseBound T a D (p.natDegree * B)) ∧
  ∀ (i : σ) (m : ℕ), a ∈ AZ T → HasPolyHouseBound T (T i ^ m * a) D B → HasPolyHouseBound T a D (deg T a * (2 * B) ^ deg T a)
def H6 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (a : L) (D : ℕ) (B : ℝ), 1 ≤ B →
  (HasPolyHouseBound T a D B → ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (T i) ≤ γ) →
    O.valuation a ≤ γ ^ D) ∧
  ∀ (F k : Type) [Field F] [Field k] (φ : IntegralClosureRat T →+* F) (e : k →+* F) (t : σ → k) (x : k),
    (∀ i, e (t i) = val φ (T i)) → e x = val φ a →
    (∀ ν : AbsoluteValue k ℝ, IsNonarchimedean ν →
      (a ∈ AZ T → (∀ i, ν (t i) ≤ 1) → ν x ≤ 1) ∧
      (HasPolyHouseBound T a D B → ∀ ρ : ℝ, 1 ≤ ρ → (∀ i, ν (t i) ≤ ρ) → ν x ≤ ρ ^ D)) ∧
    (HasPolyHouseBound T a D B → ∀ (ψ : k →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖ψ (t i)‖ ≤ ρ) → ‖ψ x‖ ≤ B * ρ ^ D)
def MinpolyConstantTermBound : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (F : Type) [Field F] (ev : IntegralClosureRat T →+* F) (a : L) (D Y n Z : ℕ), Indep (fun j => val ev (T j)) Z →
    HasPolyHouseBound T a D (2 ^ Y) → deg T a ≤ n → n * D ≤ Z → n * (Y + 1) ≤ Z → val ev a = 0 → a = 0
def SmallPrimitiveElement₂ : Prop := ∀ (K L κ : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [Fintype κ] (x : κ → L), ∃ c : κ → ℕ,
  (∀ i, c i ≤ Module.finrank K (IntermediateField.adjoin K (Set.range x)) ^ 2) ∧
  IntermediateField.adjoin K {∑ i, (c i : L) * x i} = IntermediateField.adjoin K (Set.range x)
def DiscriminantAsResultant : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (u : L) (D : ℕ) (B : ℝ), 1 ≤ B → HasPolyHouseBound T u D B → HasPolyHouseBound T (dif T u) (deg T u * D) ((2 * B) ^ deg T u) ∧
  ∃ Δ : MvPolynomial σ ℤ, Δ ≠ 0 ∧ PS Δ (deg T u ^ 2 * D) ((2 * B) ^ deg T u ^ 2) ∧
    (∃ b, HasPolyHouseBound T b (deg T u ^ 2 * D) ((2 * B) ^ deg T u ^ 2) ∧ dif T u * b = aeval T Δ) ∧
    ∀ p : Polynomial (MvPolynomial σ ℤ), p.map (intPolyEval T) = (minpoly (K0 T) u).map (algebraMap (K0 T) L) →
      ∃ a b : Polynomial (MvPolynomial σ ℤ), a * p + b * Polynomial.derivative p = Polynomial.C Δ
def MinpolyConstantTermBoundDomain : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ κ R F : Type) [Fintype σ] [Fintype κ] [CommRing R] [IsDomain R] [Field F]
  [CharZero F] [IsAlgClosed F] (T : σ → R) (x : κ → R) (p : κ → Polynomial (MvPolynomial σ ℤ)) (ev : R →+* F)
  (f : MvPolynomial (σ ⊕ κ) ℤ) (X Z : ℕ), Fintype.card κ ≤ m → 2 ≤ X → X ^ c ≤ Z → Indep (fun i => ev (T i)) Z →
  AlgebraicIndependent ℤ T → (∀ j, SmallMonic (p j) X ∧
    (p j).eval₂ (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom (x j) = 0) → PS f X (2 ^ X) →
  ev (aeval (Sum.elim T x) f) = 0 → aeval (Sum.elim T x) f = 0

def ScaleShearInduction : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : IntegralClosureRat T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ Model S X (X ^ C) T ξ ev N
def ScaleBaseChange : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : IntegralClosureRat T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ Model S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, PS Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def SmallFormAtPoint : Prop := ∀ m C : ℕ, ∃ C' : ℕ, ∀ (κ F : Type) [Fintype κ] [Field F] [CharZero F] [IsAlgClosed F] (S : κ → F)
  (i₀ : κ) (P : ℕ), Fintype.card κ ≤ m → S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial κ ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n Y N a : ℕ) (G : Fin (n + 1) → MvPolynomial κ ℤ) (Q : MvPolynomial κ ℤ)
    (p : κ → Polynomial (MvPolynomial (Fin (n + 1)) ℤ)) (J : MvPolynomial (Fin (n + 1)) ℤ),
    n < m ∧ P ≤ Y ∧ Y ≤ P ^ C' ∧ 0 < N ∧ N ≤ 2 ^ Y ∧ (∀ j, PS (G j) Y (2 ^ Y)) ∧ PS Q Y (2 ^ Y) ∧
    Indep (fun j => aeval S (G j)) (Y ^ C) ∧ aeval S (G 0) = S i₀ * aeval S Q ∧
    ¬ X 0 ∣ J ∧ PS J Y (2 ^ Y) ∧ a ≤ Y ∧
    ∀ j, SmallMonic (p j) Y ∧ (p j).eval₂ (intPolyEval fun i => aeval S (G i)) (N * S j) = 0 ∧
      ∃ A B : Polynomial (MvPolynomial (Fin (n + 1)) ℤ),
        A * p j + B * Polynomial.derivative (p j) = Polynomial.C (X 0 ^ a * J)

def DerivationExtensionExists : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ w : σ → L, ∃ δ : Derivation ℤ L L, ∀ i, δ (T i) = w i
def DerivationSizeBound : Prop := ∃ c : ℕ, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → HasPolyHouseBound T u X (2 ^ X) → deg T u ≤ X →
    PS q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    HasPolyHouseBound T (dif T u ^ (2 * Λ.card) * DD δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)

def ValuationOverPrime : Prop := ∀ (R L : Type) [CommRing R] [Field L] (j : R →+* L) (π : R), Function.Injective j → Prime π →
  ∃ O : ValuationSubring L, Over j π O
def AuxiliaryFunctionExists : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (KK : IntermediateField (K0 T) L) (B : Finset (KK →ₐ[K0 T] L)),
    KK = IntermediateField.adjoin (K0 T) (Set.range x) → Module.finrank (K0 T) KK = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, HasPolyHouseBound T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    Sep T KK (T 0 * aeval T J) → Over (intPolyEval T) (X 0) O → Sat O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : KK, ψ ≠ 0 ∧ HasPolyHouseBound T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M
def IntegralOfMemPlaces : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (KK : IntermediateField (K0 T) L) [FiniteDimensional (K0 T) KK] (𝔪 : Ideal (AZ T))
    (f : KK) (k : ℕ), 𝔪.IsPrime → Over (intPolyEval T) (X 0) O → T 0 ^ k * f ∈ AZ T →
    (∀ ι : KK →ₐ[K0 T] L, (∀ (b : KK) (h : (b : L) ∈ AZ T), O.valuation (ι b) < 1 → ⟨b, h⟩ ∈ 𝔪) → ι f ∈ O) →
    ∃ (α : KK) (h : (α : L) ∈ AZ T), ⟨α, h⟩ ∉ 𝔪 ∧ (α : L) * f ∈ AZ T
def PlacesConjugateOverBase : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O O' : ValuationSubring L) (KK : IntermediateField (K0 T) L) [FiniteDimensional (K0 T) KK],
    Over (intPolyEval T) (X 0) O → Over (intPolyEval T) (X 0) O' → ∃ ι : KK →ₐ[K0 T] L, ∀ a : KK, (a : L) ∈ O' ↔ ι a ∈ O
def OrderDenominatorBound : Prop := ∀ n : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (O : ValuationSubring L) (a : L), Over (intPolyEval T) (X 0) O → a ≠ 0 →
    ∃ (e : ℕ) (k : ℤ), 1 ≤ e ∧ e ≤ deg T a ∧ O.valuation a ^ e = O.valuation (T 0) ^ k

end SiegelZilberPink.ScaleAuxiliaryFunction
