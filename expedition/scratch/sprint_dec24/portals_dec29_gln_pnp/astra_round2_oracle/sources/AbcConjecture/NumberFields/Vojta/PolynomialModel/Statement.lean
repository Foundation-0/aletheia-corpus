module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.FrameModel
open MvPolynomial
open AbcNumberFields.SharpDiscriminant.Core (Model)

def relations {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def allValues {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMinimal {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalRoot c x ϑ a = 0 → ∀ k, evalAt c x (a.coeff k) = 0

def Identities {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : Model γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * evalRoot c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.ph 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalAt c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalAt c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evalAt c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.ph β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.ph (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def FiniteOverBasis : Prop := ∀ (X : Fibration) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def MonicGenerator : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ evalRoot c x ϑ W = 0 ∧
      evalRoot c x ϑ (Polynomial.derivative W) ≠ 0 ∧ IsMinimal c x ϑ W ∧
      ∀ y : K, ∃ q a, evalAt c x q ≠ 0 ∧ evalAt c x q * y = evalRoot c x ϑ a

def FreeCoordinates : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    Satisfies (relations c) c' → ∀ f, evalAt c x f = 0 → evalAt c' x' f = 0

def CoverSpecialises : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → IsMinimal c x ϑ W →
  evalRoot c x ϑ W = 0 → (∀ f, evalAt c x dl * v f = evalRoot c x ϑ (el f)) →
  (∀ f, evalAt c x f = 0 → evalAt c' x' f = 0) → IsUnit (evalAt c' x' dl) → evalRoot c' x' Θ W = 0 →
  (∀ f, evalAt c' x' dl * v' f = evalRoot c' x' Θ (el f)) →
    Satisfies (relations (allValues c x ϑ v)) (allValues c' x' Θ v')

def IdentitiesSpecialise : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : Model γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  Satisfies (relations (allValues c T ϑ v)) (allValues c' T' Θ v') → Identities 𝓜 e c T ϑ v →
    Identities 𝓜 e c' T' Θ v'

def SeparableRelation : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def IntegralCoefficients : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, evalAt c x P' = q * aeval x P ∧ ∀ i, evalAt c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def ExchangeRelation : Prop := ∀ (X : Fibration) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    logJac X.D η ≠ 0 → logJac X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      evalAt c (fun o => o.elim (η' i₀) η) P = 0 ∧
      evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      logJac X.D η' * η' i₀ * evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(logJac X.D η * η i₀ * evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def ColumnExchange : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def FrameTree : Prop := ∀ (X : Fibration), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, logJac X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ logJac X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, logJac X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def ModelExists : Prop := ∀ (X : Fibration), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, logJac X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : Model γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), ModelHolds 𝓜 (relations c) ∧ ModelComplete 𝓜 (relations c) ∧
        evalAt c X.T 𝓜.dl ≠ 0 ∧ evalRoot c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, evalAt c X.T 𝓜.dl * v f = evalRoot c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.ph β') * logJac X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def ExchangeRelationOf : Prop := SeparableRelation → IntegralCoefficients → ExchangeRelation

def FrameTreeOf : Prop := ColumnExchange → FrameTree

def ModelExistsOf : Prop := FiniteOverBasis → MonicGenerator → FreeCoordinates → CoverSpecialises →
  IdentitiesSpecialise → ExchangeRelation → FrameTree → ModelExists

def FrameBoundOfModelExists : Prop := ModelExists → FieldFrameBoundOfModelBound

theorem fieldFrameBoundOfModelBound_of (finite : FiniteOverBasis) (generator : MonicGenerator) (free : FreeCoordinates)
    (cover : CoverSpecialises) (identities : IdentitiesSpecialise) (separable : SeparableRelation)
    (integral : IntegralCoefficients) (columns : ColumnExchange) (exchange : ExchangeRelationOf) (tree : FrameTreeOf)
    (model : ModelExistsOf) (gate : FrameBoundOfModelExists) : FieldFrameBoundOfModelBound :=
  gate (model finite generator free cover identities (exchange separable integral) (tree columns))

end AbcNumberFields.V.FrameModel
