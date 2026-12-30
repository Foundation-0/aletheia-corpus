module
public import AbcConjecture.NumberFields.Vojta.Effective.Defs
public import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement
public import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Field
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.FrameModel
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

structure Sized (g : ℕ) (X : Fibration) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)

def IsSmallSetOfBoundedSize (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, AlgOfSize g y x

variable (G : ℕ → ℕ)

def GenericLift : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), EtaleAt T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def EtaleGeneric : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) → EtaleAt T ρ x → EtaleAt T ρ w

def FibrationOfState : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : State σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.Size g → Tangent ρ x v → S.IsEtaleAtPoint c (x ∘ .inl) →
    ∃ (X : Fibration) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized (G g) X (S.free c' (x' ∘ .inl)) c' x' ∧ Specialises (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def TangentBasis : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ der : Basis σ K (Derivation ℚ K K), Tangent ρ x fun s l => der s (x l)

def PointWith : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.Fam g w →
  gen w = ⊤ → IsSmallSetOfBoundedSize g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, Bounded (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h ≠ 0 →
      ∃ z : Point E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def RationalHeightWith : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.Fam g w → IsSmallSetOfBoundedSize g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, IsSmallSetOfBoundedSize (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : Point E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def DerivWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), Sized g X y c w → (∀ j, AlgOfSize g y (D (c j))) →
  (∀ i, AlgOfSize g y (D (X.T i))) → ∀ x, AlgOfSize g y x → AlgOfSize (G g) y (D x)

def MonicGeneratorWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), AlgOfSize (G g) y ϑ ∧ BoundedPoly (G g) W ∧ W.Monic ∧
      evalRoot c X.T ϑ W = 0 ∧ evalRoot c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ IsMinimal c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, AlgOfSize g' y x → ∃ q a, Bounded (G g') q ∧ BoundedPoly (G g') a ∧ evalAt c X.T q ≠ 0 ∧
        evalAt c X.T q * x = evalRoot c X.T ϑ a

def ExchangeRelationWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, AlgOfSize g y (η i) ∧ AlgOfSize g y (η' i)) → logJac X.D η ≠ 0 → logJac X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded (G g) P ∧
      evalAt c (fun o => o.elim (η' i₀) η) P = 0 ∧
      evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      logJac X.D η' * η' i₀ * evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(logJac X.D η * η i₀ * evalAt c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def FrameTreeCard : Prop := ∀ (X : Fibration), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, logJac X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ logJac X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, logJac X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def ModelExistsWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, logJac X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : Model γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      ModelBounded (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      ModelHolds 𝓜 (relations c) ∧ ModelComplete 𝓜 (relations c) ∧
      evalAt c X.T 𝓜.dl ≠ 0 ∧ evalRoot c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, evalAt c X.T 𝓜.dl * v f = evalRoot c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.ph β') * logJac X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def FrameBoundWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, logJac X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, IsSmallSetOfBoundedSize (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : Point X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ frameSum (fun β => z.val (logJac X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasRelation (G g₁) (r * J) fun i => z.val (X.T i)

def ContractionChoice : Prop := ∀ (X : Fibration) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (der : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, Bertini.Preserves X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, Bertini.logJacobian (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (Bertini.logJacobian der u)

def RootBoundWith : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.Fam g c → E.Fam g y → AlgOfSize g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, IsSmallSetOfBoundedSize (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : Point E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def ContractionWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (der : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, logJac der (u a) ≠ 0 ∧ AlgOfSize g y (ι (logJac der (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), IsSmallSetOfBoundedSize (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : Point X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (logJac X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (logJac der (u a)))) ≤ G g * m * w (z.val (logJac X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (logJac der (u a)))) ≤ m * w (z.val (logJac X.D (ι ∘ u a ∘ e))))

def SmallRelationWith : Prop := ∀ (g : ℕ) (X : Fibration) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (der : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, logJac der (u a) ≠ 0 ∧ AlgOfSize g y (ι (logJac der (u a)))) →
    ∃ 𝒢 : Finset X.K, IsSmallSetOfBoundedSize (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : Point X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          frameSum (fun β => z.val (ι (logJac der (u β)))) (fun β i => z.val (ι (u β i))) a b →
          HasRelation (G g) (r * J) fun i => z.val (X.T i)

def FibrationOfStateOf : Prop := DualExists → GenericLift → EtaleGeneric → ∀ G G', Lift G G' → Size.Laws G →
  FibrationOfState G'
def TangentBasisOf : Prop := DualExists → Bertini.DerivationExt → TangentBasis
def PointWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → PointWith G'
def RationalHeightWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → QuotHeight G → RationalHeightWith G'
def DerivWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → DerivWith G'
def MonicGeneratorWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → MonicGeneratorWith G'
def ExchangeRelationWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → ExchangeRelationWith G'
def FrameTreeCardOf : Prop := ColumnExchange → FrameTreeCard
def ModelExistsWithOf : Prop := FreeCoordinates → CoverSpecialises → IdentitiesSpecialise → FrameTreeCard →
  ∀ G G', Lift G G' → Size.Laws G → DerivWith G → MonicGeneratorWith G → ExchangeRelationWith G → ModelExistsWith G'
def FrameBoundWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → ModelExistsWith G → ModelFrameBoundWith G → FrameBoundWith G'
def ContractionChoiceOf : Prop := Bertini.DualDerivations → Bertini.DerivationExt → ContractionChoice
def RootBoundWithOf : Prop := ∀ G G', Lift G G' → Size.Laws G → RootBoundWith G'
def ContractionWithOf : Prop := ContractionChoice → Bertini.LogBertini → Bertini.MinorNeZero → Bertini.DerivationExt →
  ∀ G G', Lift G G' → Size.Laws G → DerivWith G → RootBoundWith G → ContractionWith G'
def SmallRelationWithOf : Prop := Slow.FrameSumCompare → ∀ G G', Lift G G' → Size.Laws G → RationalHeightWith G →
  ContractionWith G → FrameBoundWith G → SmallRelationWith G'
def StepWithOf : Prop := TangentBasis → ∀ G G', Lift G G' → Size.Laws G → TangentQuot G → FibrationOfState G →
  PointWith G → SmallRelationWith G → StepWith G'

end AbcNumberFields.V.EffectiveHeightInequalities.Field
