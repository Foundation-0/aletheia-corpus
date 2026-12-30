module
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.Charts

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffSharp.Adjunction
open AbcVojtaHyperbolicity NumberField MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def RelativeLift : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : Point K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → EtaleAt T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Point K' F), IsLocal z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧ (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def CutOff : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), EtaleAt T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) → aeval (fun t : T => x t) μ = 0 →
    ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤ μ.totalDegree ∧
      EtaleAt (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def Above (X : Chart) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : State (Fin X.s ⊕ τ)) (c : S.γ → ℚ) : Prop :=
  S.IsEtaleAtPoint c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def ChartOfState : Prop := ∀ (X : Chart) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : State (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.Size g → card τ ≤ g → S.Size g → Above X ω S c →
    ∃ (X' : Chart) (ε : Chart.Extension X X'), ε.Adjoins ω ∧ X'.Size (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.HasHeightsBounded h J → (∀ t, ht (ω t) ≤ h * J) → X'.HasHeightsBounded h J) ∧
      ∀ e r, X'.Exit e r → Exceptional e (S.free c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        HasRelation e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def NextAbove : Prop := ∀ (X : Chart) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : State (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.Size g → Above X ω S c →
    (Exceptional g (S.free c (Sum.elim (X.z.val ∘ X.T) ω)) → X.Exit g (G g * (1 + ∑ k, ht (c k))) ∨
      ∃ (S' : State (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size (G g) ∧ Above X ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (HasRelation g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.Exit g r ∨
      ∃ (S' : State (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size (G g) ∧ Above X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def LevelAbove : Prop := ∀ (X : Chart) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : State (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.Size g → X.HasHeightsBounded g J → card τ ≤ g → (∀ t, ht (ω t) ≤ g * J) → S.Size g →
  Above X ω S c → g ≤ g' → X.Slow (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.Exit (G' g) (J / (g' + 1)) ∨ X.Adjoined G ω g (G' g) J ∨
      ∃ (S' : State (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size (G' g) ∧ Above X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def KernelHeight : Prop := ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded g (A m l)) →
  (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0

def EtaleRelative : Prop := ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), card ι ≤ g → (∀ i, Bounded g (ρ i)) →
  EtaleAt T (fun i => subst p (ρ i)) x →
    ∀ l, HasRelation (G g) (G g * (1 + ∑ k, ht (p k))) fun o : Option T => o.elim (x l) fun t => x t

def RelationPush : Prop := ∀ (X : Chart) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.Ready g (G g) J →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → HasRelation g r (X.z.val ∘ t) →
    HasRelation (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def BaseChart : Prop := ∃ X : Chart, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.Deep G g J

def ChartOfStateOf : Prop := DualExists → RelativeLift → Field.EtaleGeneric → ∀ G G', Lift G G' → Size.Laws G →
  ChartOfState G'
def NextAboveOf : Prop := CutOff → ∀ G G', Lift G G' → QuotHeight G → NextAbove G'
def LevelAboveOf : Prop := ∀ G G', Jump 1 G G' → ChartOfState G → NextAbove G → LevelAbove G G'
def AdjoinOf : Prop := ∀ G H G', Jump 1 H G' → LevelAbove G H → Adjoin G G'
def KernelHeightOf : Prop := ∀ G G', Lift G G' → QuotHeight G → KernelHeight G'
def EtaleRelativeOf : Prop := ∀ G G', Lift G G' → KernelHeight G → EtaleRelative G'
def RelationPushOf : Prop := Bertini.DualDerivations → Sharp.Limit.VerticalExpansion → ∀ G G', Lift G G' →
  Size.Laws G → ValueLaws G → EtaleRelative G → RelationPush G'

end AbcNumberFields.V.EffSharp.Adjunction
