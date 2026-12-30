module
public import AbcConjecture.NumberFields.Vojta.Effective.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas
public import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module
open AbcNumberFields.SharpDiscriminant.Core (Model)

def CalcOWith (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → NumberFieldCalculus d ι κ n s k (G k) (G k)

def ModelBounded (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : Model γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded g 𝓜.dl ∧ BoundedPoly g 𝓜.W ∧
    (∀ f, BoundedPoly g (𝓜.el f)) ∧ ∀ β, Bounded g (𝓜.P β)

def ModelFrameBoundWith (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 → (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            HasRelation e (r * J) t

structure State (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] State.fintype

def State.Size {σ : Type} (S : State σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded g (S.H j)) ∧ ∀ i, Bounded g (S.R i)

def State.IsEtaleAtPoint {σ F : Type} [Fintype σ] [Field F] (S : State σ) (c : S.γ → F) (t : σ → F) : Prop :=
  EtaleAt S.U S.H c ∧ EtaleAt S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def State.free {σ F : Type} (S : State σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def Violates (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, tangentJac x v (a w) ≠ 0) ∧ (∀ w, tangentJac x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < frameSum (tangentJac x v) (fun I s => x (I s)) a b

def StepWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : State σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.Size g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Tangent ρ x v → S.IsEtaleAtPoint c (x ∘ .inl) → Violates g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.free c (x ∘ .inl)) ∨
          HasRelation (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def NextState (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : State σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Size g → S.IsEtaleAtPoint c t →
  (Exceptional g (S.free c t) → ∃ (S' : State σ) (c' : S'.γ → F), S'.Size (G g) ∧ S'.IsEtaleAtPoint c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (HasRelation g r fun i : S.T => t i) → ∃ (S' : State σ) (c' : S'.γ → F), S'.Size (G g) ∧ S'.IsEtaleAtPoint c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def NoViolator (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), Tangent ρ x v → Violates g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)

def QuotHeight (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def TangentQuot (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Bounded g (ρ i)) → Tangent ρ x v → (∀ v', Tangent ρ x v' → v' = v) ∧ (∀ s l, QuotOfSize (G g) x (v s l)) ∧
      ∀ I, QuotOfSize (G g) x (tangentJac x v I)

def atSum (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def AllWith (G : ℕ → ℕ) : Prop := FramesWith G (atSum G) ∧ GaussHyp.GaussWith G (atSum G) ∧ TermsWith G (atSum G) ∧
  IntTermsWith G G ∧ HypersurfaceWith G (atSum G) ∧ VojtaWith G (atSum G)

def baseBound (B integralCoordDegreeBound : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (integralCoordDegreeBound j) + 1) * (integralCoordDegreeBound j + 1)

def vojtaBound (B integralCoordDegreeBound : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B integralCoordDegreeBound)

def BaseOf : Prop := ∀ B integralCoordDegreeBound : ℕ → ℕ, CalcWith B → CalcOOf integralCoordDegreeBound →
  Good (baseBound B integralCoordDegreeBound) ∧ CalcOWith (baseBound B integralCoordDegreeBound)
def QuotHeightOf : Prop := ∀ G G', Lift G G' → QuotHeight G'
def TangentQuotOf : Prop := ∀ G G', Lift G G' → TangentQuot G'
def NextStateOf : Prop := ∀ G G', Lift G G' → NextState G'
def SizePart : Prop := ∀ G G', Jump 3 G G' → Size.Laws G'
def ModelFrameBoundOfCalculus : Prop := ∀ G G', Jump 3 G G' → CalcOWith G → ModelFrameBoundWith G'
def StepPart : Prop := ∀ G G', Jump 1 G G' → From G Size.Laws → From G ModelFrameBoundWith → StepWith G'
def DescentPart : Prop := ∀ G G', Jump 2 G G' → NextState G → StepWith G → NoViolator G'
def FrameInequalityConsequences : Prop := ∀ G G', Jump 1 G G' → From G Size.Laws → From G NoViolator → AllWith G'

theorem allWith_of (laws : BoundLaws) (base : BaseOf) (next : NextStateOf) (size : SizePart) (gate : ModelFrameBoundOfCalculus)
    (step : StepPart) (descent : DescentPart) (tops : FrameInequalityConsequences) {B integralCoordDegreeBound : ℕ → ℕ}
    (calculus : CalcWith B) (pass : CalcOOf integralCoordDegreeBound) : AllWith (vojtaBound B integralCoordDegreeBound) := by
  obtain ⟨h₀, hc⟩ := base B integralCoordDegreeBound calculus pass
  unfold vojtaBound
  generalize baseBound B integralCoordDegreeBound = G at h₀ hc
  have up : ∀ i j, Jump i G (jump^[i + j] G) := (laws _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Good (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (laws _ ih).2.2.1
  have mid : ∀ i j, Jump j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : StepWith (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : NextState (jump^[4] G) := next _ _ ((laws _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact tops _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => descent _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def GaussEffOf : Prop := JumpComputable → ∀ B integralCoordDegreeBound : ℕ → ℕ, Computable B → Computable integralCoordDegreeBound →
  AllWith (vojtaBound B integralCoordDegreeBound) → Computable (vojtaBound B integralCoordDegreeBound) ∧ GaussHyp.GaussEff

def StrongOfWith : Prop := ∀ e C, VojtaWith e C → VojtaStrong
def NTermOfWith : Prop := ∀ e K, IntTermsWith e K → NTermAbcInequality

end AbcNumberFields.V.EffectiveHeightInequalities
