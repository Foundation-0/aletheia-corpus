module
public import AbcConjecture.NumberFields.Vojta.Statement
public import AbcConjecture.NumberFields.SharpDiscriminant.Statement
public import AbcConjecture.NumberFields.Foundations.LiouvilleRule

@[expose] public section

noncomputable section
namespace AbcNumberFields.V
open NumberField Height Module AbcVojtaHyperbolicity

def logJac {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure Point (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def Point.val {K F : Type} [Field K] [Field F] (z : Point K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def frameSum {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure Fibration : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  fg_base : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] Fibration.field Fibration.charZero

def CalcOExists : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, NumberFieldCalculus d ι κ n s k J₀ Q

def DualExists : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def Contraction : Prop := ∀ (X : Fibration) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (der : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, logJac der (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : Point X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (logJac X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (logJac der (u a)))) ≤ N * μ * w (z.val (logJac X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (logJac der (u a)))) ≤ μ * w (z.val (logJac X.D (ι ∘ u a ∘ e))))

def Gate (𝒟 : Set ℕ) : Prop := ∀ (X : Fibration), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJac X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : Point X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ frameSum (fun β => z.val (logJac X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def FrameVojta (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.logJacobian (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : Point P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def VojtaOn (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm m k (f i)) →
  ∀ ε > 0, ∃ U : P.DenseOpen f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.HeightIneq m k U d ε fun L => C * (1 + L)

def SingleDegreeStepOfCalculus : Prop := CalcOExists → ∀ d, Gate {d}
def UniversalFrameBoundOf : Prop := CalcOExists → Gate Set.univ
def DescentOf : Prop := DualExists → Contraction → ∀ 𝒟, Gate 𝒟 → FrameVojta 𝒟 fun C L => C * (1 + L)
def ChartsOf : Prop := ∀ 𝒟, (FrameVojta 𝒟 fun C L => C * (1 + L)) → VojtaOn 𝒟
def ChartsSharpOf : Prop := (∀ d, FrameVojta {d} fun C L => L + C) → VojtaSharp
def LangVojtaOf : Prop := VojtaWeak → LangVojta
def NTermOf : Prop := VojtaWeak → NTermAbcInequality
def HypersurfaceOf : Prop := LangVojta → HypersurfaceNotDense
def LineOf : Prop := (VojtaWeak → Uniform) ∧ (VojtaSharp → UniformSharp)

theorem vojtaWeak_of (calculus : CalcOExists) (dual : DualExists) (contraction : Contraction) (gate : SingleDegreeStepOfCalculus)
    (descent : DescentOf) (charts : ChartsOf) : VojtaWeak := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := charts _ (descent dual contraction _ (gate calculus d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem vojtaStrong_of (calculus : CalcOExists) (dual : DualExists) (contraction : Contraction) (gate : UniversalFrameBoundOf)
    (descent : DescentOf) (charts : ChartsOf) : VojtaStrong := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := charts _ (descent dual contraction _ (gate calculus)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end AbcNumberFields.V
