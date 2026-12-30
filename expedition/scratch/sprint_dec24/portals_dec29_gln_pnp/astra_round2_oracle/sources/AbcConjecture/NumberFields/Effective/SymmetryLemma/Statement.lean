import AbcConjecture.NumberFields.Effective.SymmetryLemma.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep

def ExchangeIndependent : Prop :=
  ∀ {Γ : Type} (E : NameSampleSpace → Γ) (I K K' : Finset Name) (g : GG), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset Name) : Set Name) → JetTheory.ExchangesNames g K K' → Indep E (JetTheory.CoordinateRestriction₂ I) →
    Indep (variableMap₂ g E) E ∧ Indep (JetTheory.pair (variableMap₂ g E) E) (JetTheory.CoordinateRestriction₂ I)

def DistEqOfIndep : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction GG X] [IsIsometricSMul GG X] {Γ : Type} (E : NameSampleSpace → Γ) (w : X) (g g' : GG),
    (∀ h : GG, variableMap₂ h E = E → h • w = w) → Indep (variableMap₂ g E) E → Indep (variableMap₂ g' E) E → dist w (g • w) = dist w (g' • w)

def FarOn : Prop :=
  ∀ {A : Arith} (y : A.M.F), A.Fin' y → ∀ N : Finset Name, ∃ (g : GG) (N' : Finset Name), Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * nrm y.ctr ^ 2 ∧
    ∀ {Γ : Type} (E : NameSampleSpace → Γ), DependsOn E (N : Set Name) → DependsOn (variableMap₂ g E) (N' : Set Name)

def SymDouble : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (I : Finset Name) (y : A.M.F) (e m : ℝ),
    S.Low y → Sym S I y e m → 0 ≤ e → m + 2 * S.lost < S.W.card →
    ∃ g : GG, FixesNamesIn I g ∧ nrm (y ⊞₂ g • y).ctr ≤ Real.sqrt 2 * nrm y.ctr + (4 * e + S.tr) ∧
      Sym S I (y ⊞₂ g • y) (2 * e + S.tr) (m + S.lost)

def SlopeTop : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (I : Finset Name) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    Slope S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.lost →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.Rm →
      2 ^ j * (D + 2 * S.c₀ * (S.Rm : ℝ) ^ 2) ≤ S.Dm → Sym S I y e m → 0 ≤ e → m + 2 * j * S.lost < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * nrm y.ctr + 4 * j * (a + 2 * a') * (e + S.tr) + μ

def SymMono : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (I : Finset Name) (y : A.M.F) (e m e' m' : ℝ),
    Sym S I y e m → e ≤ e' → m ≤ m' → Sym S I y e' m'

def HatOffIndep : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → IVar) (I I' : Finset Name) (E₀ : σ → NameSampleSpace → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set Name)) → Disjoint I I' → HatAt q V E₀ p →
    ∃ E : σ → NameSampleSpace → ZMod q, HatAt q V E p ∧ Indep (fun ω α => E α ω) (JetTheory.CoordinateRestriction₂ I)

def ShapedSym : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset Name) (F : σ → IVar)
    (g : GG) (y : A.M.F) (e p m m' : ℝ), Shaped S F y e p m → Free S I F g p m' → Sym S I (g⁻¹ • y) e (m + m')

def ShapedOfTracking : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → IVar) (Z : τ → IVar) (w : PtF A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    Trk S Z w y e p m → IsEquivariantAtPrimes S w →
    S.Most m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    Shaped S F y e p (m + m')

def ShapedBox : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IVar) (y y' : A.M.F)
    (e e' p m m' : ℝ), Shaped S F y e p m → Shaped S F y' e' p m' → S.Low y → S.Low y' →
    Shaped S F (y ⊞₂ y') (e + e' + S.tr) p (m + m' + S.lost)

def ShapedSmul : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IVar) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), Shaped S F y e p m → Shaped S F (ξ • y) (ξ * e) p m

def ShapedNear : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IVar) (y y' : A.M.F)
    (e e' p m : ℝ), Shaped S F y e p m → dist y' y ≤ e' → Shaped S F y' (e + e') p m

def ShapedMono : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IVar) (y : A.M.F)
    (e p m e' p' m' : ℝ), Shaped S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → Shaped S F y e' p' m'

def ShapedComp : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → IVar) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : AbcFoundations.Fil.Lev φ), LipschitzWith 1 φ →
    Shaped S F y e p m → Shaped S F (AbcFoundations.Fil.comp φ hφ y) e p m

def SpreadLaws : Prop :=
  ExchangeIndependent ∧ DistEqOfIndep ∧ FarOn ∧ SymDouble ∧ SlopeTop ∧ SymMono ∧
  HatOffIndep ∧ ShapedSym ∧ ShapedOfTracking ∧ ShapedBox ∧ ShapedSmul ∧ ShapedNear ∧ ShapedMono ∧ ShapedComp

end AbcNumberFields.E.Spread
