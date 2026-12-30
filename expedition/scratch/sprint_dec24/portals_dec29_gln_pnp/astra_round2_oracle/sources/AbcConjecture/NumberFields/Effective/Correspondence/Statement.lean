import AbcConjecture.NumberFields.Effective.Correspondence.Constants
import AbcConjecture.Foundations.WittJets.LengthDimension

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

abbrev nb {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WittPolynomials.Var dep)

def UniformAtConstants {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : BlockActionData dep → ℝ → Prop) : Prop :=
  ∀ S : BlockActionData dep, S.P.ε ≤ ε₀ → Q S C

def VolLipS : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (Spx B (N + s)) ≤ (1 + cV (Fintype.card B) * (s / N)) * volume.real (Spx B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (Reg τ (c + s) (N + s)) ≤ volume.real (Reg τ c N) + cV (Fintype.card B) * (s / N) * volume.real (Spx B N)

def GenS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  UniformAtConstants dep (c0 (nb dep)) 1 fun S C => ∃ t, S.Gen t C

def CountAllS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : BlockActionData dep),
  S.BlockPowerProduct * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤
    (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.BlockPowerProduct * ((1 + cA (nb dep) * S.P.ε) * volume.real (Spx (WittPolynomials.Var dep) S.P.N))

def CountLowS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : BlockActionData dep), ∃ V' : ℝ,
  S.BlockPowerProduct * V' ≤ (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (Spx (WittPolynomials.Var dep) S.P.N) ∧
  (1 - cLo (nb dep) * S.P.ε) * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤ V'

def LayerS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : BlockActionData dep)
  (τ : WittPolynomials.Var dep → ℝ) (c : ℝ), MirrorLengths.IsAdmissibleWeight₂ τ →
  MirrorLengths.rv S τ (c + 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) ≤
    MirrorLengths.rv S τ c S.P.N + layerCountConst (nb dep) * S.P.ε * S.X.l0 S.P

def CntLeS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : BlockActionData dep) t,
  S.Gen t C₀ → ∀ (τ : WittPolynomials.Var dep → ℝ) (c c' : ℝ), MirrorLengths.IsAdmissibleWeight₂ τ →
  c + Fintype.card (WittPolynomials.Var dep) ≤ c' + 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ →
  MirrorLengths.cnt S τ c * lg (S.cell t) ≤ MirrorLengths.rv S τ c' S.P.N + cCnt (nb dep) C₀ * S.P.ε * S.X.l0 S.P

def TotalS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  UniformAtConstants dep (cTot (nb dep) C₀) 1 fun S C => ∀ t, S.Gen t C₀ →
    |Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P| ≤ C * S.P.ε * S.X.l0 S.P

def CokerS : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  UniformAtConstants dep (cokernelConst (nb dep) C₀) 1 fun S C => ∀ t, S.Gen t C₀ →
    lg (⊤ : S.m.N.Sub Unit) - lg (((S.cell t).pow _).mapMat S.Ψ ⊔ S.m.lift (S.X.O S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.l0 S.P

def CircAt {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  UniformAtConstants dep C ε₀ fun S C => ∀ t, S.Gen t C₀ → ∀ Z, S.X.O S.P ≤ Z → Z ≤ S.X.M S.P →
    |lg (S.circ t Z) - (lg Z - lg (S.X.O S.P))| ≤ C * S.P.ε * S.X.l0 S.P

def ExplicitCircleLengthBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  CircAt dep C₀ (cCirc (nb dep) C₀) 1

def LetterTExplicit : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  UniformAtConstants dep (letterTConst (nb dep) C₀) 1 fun S C => ∀ t, S.Gen t C₀ → ∀ z T θ, (above dep T).Nonempty →
    ValLat.d1 (S.circ t (S.letterT z T θ)) (S.mt t (S.mirrorT z T θ)) ≤ C * S.P.ε * S.X.l0 S.P

def LetterCExplicit : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  UniformAtConstants dep (letterCConst (nb dep) C₀) 1 fun S C => ∀ t, S.Gen t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittPolynomials.Var dep, 1 / 2 ≤ ω β.1.1) →
    ValLat.d1 (S.circ t (S.letterC ω γ)) (S.mt t (S.mirrorC ω γ)) ≤ C * S.P.ε * S.X.l0 S.P

def SituationDictionaryAt {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  UniformAtConstants dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeWord α),
    (x.All fun a => S.Pair (Z a) (b a)) → (y.All fun a => S.Pair (Z a) (b a)) →
    |ValLat.rel (x.eval Z) (y.eval Z) - S.X.l0 S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N))| ≤ C * (wordSize₂ x + wordSize₂ y) * S.P.ε * S.X.l0 S.P

def SituationDictionaryExplicit : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), SituationDictionaryAt dep (dictionaryConst (nb dep)) 1

def ExplicitParameterExistence : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < aPar (Fintype.card B) n ε ∧ 0 < vPar (Fintype.card B) n ε ∧
  ∀ σ, sigPar (Fintype.card B) n ε ≤ σ → ∃ P : Par, P.A = aPar (Fintype.card B) n ε * σ ∧
    P.N = ε / aPar (Fintype.card B) n ε * σ ∧ P.R = rhoPar (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.Ok j (σ ^ 2) ∧ vPar (Fintype.card B) n ε ≤ P.r * volume.real (Spx B P.N)

def VolLipE : Prop := VolLipS
def GenE : Prop := GenS
def CountAllE : Prop := VolLipS → CountAllS
def CountLowE : Prop := VolLipS → CountLowS
def LayerE : Prop := VolLipS → LayerS
def CntLeE : Prop := LayerS → CntLeS
def TotalE : Prop := CountAllS → TotalS
def CokerE : Prop := CountLowS → CokerS
def CircleLengthImplication : Prop := TotalS → CokerS → ExplicitCircleLengthBound
def LetterTReduction : Prop := ExplicitCircleLengthBound → LayerS → CntLeS → LetterTExplicit
def LetterCReduction : Prop := ExplicitCircleLengthBound → TotalS → CntLeS → LetterCExplicit
def SituationReduction : Prop := GenS → LetterTExplicit → LetterCExplicit → ExplicitCircleLengthBound → TotalS → SituationDictionaryExplicit

end AbcNumberFields.E.EffectiveCorrespondence
