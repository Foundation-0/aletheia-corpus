module
public import AbcConjecture.NumberFields.Consequences.PolarisedMaps.LimitSystem
public import AbcConjecture.NumberFields.Consequences.PreperiodicPoints.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised
open Module Real NumberField Matrix AbcVojtaHyperbolicity
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure Gauge (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  det_ne : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace Gauge
variable (g : Gauge K n)
def height (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def vol : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def mass : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def Bounded (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.mass ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : Gauge K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : Gauge K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def HasVectors (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : Gauge K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.Bounded κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.height (x a) ≤ b
end Gauge

def GaugeMinkowski : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : Gauge K n),
  ∃ x ≠ 0, g.height x ≤ g.vol / n + g.mass + log |(discr K : ℝ)| + 2
def GaugeExtend : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : Gauge K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.vol = g.vol ∧
    (∀ x, x ≠ 0 → g'.height (ι ∘ x) = g.height x) ∧
    ∀ κ, g.Bounded κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.Bounded κ
def GaugeLaws : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : Gauge K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.height (c • x) = g.height x) ∧
  (∀ κ x, g.Bounded κ → x ≠ 0 → |g.height x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.vol ≤ ∑ a, g.height (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.vol = -g.vol ∧ ∀ κ, g.Bounded κ → g'.Bounded κ
def GaugeKernel : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : Gauge K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.Bounded κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : Gauge K n, e.Bounded (C * κ) ∧ e.vol = g.vol + g'.height l ∧
      ∀ T κ' b, κ ≤ κ' → e.HasVectors 1 T κ' b → g.HasVectors 1 T (C * κ') (b + C)
def FirstAt (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : Gauge K n), finrank ℚ K ≤ d → g.Bounded (C * J) →
    g.HasVectors 1 T (C' * J) (g.vol / n + δ * J)
def Stretch : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : Gauge K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.Bounded κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : Gauge K n, e.Bounded (C * κ) ∧ e.vol = g.vol - ∑ a, g.height (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.HasVectors 1 T κ' b → g.HasVectors n T κ' (∑ a, g.height (x a) + b + C)
def AbsoluteSiegel : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : Gauge K n), finrank ℚ K ≤ d → g.Bounded (C * J) →
    g.HasVectors n T (C' * J) (g.vol + δ * J)
def rowHeight {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def Submodular : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    rowHeight y (Fin.append (Fin.append P Q) R) + rowHeight y P ≤
      rowHeight y (Fin.append P Q) + rowHeight y (Fin.append P R) + C

def RankTwoOf : Prop := GaugeMinkowski → GaugeExtend → GaugeLaws → Preperiodic.Discriminant → FirstAt 2
def FirstOf : Prop := GaugeExtend → GaugeLaws → GaugeKernel → FirstAt 2 → ∀ n, 0 < n → FirstAt n
def AbsoluteSiegelOf : Prop := GaugeExtend → GaugeLaws → Stretch → (∀ n, 0 < n → FirstAt n) → AbsoluteSiegel
def HullOf : Prop := GaugeExtend → GaugeLaws → AbsoluteSiegel → Submodular → Hull

end AbcNumberFields.Polarised
