import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.RiemannRoch.Basic
import GaussianModel.Foundations.Graphs.Excess
import GaussianModel.Foundations.Graphs.Bump
import GaussianModel.Foundations.Graphs.Boxes.ThinBoxBounds

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

class Graphs.Units (c : Curve L Z) where
  unit : c.Point → L.Place → ℝ

class Graphs.Data (c : Curve L Z) where
  B : L.Sub Unit
  S : Agreement Z

namespace Curve
variable (c : Curve L Z) [Graphs.Units c] [Graphs.Data c]

def B : L.Sub Unit := Graphs.Data.B c

def S : Agreement Z := Graphs.Data.S c

variable {c} in
def Point.unit (y : c.Point) (v : L.Place) : ℝ := Graphs.Units.unit y v

def drift (X Y : L.Sub ι) (a : ℝ) : ℝ := Classical.epsilon fun d =>
  ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → Graphs.excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) = d

def modulus (X : L.Sub ι) (σ : Z) (h : ℝ) : ℝ := (∫ a in Ioc 0 h, c.drift X (c.tr σ⁻¹ X) a) / h

namespace Point
variable {c} (y : c.Point)

def graph (φ : Z → ℝ) (v : L.Place) : ℝ := y.unit v * φ (y.offset v)

def meet (z z' : Z) : L.Sheaf Unit := sheaf (c.tr z c.B) ⊔ sheaf (y (c.tr z' c.B))

end Point
variable [c.Divisors]

def graph (φ : Z → ℝ) : c.Div := .of fun y => y.graph φ

def K (k : ℕ) (φ : Z → ℝ) : L.Sub (Fin k) := (c.graph φ).K k

variable {c}

structure Point.Normal (y : c.Point) : Prop where
  ae_unit_pos : ∀ᵐ v, v ∈ y.Ω univ → 0 < y.unit v
  preserving : MeasurePreserving y.offset (volume.withDensity fun v => .ofReal (y.unit v)) volume
  unit_smul (u : Z) : (u • y).unit =ᵐ[volume] y.unit
  tailOf_tr {v v' : L.Place} {u : Z} : 0 < y.unit v → 0 < y.unit v' → y.offset v = u * y.offset v' →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, c.Alg X → ∀ a,
      tailOf f (c.tr u X) v' (y.unit v' * (Z.exp u * a)) = tailOf f X v (y.unit v * a)

structure Point.Fine (y : c.Point) : Prop extends y.Normal where
  dom_B : y.Dom c.B
  tail_meet {v : L.Place} : 0 < y.unit v → ∀ z z' h, tail (y.meet z z') v (y.unit v * (Z.exp z * h)) = c.S.s (z * y.offset v * z'⁻¹) h
  share_meet_le {v : L.Place} : v ∉ y.Ω univ → ∀ z z', share (y.meet z z') v ≤ c.S.t₁
  corank_meet_le (z z') : sheafCorank (y.meet z z') ≤ c.S.t₁
  regular {φ} : IsProfile φ → c.Regular (y.graph φ)
  dom_K {φ} : IsProfile φ → ∀ k, y.Dom (c.K k φ)
  apply_K {φ} : IsProfile φ → ∀ k, y (c.K k φ) = c.σ.van k (y.graph φ)

def Point.Λ (y : c.Point) (ψ φ' φ : Z → ℝ) : ℝ := ⨆ k, Graphs.excMod (y.graph φ') (c.K k ψ) (y (c.K k φ))

end Curve

class Graphs.Normalised (c : Curve L Z) extends Graphs.Units c where
  unit_nonneg (y : c.Point) (v) : 0 ≤ y.unit v
  measurable_unit (y : c.Point) : Measurable y.unit
  pure_of_unit {y : c.Point} {v} : 0 < y.unit v → y.Pure v (y.offset v)
  normal : ∀ᶠ y in c.generic, y.Normal

class Graphs.Core (c : Curve L Z) extends Graphs.Normalised c where
  movingDiv_graph {φ} : IsProfile φ → c.MovingDiv fun y => y.graph φ

class Graphs (c : Curve L Z) [MovingDivisors c] extends Graphs.Core c, Graphs.Data c where
  fine : ∀ᶠ y in c.generic, y.Fine
  excessAt_eq_drift {ι : Type} [Finite ι] {X Y : L.Sub ι} : c.Alg X → c.Alg Y → ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ z z' a,
    Graphs.excessAtDepth (c.tr z X) (y (c.tr z' Y)) v (y.unit v * (Z.exp z * a)) = c.drift X (c.tr (z * y.offset v * z'⁻¹)⁻¹ Y) a
  expr_B : c.Expr c.B
  off_B : On c.σ.sitesᶜ c.B
  rk_B : rk c.B = 1 - c.S.γ
  ht_B (z) : ht (c.tr z c.B) ≤ c.S.C₀ * Z.exp z
  s_eq (σ h) : c.S.s σ h = c.S.γ - c.drift c.B (c.tr σ⁻¹ c.B) h
  drift_le_mul : c.Lipschitz → ∃ C, ∀ h > 0, c.drift c.B c.B h ≤ C * h

namespace Curve
export Graphs.Normalised (normal)
export Graphs.Core (movingDiv_graph)
export Graphs (fine excessAt_eq_drift expr_B off_B rk_B ht_B s_eq drift_le_mul)
namespace Point
export Graphs.Normalised (unit_nonneg measurable_unit pure_of_unit)
end Point
end Curve

class GraphHeights (c : Curve L Z) [MovingDivisors c] [Graphs c] : Prop where
  out {t h w : ℝ} {k : ℕ} (z : Z) : c.S.t₁ < t → t < c.S.γ → 0 < h → 0 ≤ w → w ≤ k →
    let K := c.K k (h • Z.shift z (c.S.bump t)) ⊓ c.σ.T k w
    Bdl K ∧ ht K ≤ h * Z.exp z * ((∫ σ, c.S.bump t σ) * w + 450 * c.S.C₀ ^ 2 * h)

def Graphs.boxIntegral (ℓ : ℝ → ℝ → ℝ → ℝ) (ψ φ' φ : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, Z.exp p.1 * ℓ (ψ p.1) ((Z.exp p.1)⁻¹ * φ' p.2) (φ (p.1 * p.2))

class GraphBoxes (c : Curve L Z) [MovingDivisors c] [Graphs c] where
  ℓ : ℝ → ℝ → ℝ → ℝ
  isEven : Boxes.IsEven ℓ
  continuous : Continuous fun p : ℝ × ℝ × ℝ => ℓ p.1 p.2.1 p.2.2
  nonneg (m a b) : 0 ≤ ℓ m a b
  symm (m a b) : ℓ m a b = ℓ m b a
  zero {a b} : 0 ≤ a → 0 ≤ b → ℓ 0 a b = a * b
  mono {m a b m' a' b'} : m' ≤ m → a ≤ a' → b ≤ b' → ℓ m a b ≤ ℓ m' a' b'
  smul {h} (m a b) : 0 < h → ℓ (h * m) (h * a) (h * b) = h ^ 2 * ℓ m a b
  Λ_eq {ψ φ' φ} : IsProfile ψ → IsProfile φ' → IsProfile φ → ∀ᶠ y in c.generic, y.Λ ψ φ' φ = Graphs.boxIntegral ℓ ψ φ' φ
  thin : ∃ C > 0, ∀ m a b, 0 < a → a ≤ m → 0 ≤ b → ℓ m a b ≤ C * a * b * c.modulus c.B 1 (C * b / a)
  thin_lipschitz : c.Lipschitz → ∃ C, ∀ m a b, 0 ≤ m → 0 ≤ a → 0 ≤ b → ℓ m a b ≤ b * max (a - m) 0 + C * b ^ 2
  exc_le {ψ φ' φ} {g : Equiv.Perm Site} {k : ℕ} (k' : ℕ) {Y : L.Sub (Fin k)} : IsProfile ψ → IsProfile φ' → IsProfile φ →
    Disjoint (g '' c.σ.sites) c.σ.sites → c.Reg Y → On (g '' c.σ.sites)ᶜ Y → Y ≤ c.K k ψ →
    exc ((c.σ.copy g).Γ k' (sheaf Y)) ((perm g (c.K k' φ')).left (Fin k) ⊔ (c.K k φ).right (Fin k')) ≤ Graphs.boxIntegral ℓ ψ φ' φ
  adj_bump {t} : c.S.t₁ < t → Z.adj (c.S.bump t) = c.S.bump t

end GaussianFoundations
