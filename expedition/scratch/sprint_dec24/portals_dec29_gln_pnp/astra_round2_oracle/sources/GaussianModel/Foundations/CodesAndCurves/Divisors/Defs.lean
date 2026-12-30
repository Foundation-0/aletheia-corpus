import GaussianModel.Foundations.CodesAndCurves.RichCodes
import GaussianModel.Foundations.Statement.Codes
import GaussianModel.Foundations.Defs.FactorExchange

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology MeasureTheory Sheaf Places

@[reducible] def visible (L : Lin) [World L] [Sheaves L] [Places L] : MeasurableSpace L.Place := .generateFrom
  {E | MeasurableSet E ∧ ∃ (ι : Type) (_ : Finite ι) (F : L.Sheaf ι) (V : L.Div) (t : ℝ), 0 ≤ V ∧ ∀ᵐ v, v ∈ E ↔ t < tail F v (order V v)}

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

abbrev Visible (E : Set L.Place) : Prop := MeasurableSet[visible L] E

structure Cuts (L L' : Lin) [World L] [Sheaves L] [Places L] [World L'] where
  φ : Ext L L'
  surjective {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∃ X, φ X = Y
  conservative : φ.Conservative
  hasSwaps : (Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps
  cut : L.Div → Set L.Place → L'.Div
  nonneg {V} (E) : 0 ≤ V → 0 ≤ cut V E
  divisorDegree_cut {V E} : 0 ≤ V → Visible E → ddeg (cut V E) = ∫ v in E, order V v
  cut_smul (t : ℝ) (V E) : cut (t • V) E = t • cut V E
  cut_inf {V V' E E'} : 0 ≤ V → 0 ≤ V' → V ⊓ V' = 0 ∨ Disjoint E E' → cut V E ⊓ cut V' E' = 0
  lenAt_cut {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} {V E} : 0 ≤ V → Visible E → Bdl X →
    lenAt (cut V E) f (φ X) = lenMod (E.indicator (order V)) ((sheaf X).map f)

structure Spread (b : Bounds Z) (A : Z → L.Sub Unit) (α : Type) where
  s : ℝ → Finset α
  V : ℝ → α → L.Div
  given : ℝ → α → Set L.Place
  offset : ℝ → α → L.Place → Z
  nonneg (P a) : 0 ≤ V P a
  inf (P P') {a a'} : a ≠ a' → V P a ⊓ V P' a' = 0
  measurableSet (P a) : MeasurableSet (given P a)
  measurable (P a) : Measurable (offset P a)
  mem {P a} (v) : a ∈ s P → offset P a v ∈ b.offsets
  disjoint : ∃ R, ∀ P, ∀ P' ≥ P + R, Disjoint (s P) (s P')
  small : Tendsto (fun P => ∑ a ∈ s P, ddeg (V P a) ^ 2) atTop (𝓝 0)
  mass : ∀ᶠ P in atTop, ∑ a ∈ s P, ∫ v in given P a, order (V P a) v = 1
  crosses : ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ P in atTop, ∑ a ∈ s P, ∫ v in given P a, order (V P a) v *
    Integers.locDist v (b.depth ε * Z.exp z * order (V P a) v) (A z) (A (z * offset P a v * Z.real (-P))) ≤ η

class HasCuts : Prop where
  out (L : Lin) [World L] [Sheaves L] [Places L] : ∃ (L' : Lin) (_ : World L'), Nonempty (Cuts L L')
  windows {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] (c : Cuts L L') {Z : Flow} {b : Bounds Z} {A : Z → L.Sub Unit} {α : Type} :
    b.Fits b.height A → Spread b A α → Nonempty (Windows b fun z => c.φ (A z))

end GaussianFoundations.Probe
