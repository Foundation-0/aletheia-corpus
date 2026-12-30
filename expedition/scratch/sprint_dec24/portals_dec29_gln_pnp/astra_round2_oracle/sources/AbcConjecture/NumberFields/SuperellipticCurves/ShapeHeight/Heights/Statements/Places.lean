module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

def ShapeHeightSum : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), shapeVector g ≠ 0 →
  shapeHeight g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (shapeRadius v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (shapeRadius w.1 g)

def DiffBound : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * shapeRadius w g ∧ (IsNonarchimedean w → w (r - r') ≤ shapeRadius w g)

def RatioHeight : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ shapeHeight g + finrank ℚ L * Real.log 4

def RatioHeightOf : Prop := ShapeHeightSum → DiffBound → RatioHeight

def ArchBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def FiniteBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def LogHeightBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def LogHeightBaseChangeOf : Prop := ArchBaseChange → FiniteBaseChange → LogHeightBaseChange

def ShapeHeightMap : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], shapeHeight (g.map (algebraMap F L)) = finrank F L * shapeHeight g) ∧
    ∀ (f : F[X]) (t : F), pointHeight (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * pointHeight f t

def ShapeHeightMapOf : Prop := LogHeightBaseChange → ShapeHeightMap

end AbcNumberFields.CurveCount.Frame.Heights
