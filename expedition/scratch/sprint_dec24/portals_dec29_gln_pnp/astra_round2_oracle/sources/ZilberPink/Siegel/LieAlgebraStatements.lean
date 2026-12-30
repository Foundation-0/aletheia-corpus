import ZilberPink.Siegel.Defs

noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : Mat g ℝ) : Mat g ℂ := A.map ofReal
def cs (𝔩 : Lie g) : Submodule ℂ (Mat g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (Mat g ℚ)))
def qf (τ : Pt g) : Mat g ℝ := -(J (Fin g) ℝ * cx τ)
def bar (τ : Pt g) : Pt g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : Pt g) : Pt g := (τ - bar τ₀)⁻¹ - (τ₀ - bar τ₀)⁻¹
def siegelChartInverse (τ₀ s : Pt g) : Pt g := bar τ₀ + ((τ₀ - bar τ₀)⁻¹ + s)⁻¹
def xi (τ₀ s : Pt g) : Mat g ℂ := omR (bar τ₀) * s * omL (bar τ₀)
def sliceRealPart (τ₀ s : Pt g) : Mat g ℝ := (xi τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def disc (τ₀ : Pt g) : Set (Pt g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : Pt g) : Submodule ℂ (Pt g) := Submodule.span ℂ {s | s.IsSymm ∧ xi τ₀ s ∈ cs 𝔩}
def IsProj (𝔩 : Lie g) (N : ℕ) (v : MatrixTensorSquare₂ g ℤ) : Prop := 0 < N ∧
  ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0
def IsConjugateLieAlgebra (α : Mat g ℚ) (𝔩 𝔩' : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ 𝔩'
def nil (S : Matrix (Fin g) (Fin g) ℝ) : Mat g ℝ := fromBlocks 0 S 0 0

def L1 : Prop := ∀ g, (∀ τ ∈ siegel g, cx τ * cx τ = -1 ∧ IsSymplecticLie (cx τ) ∧ (qf τ).PosDef ∧ (qf τ).det = 1 ∧
  ∀ A, IsComplexStructureOf τ A ↔ A = cx τ) ∧ Set.InjOn cx (siegel g) ∧ ContinuousOn cx (siegel g) ∧ (siegel g).Nonempty
def L2 : Prop := ∀ g, (∀ (γ : Mat g ℤ) τ, act γ τ = rationalSiegelAction (toQ γ) τ) ∧
  (∀ γ : Sp g, toQ γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ siegel g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : Sp g, den (δ * γ).1 τ = den δ.1 (act γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : Pt g, rationalSiegelAction 1 τ = τ ∧ rationalSiegelAction (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (rationalSiegelAction α) (siegel g) ∧ ∀ τ ∈ siegel g, rationalSiegelAction α τ ∈ siegel g ∧
    cx (rationalSiegelAction α τ) = toR α * cx τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, rationalSiegelAction (β * α) τ = rationalSiegelAction β (rationalSiegelAction α τ)
def L3 : Prop := ∀ g, (∀ U : Submodule ℚ (Mat g ℚ), Module.finrank ℝ (realSpan (U : Set (Mat g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (Mat g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (Mat g ℚ)) (Y : Mat g ℝ), Y ∈ realSpan {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : Mat g ℝ, toC Y + I • toC Z ∈ cs 𝔩 ↔ Y ∈ rs 𝔩 ∧ Z ∈ rs 𝔩) ∧
    (∀ A, toR A ∈ rs 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ rs 𝔩, ∀ Z ∈ rs 𝔩, Y * Z - Z * Y ∈ rs 𝔩) ∧
    rs 𝔩 ≤ (rs 𝔩).topologicalClosure ∧ (rs 𝔩 : Set (Mat g ℝ)) ⊆ closure (toR '' (𝔩 : Set (Mat g ℚ)))
def L4 : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), rs (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, rs 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ IsSymplecticLie A) ∧ ∀ Y, Y ∈ rs 𝔰 ↔ IsSymplecticLie Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ rs 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ rs 𝔩) ∧
  (∀ T : Set (Mat g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ rs 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ siegel g, Adm (mt τ) τ ∧ ∀ 𝔥, cx τ ∈ rs 𝔥 → mt τ ≤ 𝔥
def L5 : Prop := ∀ g (𝔩 : Lie g) τ, Nor 𝔩 τ → (∀ Y ∈ rs 𝔩, cx τ * Y * cx τ ∈ rs 𝔩) ∧
  (∀ Y ∈ rs 𝔩, (∀ Z ∈ rs 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, Den (𝔩 : Set (Mat g ℚ)) N) ∧
  (∀ N, Den (𝔩 : Set (Mat g ℚ)) N ↔ ∃ v, IsProj 𝔩 N v) ∧
  (∃ A ∈ rs 𝔩, ∀ Y ∈ rs 𝔩, (cx τ - A) * Y = Y * (cx τ - A) ∧ ((cx τ - A) * Y).trace = 0) ∧
  ∀ N v, IsProj 𝔩 N v → let e := app (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ rs 𝔩) ∧ (∀ Y ∈ rs 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (cx τ * Y - Y * cx τ) = cx τ * e Y - e Y * cx τ
def L6 : Prop := ∀ g, ∀ τ₀ ∈ siegel g, (∀ τ ∈ siegel g, co τ₀ τ ∈ disc τ₀ ∧ siegelChartInverse τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ disc τ₀, siegelChartInverse τ₀ s ∈ siegel g ∧ co τ₀ (siegelChartInverse τ₀ s) = s ∧ ((τ₀ - bar τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (disc τ₀) ∧ (∃ O, IsOpen O ∧ disc τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (siegel g) ∧ ContinuousOn (siegelChartInverse τ₀) (disc τ₀)
def L7 : Prop := ∀ g, ∀ τ₀ ∈ siegel g, (∀ s : Pt g, s.IsSymm → IsSymplecticLie (sliceRealPart τ₀ s) ∧ sliceRealPart τ₀ s ∈ anti τ₀) ∧
  (∀ Y ∈ anti τ₀, IsSymplecticLie Y → ∃! s : Pt g, s.IsSymm ∧ sliceRealPart τ₀ s = Y) ∧
  (∀ s ∈ disc τ₀, cx (siegelChartInverse τ₀ s) * (1 + sliceRealPart τ₀ s) = (1 + sliceRealPart τ₀ s) * cx τ₀ ∧
    (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, Nor 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ sliceRealPart τ₀ s ∈ rs 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ xi τ₀ s ∈ cs 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = md 𝔩 τ₀ ∧ Module.finrank ℝ ↥(rs 𝔩 ⊓ anti τ₀) = 2 * md 𝔩 τ₀
def L8a : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def L8 : Prop := ∀ g (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → ∀ τ ∈ siegel g, τ ∈ ws 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def L9 : Prop := ∀ g (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ → τ₀ ∈ ws 𝔩 τ₀ ∧
  (∀ τ ∈ ws 𝔩 τ₀, Nor 𝔩 τ ∧ ws 𝔩 τ = ws 𝔩 τ₀ ∧ md 𝔩 τ = md 𝔩 τ₀) ∧
  (∀ τ ∈ siegel g, τ ∈ closure (ws 𝔩 τ₀) → τ ∈ ws 𝔩 τ₀) ∧
  (∀ 𝔩', Nor 𝔩' τ₀ → (ws 𝔩 τ₀ ⊆ ws 𝔩' τ₀ ↔ rs 𝔩 ⊓ anti τ₀ ≤ rs 𝔩') ∧
    (ws 𝔩 τ₀ ⊆ ws 𝔩' τ₀ → md 𝔩 τ₀ ≤ md 𝔩' τ₀ ∧ (md 𝔩' τ₀ ≤ md 𝔩 τ₀ → ws 𝔩 τ₀ = ws 𝔩' τ₀))) ∧
  ∀ (O : Set (Pt g)) (𝒳 : Set (Set (Pt g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ 𝔩' τ', Nor 𝔩' τ' ∧ X = ws 𝔩' τ') → O ∩ ws 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, ws 𝔩 τ₀ ⊆ X
def TightHullExists : Prop := ∀ g (𝔩 : Lie g) τ, (Nor 𝔩 τ → ∃ 𝔩₀ ≤ 𝔩, Tight 𝔩₀ τ ∧ ws 𝔩₀ τ = ws 𝔩 τ ∧ 𝔩 ≤ 𝔩₀.normalizer) ∧
  (Tight 𝔩 τ → (∀ τ₁ ∈ ws 𝔩 τ, Tight 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ 𝔩' τ', Nor 𝔩' τ' → ws 𝔩 τ ⊆ ws 𝔩' τ' → 𝔩 ≤ 𝔩')
def SpecialDomainsAdmissible : Prop := ∀ g (τ : Pt g), (∀ 𝔥 : Lie g, τ ∈ domain 𝔥 → ∃ 𝔥', Adm 𝔥' τ ∧ domain 𝔥' = domain 𝔥) ∧
  (∀ 𝔥 : Lie g, Adm 𝔥 τ → Nor 𝔥 τ ∧ domain 𝔥 = ws 𝔥 τ ∧ (∀ τ', τ' ∈ domain 𝔥 ↔ Nor 𝔥 τ') ∧
    (∀ τ', τ' ∈ domain 𝔥 ↔ Adm 𝔥 τ') ∧ sd τ ≤ md 𝔥 τ ∧ (md 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (mt τ) τ)) ∧
  (∀ 𝔩 : Lie g, Nor 𝔩 τ → ∃ 𝔥, Adm 𝔥 τ ∧ ws 𝔩 τ ⊆ domain 𝔥 ∧ mt τ ≤ 𝔥 ∧
    md 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (mt τ) τ) = sd τ + md 𝔩 τ) ∧
  (τ ∈ siegel g → Nor ⊥ τ ∧ ws ⊥ τ = {τ} ∧ ∃ 𝔰, Adm 𝔰 τ ∧ domain 𝔰 = siegel g ∧ md 𝔰 τ = g * (g + 1) / 2)
def LieTransportOfStructure : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ 𝔩', IsConjugateLieAlgebra α 𝔩 𝔩') ∧
  (∀ τ ∈ siegel g, IsConjugateLieAlgebra α (mt τ) (mt (rationalSiegelAction α τ)) ∧ sd (rationalSiegelAction α τ) = sd τ ∧ (IsCMPoint₂ τ → IsCMPoint₂ (rationalSiegelAction α τ))) ∧
  ∀ 𝔩 𝔩', IsConjugateLieAlgebra α 𝔩 𝔩' → Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 ∧
    (∀ γ : Sp g, α = toQ γ.1 → ∀ N, Den (𝔩 : Set (Mat g ℚ)) N → Den (𝔩' : Set (Mat g ℚ)) N) ∧
    ∀ τ ∈ siegel g, (Nor 𝔩 τ → Nor 𝔩' (rationalSiegelAction α τ)) ∧ (Tight 𝔩 τ → Tight 𝔩' (rationalSiegelAction α τ)) ∧
      (Adm 𝔩 τ → Adm 𝔩' (rationalSiegelAction α τ)) ∧ rationalSiegelAction α '' ws 𝔩 τ = ws 𝔩' (rationalSiegelAction α τ) ∧ md 𝔩' (rationalSiegelAction α τ) = md 𝔩 τ
def FiltrationPreservingCriterion : Prop := ∀ g (𝔩 : Lie g) N v τ₀, Nor 𝔩 τ₀ → IsProj 𝔩 N v → ∀ τ ∈ siegel g,
  (Keeps (v.map (Int.cast : ℤ → ℂ)) τ ↔ Nor 𝔩 τ)
def NilpotentTranslationStable : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), Nor 𝔩 τ → nil S ∈ rs 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ siegel g → τ + z • S.map ofReal ∈ ws 𝔩 τ
def CMPointsDense : Prop := ∀ g (𝔥 : Lie g) τ, Adm 𝔥 τ → τ ∈ closure {x ∈ domain 𝔥 | IsCMPoint₂ x}
def CMPointsCountable : Prop := ∀ g, {τ : Pt g | IsCMPoint₂ τ}.Countable ∧ ∀ τ : Pt g, IsCMPoint₂ τ → sd τ = 0

end SiegelZilberPink
