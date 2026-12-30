import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G

open NumberField IsDedekindDomain

noncomputable section

def LogHeightEqDegreeMulAbsHeight : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * hgt x

def AbsHeightFieldMapInvariant : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    hgt (φ x) = hgt x

def VectorHeightFieldMapInvariant : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem logHeightEqDegreeMulAbsHeight_holds : LogHeightEqDegreeMulAbsHeight := htBridge_hb1

theorem absHeightFieldMapInvariant_holds : AbsHeightFieldMapInvariant := htBridge_hb2

theorem vectorHeightFieldMapInvariant_holds : VectorHeightFieldMapInvariant := htBridge_hb3

def projectiveSixVector {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def ProjectiveHeightConcatBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.v11 y q) ≤ Height.logHeight (projectiveSixVector y) + Height.logHeight (projectiveSixVector q)

def HeightOneSubAndInv : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    hgt (1 - x) ≤ hgt x + Real.log 2 ∧ hgt x⁻¹ = hgt x

def FinitePlaceAbsFacts : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.finitePlaceAbs w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.finitePlaceAbs w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.finitePlaceAbs w x < 1 → Core.finitePlaceAbs w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.finitePlaceAbs w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.finitePlaceAbs w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.finitePlaceAbs w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.finitePlaceAbs w x = 1)

def FinPlace : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ fp : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective fp ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), fp w x = Core.finitePlaceAbs w x

def PlaceDown : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.finitePlaceAbs w (φ x) = Core.finitePlaceAbs w0 x ^ c

def PlaceUp : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.finitePlaceAbs w (φ x) = Core.finitePlaceAbs v x ^ c

def PlaceOrd : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.finitePlaceAbs w (φ x) = Core.finitePlaceAbs v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (wa : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, wa (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.finitePlaceAbs v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), wa x = (k : WithTop ℤ) →
        Core.finitePlaceAbs w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def NormSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def RadSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ radAbc F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      radAbc F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def RadicalFieldExtensionLe : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * radAbc E t ≤ (Module.finrank ℚ F : ℝ) * radAbc F (φ t)

def TaylorDown : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.finitePlaceAbs w (φ x) = Core.finitePlaceAbs w0 x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.Taylor w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.Taylor w0 y q T

def EvalMap : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (Good (fun i => φ (y i)) ↔ Good y) ∧ (Core.Leaf (fun i => φ (y i)) M ↔ Core.Leaf y M)

def JInvariantHeightBound₂ : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    hgt (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * hgt t + Real.log 6912

end

end IsogenyEstimate.G
