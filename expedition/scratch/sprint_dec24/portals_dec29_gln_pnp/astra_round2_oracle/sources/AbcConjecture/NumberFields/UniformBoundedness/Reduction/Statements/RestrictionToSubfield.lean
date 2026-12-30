module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Basic
public import AbcConjecture.NumberFields.UniformBoundedness.Reduction.Statements.Conjugation
public import AbcConjecture.NumberFields.UniformBoundedness.Reduction.Statements.MinimalConjugate
public import AbcConjecture.NumberFields.UniformBoundedness.Reduction.Statements.Interpolation
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Reduction

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ArchHeightMap : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def NonarchHeightMap : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def LogHeightMap : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def LogHeightMapOf : Prop := ArchHeightMap → NonarchHeightMap → LogHeightMap

def RestrictRatMap : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : RatMap F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : RatMap E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def RestrictPreperiodic : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : RatMap F δ) (h : RatMap E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.IsPreperiodic x ↔ f.IsPreperiodic (fun i => (x i : F))

def RestrictCount : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : RatMap F δ) (h : RatMap E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.IsPreperiodic ![t, 1] → t ∈ E) → ∀ B, h.CountLe B → f.CountLe B

def RestrictCountOf : Prop := RestrictPreperiodic → IsPreperiodicSmul → RestrictCount

def RestrictNormal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : RatMap F δ) (c : F)
    (h : RatMap (IntermediateField.adjoin ℚ {t : F | f.IsPreperiodic ![t, 1]}) δ),
    MinimalFramed f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.Normal

def RestrictNormalOf : Prop := RestrictPreperiodic → ExistsConj → LogHeightMap → RestrictNormal

def ReductionOf : Prop :=
  ConjCount → ExistsMinimalFramed → CoeffsInSubfield → RestrictRatMap → RestrictCount → RestrictNormal → Reduction

end AbcNumberFields.UniformBound
