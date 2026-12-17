/- Reading edition
Transports a band window property along equal level maps and reindexing equivalences, and
derives nonnegativity, monotonicity and an exponential bound for incident edge counts.
-/

module
public import P.AuxiliaryBounds.L.LogBandWindowLeafProfiles
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace LogBandWindow

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem has_of_modulus_eq {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.Has2 ω S n a β q B e) :
    w.Has2 ω S n a β q' B e := by
  subst hq
  exact h

theorem has_reindex_equiv {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (indexEquiv2 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.Has2 ω S n s β (fun p => q (indexEquiv2.symm p)) B e) :
    w.Has2 ω S n (fun P x => s P (indexEquiv2 x)) β q B e := by
  intro X hX
  have hX' : Uniform2 (fun o (p : Fin A × Fin A) => X (indexEquiv2.symm p) o) :=
    ZeroEstimates.LogBandWindow.nondegenerate_equiv_comp hX (Equiv.piCongrLeft' (fun x => ResidueVector w.D (q x)) indexEquiv2)
  have h2 := (h (fun p => X (indexEquiv2.symm p)) hX').reindex3 hst indexEquiv2.symm
  have hV : ((fun p o => lift2 (w.galoisConjugateBasis β) (X (indexEquiv2.symm p) o)) ∘ indexEquiv2.symm.symm) =
      fun x o => lift2 (w.galoisConjugateBasis β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => lift2 (w.galoisConjugateBasis β) (X y o)) = fun o => lift2 (w.galoisConjugateBasis β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (indexEquiv2.symm_apply_apply x)
  have ha : (fun P => s P ∘ indexEquiv2.symm.symm) = fun P x => s P (indexEquiv2 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem cutIndex_bounds_of_regime {w : Setup2 L} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ ZeroEstimates.LogBandWindow.exists_level_mem g Lp m (m * wd) ∧
      ZeroEstimates.LogBandWindow.exists_level_mem g Lp m (m * wd) ≤ ZeroEstimates.LogBandWindow.exists_level_mem g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.scaledLevel2 Lp / 2 * Real.exp (((ZeroEstimates.LogBandWindow.exists_level_mem g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact ZeroEstimates.LogBandWindow.cutIndex_bounds_of_regime hR.1

end LogBandWindow

end ZeroEstimates.Field.Quantitative2
