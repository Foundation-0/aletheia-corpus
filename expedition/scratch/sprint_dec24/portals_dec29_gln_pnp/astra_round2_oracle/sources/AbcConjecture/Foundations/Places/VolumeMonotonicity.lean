module

public import AbcConjecture.Foundations.Places.Volume
import AbcConjecture.Foundations.Places.VolumeMonotonicity.RealPlace
import AbcConjecture.Foundations.Places.VolumeMonotonicity.Tower

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
open Arith
variable {A : Arith} (d : Degree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem mon (hS : A.Word S) (hS' : A.Word S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : NormLe g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ PP.Sub.comap (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.ratVolume S' t' ≤ d.ratVolume S t + FiniteLengthSystem.lg (M := A.M) (S.map t) * Real.log N +
      3 * mg (Fintype.card ι + Fintype.card ι') :=
  VolMon.mon d hS hS' hN hg h₁ h₂ h₃
theorem tri (hS : A.Word S) (hS' : A.Word S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratVolume S t₁ + d.ratVolume S' t₂ - mg (Fintype.card ι + Fintype.card ι') ≤
      d.ratVolume (subDirectSum S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  VolMon.tri d hS hS' t₃ h₁ h₂

theorem ratVolume_fromCols_smul [DecidableEq ι] (hS : A.Word S) (hS' : A.Word S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.ratVolume (subDirectSum S S') (Matrix.fromCols t (x • t')) +
        d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.ratVolume (subDirectSum S S') (Matrix.fromCols t t') +
        d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteLengthSystem.lg (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  VolMon.ratVolume_fromCols_smul_add d hS hS' t t' hx
theorem ratVolume_fst_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Word X) :
    d.ratVolume X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ mg (Fintype.card ι + Fintype.card ι') :=
  VolMon.ratVolume_fst_le_margin d hX

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem bFin_bot (h₀ : A.Word S₀) : d.bFin S₀ t ⊥ = 0 :=
  d.ratVolume_eq_zero (VolMon.word_inf_comap_bot h₀ t) (le_bot_iff.1 (PP.Sub.map_le_iff_le_comap.2 inf_le_right))
theorem bFin_top : d.bFin S₀ t ⊤ = d.ratVolume S₀ t := by
  rw [bFin, PP.Sub.comap_top, inf_top_eq]
theorem bFin_approx_vol (h₀ : A.Word S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Word U) {q : ℚ} (hq : 0 < q)
    (hn : NormLe t q) : |d.bFin S₀ t U - (d.ratVolume S₀ t - d.ratVolume (subDirectSum S₀ U) (Matrix.fromCols t (q • 1)) +
      FiniteLengthSystem.lg U * Real.log q)| ≤ 3 * mg (2 * Fintype.card ι + 1) :=
  VolMon.bFin_approx_vol d h₀ ht hU hq hn
theorem ratVolume_le_bFin_add (h₀ : A.Word S₀) (hS' : A.Word S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : NormLe g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ PP.Sub.comap (t' - q • (t * g)) ⊥) :
    d.ratVolume S' t' ≤ d.bFin S₀ t (S'.map t') + FiniteLengthSystem.lg (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * mg (Fintype.card ι + Fintype.card ι') :=
  VolMon.ratVolume_le_bFin_add_length d h₀ hS' hq hg h₁ h₂
theorem bFin_deg_supermodular (h₀ : A.Word S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Word U) (hU' : A.Word U') :
    (d.bFin S₀ t U + d.deg U) + (d.bFin S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ U U' -
      4 * Fintype.card ι ≤ (d.bFin S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.bFin S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  VolMon.bFin_deg_supermodular d h₀ ht hU hU'
theorem _root_.AbcFoundations.Arith.word_towerSub {z : A.M.F} (hz : A.Fin' z) (R : ℕ) : A.Word (towerSub z R) :=
  word_tensorDirectSum fun _ => hz.2 _
theorem _root_.AbcFoundations.Arith.map_towerSub {z : A.M.F} {R : ℕ} (hz : HarderNarasimhan.IsIntegerLabel z R) {x : ℚ} (hx : x ≠ 0) :
    ((towerSub z R).map (towerRow x R) : A.M.Sub Unit) = ⊤ :=
  VolMon.map_towerSub hz hx
theorem ratVolume_towerRow_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.Fin' z → HarderNarasimhan.IsIntegerLabel z R → 1 ≤ |x| →
    d.ratVolume (towerSub z R) (towerRow x R) ≤ z.mean * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => VolMon.ratVolume_towerRow_le_explicit d hfin hz hx⟩

end Degree
end AbcFoundations
