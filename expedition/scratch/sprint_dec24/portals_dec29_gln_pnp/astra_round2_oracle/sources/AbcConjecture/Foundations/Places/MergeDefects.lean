module

public import AbcConjecture.Foundations.Places.Heights
public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.Preliminaries.Order.OddEvenMerge
import AbcConjecture.Foundations.Places.MergeDefects.Steps
import AbcConjecture.Foundations.Places.MergeDefects.MergeNetworkWire
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem mesh_iff_intLab {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {R : ℕ} :
    Mesh y 1 R ↔ HarderNarasimhan.IsIntegerLabel y R := by
  simp only [Mesh, HarderNarasimhan.IsIntegerLabel, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem Mesh.box {L : Type} [RkLat L] {y z : Fil L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R') :
    Mesh (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.box_step_ceil hδ hz, hy.box_step_ceil hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [Fil.box_step]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [Fil.box_step]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem Mesh.box_step {L : Type} [RkLat L] {y z : Fil L} {δ R : ℝ} (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.box_step_ceil hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, Merge.conv]
theorem Mesh.integral_step {L : Type} [RkLat L] {y : Fil L} {δ R : ℝ} (hδ : 0 < δ) (hy : Mesh y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.ranged hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integral_comp_ceil hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.step_eq]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace Arith
variable {A : Arith} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem col_nonneg (y z : A.M.F) : 0 ≤ A.col ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def colAt (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.bar ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.bar ℓ (y.step a ⊓ z.step (c - a)))

private theorem col_eq (y z : A.M.F) : A.col ℓ y z = ∫ c, (colAt ℓ y z c).toReal := rfl

private theorem colAt_comp {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : colAt ℓ y' z' c = colAt ℓ y z (θ c) := by
  simp only [colAt, Fil.box_step_comp θ hφ hy hz h, hy, hz, h]
  exact iInf_finset_sup_comp _ (fun a => A.bar ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem colAt_mesh (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R) (c : ℝ) : colAt ℓ y z c =
    (mergeNetworkOutputWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).ind ℓ := by
  classical
  rw [colAt, MergeNetworkEntryWire.ind, mergeNetworkOutputWire_fst, ← hy.box_step_ceil hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.rel_anti_right _ (Finset.sup_le fun a _ => ?_))
  · simp only [mergeNetworkOutputWire_snd, Finset.sup_image, Function.comp_def, hz.step_sub hδ, le_refl]
  · refine ((A.bar ℓ).mono (hy.corner_le hδ c a)).trans ?_
    rw [hz.step_sub hδ, bar_inf]
    exact (Merge.le_conv (ranged_mergeNetworkInputWire (hy.ranged hδ le_rfl).1) (ranged_mergeNetworkInputWire (hz.ranged hδ le_rfl).1).anti _ _).2 ℓ

private theorem col_eq_sum_ind (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R) :
    A.col ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((mergeNetworkOutputWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ind ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.ranged hδ le_rfl
  obtain ⟨hZ, hz'⟩ := hz.ranged hδ le_rfl
  simp only [col_eq, colAt_mesh ℓ hδ hy hz]
  refine integral_comp_ceil hδ (fun i => ((mergeNetworkOutputWire _ _ _ i).ind ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((Merge.le_conv (ranged_mergeNetworkInputWire hY) (ranged_mergeNetworkInputWire hZ).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.bar ℓ).mono (le_top.trans hy'.ge))
      ((A.bar ℓ).mono (le_top.trans (hz'.ge.trans (hZ.anti (by omega)))))
  · rw [mergeNetworkOutputWire_fst, Merge.conv_eq_bot hZ (not_le.1 h), bar_bot]
    exact bot_le

private theorem ind_outWire_eq (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R) (i : ℤ) :
    (mergeNetworkOutputWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ind ℓ =
      (A.pl ℓ).T.rel (A.bar ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.bar ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [MergeNetworkEntryWire.ind, mergeNetworkOutputWire_fst, mergeNetworkOutputWire_snd, hy.box_step hδ hz, Merge.conv]

theorem col_addConst (y z : A.M.F) (c c' : ℝ) : A.col ℓ (y.addConst c) (z.addConst c') = A.col ℓ y z := by
  have h := colAt_comp ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.addConst_step c) (z.addConst_step c') fun a b => by simp; ring
  simp only [col_eq, h]
  exact integral_sub_right_eq_self (fun a => (colAt ℓ y z a).toReal) (c + c')

theorem col_smul (ξ : ℝ≥0) (y z : A.M.F) : A.col ℓ (ξ • y) (ξ • z) = ξ * A.col ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [HCone.zero_smul', HCone.zero_smul', col_eq_sum_ind ℓ one_pos Mesh.zero Mesh.zero]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := colAt_comp ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (Fil.smul_step hξ y) (Fil.smul_step hξ z) fun a b => sub_div a b _
  simp only [col_eq, h]
  exact (Measure.integral_comp_div (fun a => (colAt ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

theorem col_eq_sum (hδ : 0 < δ) (hy : Mesh y δ R) (hz : Mesh z δ R) :
    A.col ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.bar ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.bar ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [col_eq_sum_ind ℓ hδ hy hz, ind_outWire_eq ℓ hδ hy hz]
end Arith

namespace Degree
variable {A : Arith} (d : Degree A) {y z : A.M.F} {δ R : ℝ}
include d
open Arith

private theorem good_out (fy : A.Fin' y) (fz : A.Fin' z) (i : ℤ) :
    (mergeNetworkOutputWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).Good :=
  good_mergeNetworkOutputWire d (fun _ => ⟨fy.2 _, fz.2 _⟩) i

private theorem hasSum_col (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.col ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((mergeNetworkOutputWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ind ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.good_out fy fz i).fin.summable_mul hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [col_eq_sum_ind ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem col_index_ne_top (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.bar ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.bar ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  ind_outWire_eq ℓ hδ hy hz i ▸ (d.good_out fy fz i).fin.ne_top ℓ
theorem summable_col (hδ : 0 < δ) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.col ℓ y z :=
  (d.hasSum_col hδ fy fz hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem merge (hδ : 0 < δ) (hR : δ ≤ R) (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.Word S → A.Word S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.supDef ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.col ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.ranged hδ le_rfl
  obtain ⟨hZ, hz'⟩ := hz.ranged hδ le_rfl
  obtain ⟨q, hq, hcount⟩ := exists_comparator_bound ((one_le_div hδ).2 hR)
  have hnet := sum_le_sum_outWire_merge d hY hZ hq (hy'.trans hz'.symm) (fun _ => ⟨fy.2 _, fz.2 _⟩) χ h₀ hw hχ
  have hmg : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left hnet hδ.le
  simp only [(d.hasSum_col hδ fy fz hy hz hw).tsum_eq, hy.box_step hδ hz]
  simp only [Merge.conv, mul_sub, mul_add] at this
  linarith

end Degree
end AbcFoundations
