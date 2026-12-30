module

public import AbcConjecture.Foundations.HarderNarasimhan.RangeChange.RangeIndependence
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages
import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.Saturation

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan
namespace RangeChange
open PP PP.Sub
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} {k k' : ℕ}

theorem Gam_shift {D : Data M k} {D' : Data M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).addConst (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hR0 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.Gam n = D.Gam n := by
  have node : ∀ v, sec (D'.g (e v)) (lab D' (e v)) n = sec (D.g v) (lab D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : lab D' (e v) = lab D v := funext fun j => by
      rw [lab, lab, hz, Fil.addConst_step, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, sec_row (D.det v) (D'.det _) hc (label_mono D v)]
  have free : ∀ w ∉ Set.range e, sec (D'.g w) (lab D' w) n = ⊤ := fun w hw =>
    sec_top (D'.det w) (fun j => by rw [lab, h0 w hw, hR0 w hw]; exact Fil.const_step_of_le (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem Gamma_mobius {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.Gam n = (D.Gam n).map (formMat (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [SaturatedFamilies.map_formMat, Data.Gam, Data.Gam, FiniteLengthSystem.comap_iInf]
  refine iInf_congr fun v => ?_
  rw [← SaturatedFamilies.map_formMat, Sub.map_map, hg, hz, hR, formMat_mul]

theorem hFam_hom {φ : M.toPP.Hom N.toPP} (hφ : FiniteLengthSystem.PreservesLength φ) {D : Data M k} {D' : Data N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.hFam e e' = φ.app _ (D.hFam e e') := by
  have gam : ∀ n, D'.Gam n = φ.app _ (D.Gam n) := fun n => by
    rw [Data.Gam, Data.Gam, hφ.app_iInf]
    refine iInf_congr fun v => ?_
    rw [φ.app_map, hg, hR, directSumSub, directSumSub, hφ.app_iInf]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.app_comap _ _).symm)
  have gamJ : ∀ n n', D'.GeneratedSections n n' = φ.app _ (D.GeneratedSections n n') := fun n n' => by
    rw [Data.GeneratedSections, Data.GeneratedSections, hφ.app_iSup]
    exact iSup_congr fun i => by rw [φ.app_map, gam]
  have range : D'.RR = D.RR := by rw [Data.RR, hR, Data.RR]
  have linearFormProduct : D'.linearFormProduct = D.linearFormProduct := by rw [Data.linearFormProduct, hg, hR, Data.linearFormProduct]
  rw [Data.hFam, Data.hFam, φ.app_comap, ← gamJ, range, linearFormProduct]

theorem Gam_mapEnd {f : M.toPP.defEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (n : ℕ) : (D.Gam n).mapEnd f ≤ D'.Gam n := by
  refine mapEnd_le_iff_mem.2 fun x hx => mem_Gam.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := mem_Gam.1 hx v
  refine ⟨fun j => f.1 (y j), (mem_directSumSub _ _).2 fun j => ?_, by rw [hg, act_end]⟩
  rw [lab, hR]
  exact hz v _ ⟨_, (mem_directSumSub _ _).1 hy j, rfl⟩

def comapSubbundle (f : M.toPP.defEnd) (𝔟 : Subbundle₂ M) : Subbundle₂ M :=
  ⟨fun e => (𝔟.b e).comapEnd f, fun α β e h => Sub.ext fun x => by
    rw [mem_comap, mem_comapEnd, mem_comapEnd, ← 𝔟.sat α β e h, mem_comap, act_end]⟩

theorem fib_mapEnd {f : M.toPP.defEnd} {𝔟 𝔟' : Subbundle₂ M} (h : ∀ e, (𝔟.b e).mapEnd f ≤ 𝔟'.b e) (p : K × K) :
    (𝔟.fib p).mapEnd f ≤ 𝔟'.fib p := by
  rw [Subbundle₂.fib, FiniteLengthSystem.mapEnd_iSup]
  exact iSup_mono fun e => (mapEnd_map f _ _).trans_le (Sub.map_mono _ (h e))

theorem mobius_le_iff (γ : GL (Fin 2) K) {𝔟 𝔟' : Subbundle₂ M} : 𝔟.subbundleMobius γ ≤ 𝔟' ↔ 𝔟 ≤ 𝔟'.subbundleMobius γ⁻¹ :=
  forall_congr' fun e => map_le_iff.trans (by
    change _ ↔ _ ≤ (𝔟'.b e).map _
    rw [SaturatedFamilies.map_formMat, inv_inv])

variable [Infinite K]

theorem harderNarasimhan_shift {D : Data M k} {D' : Data M k'} {q : ℤ} (hG : ∀ n, D'.Gam n = D.Gam n)
    (hR : (D'.RR : ℤ) = D.RR + q) (a : ℝ) : D'.hn.step (a + q) = D.hn.step a := by
  have idx : D'.idx (a + q) = D.idx a := by
    rw [Data.idx, Data.idx, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.labelWordSubbundle (D'.idx (a + q)) = D.labelWordSubbundle (D.idx a)
  rw [idx, labelWordSubbundle_congr (hG _)]

theorem labelWordSubbundle_mobius {D D' : Data M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.labelWordSubbundle e = (D.labelWordSubbundle e).subbundleMobius γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [mobius_le_iff, labelWordSubbundle_le_iff, labelWordSubbundle_le_iff, Gamma_mobius γ hg hz hR, map_le_iff]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [SaturatedFamilies.map_formMat, inv_inv]

theorem hFam_mapEnd {f : M.toPP.defEnd} {D D' : Data M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.hFam e e').mapEnd f ≤ D'.hFam e e' :=
  (gc_mapEnd f).l_le (D.labelWordSubbundle_le (𝔟 := comapSubbundle f (D'.labelWordSubbundle e))
    ((gc_mapEnd f).le_u ((Gam_mapEnd hg hR hz e).trans (D'.Gam_le_hFam le_rfl))) e')

theorem hnCurve_mapEnd_le {f : M.toPP.defEnd} {D D' : Data M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.hn.step a).b e).mapEnd f ≤ (D'.hn.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_common_range D D'
  rw [← hnCurve_step_setRange D R h, ← hnCurve_step_setRange D' R h']
  exact hFam_mapEnd (D := withRanges D R h) (D' := withRanges D' R h') hg rfl hz _ e

end RangeChange
end HarderNarasimhan
end AbcFoundations
