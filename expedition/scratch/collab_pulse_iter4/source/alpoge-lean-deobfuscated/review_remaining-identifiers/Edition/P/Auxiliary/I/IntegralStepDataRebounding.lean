/- Reading edition
Studies data families of matrices and filtrations with integer-jump steps, showing that
any two such families admit common bounds and that enlarging the bounds leaves the shifted
products and support filtration unchanged.
-/

module
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.F.FilteredWindowShiftRelations
import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundedSubmoduleSystem
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k k' : ℕ}

def component2 (D : Data2 M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotone_shifted_step (D : Data2 M k) (v : Fin k) : Monotone (component2 D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem mem_sections_iff_forall {D : Data2 M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.sectionSubmodule e).1 ↔ ∀ v, x ∈ (filteredWindow (D.g v) (component2 D v) e).1 :=
  FiniteRankModel.mem_iInf_of_finite (S := fun v => filteredWindow (D.g v) (component2 D v) e)

def withBounds (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStep (D.z v) (R v)) :
    Data2 M k := { D with R := R, int := h }

theorem ext_of_fields_eq {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem is_integer_step_mono {N : FiniteRankModel.{0} K} {z : N.F} {R R' : ℕ} (h : IsIntegerStep z R) (hR : R ≤ R') :
    IsIntegerStep z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem exists_common_bounds {N : FiniteRankModel.{0} K} (D : Data2 M k) (D' : Data2 N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsIntegerStep (D.z v) (R v)) ∧ ∀ v, IsIntegerStep (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => is_integer_step_mono (D.int v) (le_max_left _ _),
    fun v => is_integer_step_mono (D'.int v) (le_max_right _ _)⟩

theorem sub_eq_map_of_bound_succ {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (hWitness : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.sectionSubmodule (e + 1) = (D.sectionSubmodule e).map (shiftMatrix (D.g v 0 0) (D.g v 0 1) e) := by
  have hShiftedStepEqOffV : ∀ w ≠ v, component2 D' w = component2 D w := fun w hw' =>
    funext fun j => by simp only [component2, hz, hw w hw']
  have hShiftedStepZeroBot : component2 D' v 0 = ⊥ := by simpa [component2, hz, hWitness] using (D.int v).2.2
  have hvs : ∀ j, component2 D' v (j + 1) = component2 D v j := fun j => by simp [component2, hz, hWitness]
  have hOffVEstimate := fun w (hw' : w ≠ v) => comap_symPowFamily_shiftMatrix (D.det w) (D.pairwise_first_rows_independent hw') (monotone_shifted_step D w) e
  have hAtVEstimate := symPowFamily_cons_bot (g := D.g v) hShiftedStepZeroBot hvs e
  ext x
  rw [mem_sections_iff_forall, mem_map2]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_map2.1 (hAtVEstimate ▸ hg ▸ hx v)
    refine ⟨y, mem_sections_iff_forall.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← hOffVEstimate w hw', mem_comap2]; simpa only [hg, hShiftedStepEqOffV w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [hAtVEstimate]; exact ⟨y, mem_sections_iff_forall.1 hy w, rfl⟩
    · rw [hShiftedStepEqOffV w hw', ← mem_comap2, hOffVEstimate w hw']; exact mem_sections_iff_forall.1 hy w

variable [Infinite K]

theorem generated_le_iff_sub_le {D : Data2 M k} {e : ℕ} {𝔟 : SaturatedFamily M} : D.generatedFamily e ≤ 𝔟 ↔ D.sectionSubmodule e ≤ 𝔟.b e :=
  ⟨fun h => (D.sections_le_saturatedFamily le_rfl).trans (SaturatedFamily.le_iff_pointwise.1 h e), D.generatedFamily_le_of_sections_le⟩

theorem generated_eq_of_sub_eq {D : Data2 M k} {D' : Data2 M k'} {e : ℕ} (h : D'.sectionSubmodule e = D.sectionSubmodule e) :
    D'.generatedFamily e = D.generatedFamily e :=
  le_antisymm (generated_le_iff_sub_le.2 (h ▸ generated_le_iff_sub_le.1 le_rfl))
    (generated_le_iff_sub_le.2 (h ▸ generated_le_iff_sub_le.1 le_rfl))

private theorem step_eq_of_bound_succ {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (hWitness : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.degree2 = D.degree2 + 1) (a : ℝ) :
    D'.supportFiltration.step a = D.supportFiltration.step a := by
  show D'.generatedFamily (D'.stepIndex a) = D.generatedFamily (D.stepIndex a)
  have key : D'.stepIndex a = D.stepIndex a + 1 ∨ (D'.stepIndex a = 0 ∧ D.stepIndex a = 0) := by
    simp only [Data2.stepIndex, hR]; push_cast; omega
  rcases key with hi | ⟨h0, hZero10⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := sub_eq_map_of_bound_succ hg hz hWitness hw (D.stepIndex a)
    refine le_antisymm (generated_le_iff_sub_le.2 ?_) (generated_le_iff_sub_le.2 ?_)
    · rw [hG, map_le_iff_le_comap2, (D.generatedFamily _).sat _ _ _ hl]; exact generated_le_iff_sub_le.1 le_rfl
    · rw [← (D'.generatedFamily _).sat _ _ _ hl, ← map_le_iff_le_comap2, ← hG]; exact generated_le_iff_sub_le.1 le_rfl
  · rw [h0, hZero10]
    exact SaturatedFamily.ext (funext fun e' => (D'.saturatedFamily_zero_eq_bot e').trans (D.saturatedFamily_zero_eq_bot e').symm)

private theorem support_filtration_step_eq_of_le (a : ℝ) {D D' : Data2 M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.supportFiltration.step a = D.supportFiltration.step a := by
  obtain ⟨n, hTotalRadiusEqAdd⟩ : ∃ n, D'.degree2 = D.degree2 + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [ext_of_fields_eq hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne hTotalRadiusEqAdd.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, hWitness⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [Data2.degree2, h] at hTotalRadiusEqAdd; omega
    let D₁ := withBounds D (D.R + Pi.single v 1) fun w => is_integer_step_mono (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.degree2 = D.degree2 + 1 := by simp [D₁, withBounds, Data2.degree2, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, withBounds, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact step_eq_of_bound_succ (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, withBounds])
      (fun w hw => by simp [D₁, withBounds, hw]) e1 a

theorem step_with_bounds (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStep (D.z v) (R v)) (a : ℝ) :
    (withBounds D R h).supportFiltration.step a = D.supportFiltration.step a := by
  let E := withBounds D (fun v => max (D.R v) (R v)) fun v => is_integer_step_mono (D.int v) (le_max_left _ _)
  rw [← support_filtration_step_eq_of_le a (D := withBounds D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    support_filtration_step_eq_of_le a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem eval_with_bounds (D : Data2 M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStep (D.z v) (R v)) (p : K × K) :
    (withBounds D R h).supportFiltration.eval2 p = D.supportFiltration.eval2 p := by
  unfold Data2.supportFiltration; congr 2; exact funext (step_with_bounds D R h)

end BoundedSubmoduleSystem
end LocalModels
end AuxiliaryTheory
