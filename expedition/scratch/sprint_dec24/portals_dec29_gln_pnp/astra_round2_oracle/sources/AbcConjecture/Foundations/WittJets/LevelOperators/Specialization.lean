module

public import AbcConjecture.Foundations.WittJets.LevelOperators.ProductFormula
public import AbcConjecture.Foundations.WittJets.LevelOperators.InitialParts
import AbcConjecture.Foundations.WittJets.LevelOperators.CoordinateProjection.Projection

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
open Classical in
def psi (D : ℕ) : AA p m → List (AA p m × Kb p) → (End Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then psi D v 𝔴 else
      ((X.lv v).tor p D (Units.mk0 _ h))⁻¹ * (X.lv (v + l.1)).tor p D (Units.mk0 _ h) * psi D (v + l.1) 𝔴
open Classical in
def _root_.AbcFoundations.WittJets.tot (𝔴 : List (AA p m × Kb p)) : AA p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem psi_cons_zero (D : ℕ) (v : AA p m) {l : AA p m × Kb p} (h : l.2 = 0) (𝔴 : List (AA p m × Kb p)) :
    X.psi D v (l :: 𝔴) = X.psi D v 𝔴 := dite_eq_left h
private theorem psi_cons_ne (D : ℕ) (v : AA p m) {l : AA p m × Kb p} (h : l.2 ≠ 0) (𝔴 : List (AA p m × Kb p)) :
    X.psi D v (l :: 𝔴) = ((X.lv v).tor p D (Units.mk0 _ h))⁻¹ * (X.lv (v + l.1)).tor p D (Units.mk0 _ h) *
      X.psi D (v + l.1) 𝔴 := dite_eq_right h
private theorem tot_cons_zero {l : AA p m × Kb p} (h : l.2 = 0) (𝔴 : List (AA p m × Kb p)) :
    tot (l :: 𝔴) = tot 𝔴 := by simp [tot, h]
private theorem tot_cons_ne {l : AA p m × Kb p} (h : l.2 ≠ 0) (𝔴 : List (AA p m × Kb p)) :
    tot (l :: 𝔴) = l.1 + tot 𝔴 := by simp [tot, h]
private theorem listPoint_cons (D : ℕ) (l : AA p m × Kb p) (𝔴 : List (AA p m × Kb p)) :
    X.pw D (l :: 𝔴) = X.gam 0 l.1 D l.2 • X.pw D 𝔴 := by
  rw [pw, pw, ← mul_smul, gw, gw, List.map_cons, List.prod_cons]

private theorem mul_gam (D : ℕ) (v w : AA p m) {t : Kb p} (h : t ≠ 0) : X.a (basisShear 0 v) * X.gam 0 w D t =
    ofUnit (((X.lv v).tor p D (Units.mk0 _ h))⁻¹ * (X.lv (v + w)).tor p D (Units.mk0 _ h)) * X.a (basisShear 0 (v + w)) := by
  rw [gam, dite_eq_right h, ← map_inv ((X.nl 0).tor p D), ← mul_assoc, ← mul_assoc, X.a_mul_tor,
    mul_assoc _ (X.a (basisShear 0 v)), ← map_mul X.a, ← basisShear_add, mul_assoc, X.a_mul_tor, mvL_shear_nl_zero, mvL_shear_nl_zero, map_inv,
    map_mul ofUnit, mul_assoc]

theorem shear_smul_pw_eq_psi_smul_lv_up (D : ℕ) (v : AA p m) (𝔴 : List (AA p m × Kb p)) :
    X.a (basisShear 0 v) • X.pw D 𝔴 = ofUnit (X.psi D v 𝔴) • (X.lv (v + tot 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (basisShear 0 v) • (1 : ValuePreservingAut _) • X.ζ (sp (eA 0)) = ofUnit 1 • (X.lv (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, shear_smul_zeta_eq_lv_up]
  | cons l 𝔴 ih =>
    rw [listPoint_cons]
    by_cases h : l.2 = 0
    · rw [psi_cons_zero X D v h, tot_cons_zero h, h, gam_zero, one_smul, ih]
    · rw [psi_cons_ne X D v h, tot_cons_ne h, ← mul_smul, mul_gam X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem listPoint_eq (D : ℕ) (𝔴 : List (AA p m × Kb p)) :
    X.pw D 𝔴 = ofUnit (X.psi D 0 𝔴) • (X.lv (tot 𝔴)).up := by
  have h := X.shear_smul_pw_eq_psi_smul_lv_up D 0 𝔴
  rwa [basisShear_zero, map_one, one_smul, zero_add] at h

private theorem tot_mem {W : Sm p m} {𝔴 : List (AA p m × Kb p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : tot 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem overOp_psi {𝒩 : Set (Sm p m)} {W : Sm p m} (hW : ∀ u ∈ W, sp (eA 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (AA p m × Kb p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : AA p m} (hv : v ∈ W) :
    X.OverOp 𝒩 (X.psi D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.OverOp 𝒩 ((X.lv u).tor p D t).1 := fun u hu t =>
    OverOp.fn (N := X.lv u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact OverOp.one
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hv (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [psi_cons_zero X D v h0]; exact ih hv
    · rw [psi_cons_ne X D v h0]; exact ((tor v hv _).inv.mul (tor _ hl _)).mul (ih hl)

theorem over_listPoint {𝒩 : Set (Sm p m)} {W : Sm p m} (hW : ∀ u ∈ W, sp (eA 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (AA p m × Kb p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.pw D 𝔴) := by
  rw [listPoint_eq]
  exact Over.unit (overOp_psi X hW hH D h (zero_mem _)) (Over.zeta (hW _ (tot_mem h)))

section In
variable {π : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m}

private theorem tot_map (𝔴 : List (AA p m × Kb p)) : tot (𝔴.map fun l => (π l.1, l.2)) = π (tot 𝔴) := by
  rw [tot, tot, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem initialUnitTendsto_psi (hπ : IsPrj π) (D : ℕ) (v : AA p m) (𝔴 : List (AA p m × Kb p)) :
    (X.lvC hπ).InitialUnitTendsto (X.psi D v 𝔴) (X.psi D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .one
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [psi_cons_zero X D v h, psi_cons_zero X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [psi_cons_ne X D v h, psi_cons_ne X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.initialUnitTendsto_torus hπ v D _).inv.mul (X.initialUnitTendsto_torus hπ _ D _)).mul (ih _)

private theorem initialStepsTendsto_listPoint (hπ : IsPrj π) (D : ℕ) (𝔴 : List (AA p m × Kb p)) :
    (X.lvC hπ).InitialStepsTendsto (X.pw D 𝔴) (X.pw D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := initialUnitTendsto_psi X hπ D 0 𝔴
  rw [map_zero] at h
  rw [listPoint_eq, listPoint_eq, tot_map]
  exact .unit h.1 h.2 (X.initialStepsTendsto_up hπ _)

private def names (z : List ((AA p m × (ι → Kb p)) × ℕ)) : List (ℕ × (ι → Kb p)) := z.map fun q => (q.2, q.1.2)

private theorem convF_wordProduct (hπ : IsPrj π) {z : List ((AA p m × (ι → Kb p)) × ℕ)}
    (hz : ∀ q ∈ z, π (eA q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.lvC hπ).InitialStepsTendsto (X.pf (basisWord p m (names z)) D i) (X.pf (z.map Prod.fst) D i) := by
  have e : ((basisWord p m (names z)).at i).map (fun l => (π l.1, l.2)) =
      (WittWord.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [WittWord.at, basisWord, names, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := initialStepsTendsto_listPoint X hπ D ((basisWord p m (names z)).at i)
  rwa [e, pw_map_erase_zero] at h
end In

omit [Fact p.Prime] in
private theorem map_fst_map_swap_eq_map_snd {β : Type} (z : List ((AA p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem names_ne_zero {z : List ((AA p m × (ι → Kb p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ names z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem wordProduct_sim_of_perm {𝔴 𝔴' : WittWord p m ι} (h : 𝔴.Perm 𝔴') : Sim p (X.pf 𝔴) (X.pf 𝔴') := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_nodup_indices_projection_eq_erase 𝔴
  obtain ⟨z', e, rfl⟩ := exists_perm_map Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.wordProduct_basisWord_sim_of_perm (𝔞 := names z) (𝔞' := names z') (map_fst_map_swap_eq_map_snd z ▸ nd) (names_ne_zero fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => Lvl.near_of_conv (convF_wordProduct X hπ (fun q hq => (hz q hq).2) D i)
    (convF_wordProduct X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem wordProduct_levelFixed (𝔴 : WittWord p m ι) : FamilyLevelFixedProperty (X.nl 0) p (X.pf 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_nodup_indices_projection_eq_erase 𝔴
  obtain ⟨c, hc⟩ := X.wordProduct_basisWord_levelFixed (𝔞 := names z) (map_fst_map_swap_eq_map_snd z ▸ nd) (names_ne_zero fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.conv_fn hπ 0 f
  rw [map_zero, X.level_zero_eq_nameLevel] at hφ
  have hx := convF_wordProduct X hπ (fun q hq => (hz q hq).2) D i
  exact Lvl.shifts_of_conv hφ hx hx (hD i f hf hp)
end ExactModuleSystem

end AbcFoundations.WittJets
