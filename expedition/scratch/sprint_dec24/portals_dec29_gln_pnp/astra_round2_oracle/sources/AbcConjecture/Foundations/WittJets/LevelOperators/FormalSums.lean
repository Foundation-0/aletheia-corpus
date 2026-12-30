module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Specialization
public import AbcConjecture.Foundations.WittJets.LevelOperators.CuntzDeninger
import AbcConjecture.Foundations.WittJets.LevelOperators.LevelCommutant.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

abbrev FormalSum (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → Kb p) →₀ AA p m
def fs (𝔴 : WittWord p m ι) : FormalSum p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def wd (x : FormalSum p m ι) : WittWord p m ι := x.support.toList.map fun t => (x t, t)
def sm (χ : IntMonoidRing (ι → Kb p)) (w : AA p m) : FormalSum p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem fs_wd (x : FormalSum p m ι) : fs (wd x) = x := by
  rw [fs, wd, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem fs_append (𝔴 𝔴' : WittWord p m ι) : fs (𝔴 ++ 𝔴') = fs 𝔴 + fs 𝔴' := by simp [fs]
theorem formalSmul_add (χ χ' : IntMonoidRing (ι → Kb p)) (w : AA p m) : sm (χ + χ') w = sm χ w + sm χ' w := by
  ext1 t
  simp [sm, add_smul]
theorem formalSmul_neg (χ : IntMonoidRing (ι → Kb p)) (w : AA p m) : sm (-χ) w = -sm χ w := by
  ext1 t
  simp [sm]
theorem formalSmul_zero (w : AA p m) : sm (0 : IntMonoidRing (ι → Kb p)) w = 0 := by simp [sm]
theorem sm_zsmul_br_eq_single (z : ℤ) (t : ι → Kb p) (w : AA p m) : sm (z • br t) w = Finsupp.single t (z • w) := by
  simp [sm, br]
theorem fs_cons (l : AA p m × (ι → Kb p)) (𝔴 : WittWord p m ι) : fs (l :: 𝔴) = Finsupp.single l.2 l.1 + fs 𝔴 := by
  simp [fs]
theorem formalSmul_apply (χ : IntMonoidRing (ι → Kb p)) (w : AA p m) (t : ι → Kb p) : sm χ w t = χ.coeff t • w := rfl
theorem sm_br_mul_eq_mapDomain (s : ι → Kb p) (χ : IntMonoidRing (ι → Kb p)) (w : AA p m) :
    sm (br s * χ) w = (sm χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [formalSmul_zero]
  | add χ χ' h h' => rw [mul_add, formalSmul_add, formalSmul_add, Finsupp.mapDomain_add, h, h']
  | single t z => simp [sm, br, MonoidAlgebra.single_mul_single]
theorem mem_wd {x : FormalSum p m ι} {l : AA p m × (ι → Kb p)} (h : l ∈ wd x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem sm_eA_add_apply_eq_zero_of_ne {a b : ℕ} (hab : a ≠ b) (χ : IntMonoidRing (ι → Kb p)) {y : FormalSum p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → Kb p) : (sm χ (eA b) + y : FormalSum p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, formalSmul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem fs_map_mul (s : ι → Kb p) (𝔴 : WittWord p m ι) :
    fs (𝔴.map fun l => (l.1, s * l.2)) = (fs 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [fs]
  | cons l 𝔴 ih => rw [List.map_cons, fs_cons, fs_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def car (a b : ℕ) : FormalSum p m ι →+ FormalSum p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (eA b : AA p m)).toAddMonoidHom
private theorem car_apply_eq_smul_eA (a b : ℕ) (x : FormalSum p m ι) (t : ι → Kb p) : car a b x t = x t a • eA b := rfl
private theorem fs_flatMap (a b : ℕ) (s : ι → Kb p) (𝔴 : WittWord p m ι) :
    fs (𝔴.flatMap fun l => [l, (l.1 a • eA b, s * l.2)]) = fs 𝔴 + (car a b (fs 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [fs]
  | cons l 𝔴 ih =>
    have h : car a b (Finsupp.single l.2 l.1 : FormalSum p m ι) = Finsupp.single l.2 (l.1 a • eA b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, fs_append, ih, fs_cons, fs_cons, fs_cons, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show fs ([] : WittWord p m ι) = 0 from rfl]
    abel

namespace ExactModuleSystem
private theorem wordProduct_word_sim_cons_erase (x : FormalSum p m ι) (t : ι → Kb p) :
    Sim p (X.pf (wd x)) (X.pf ((x t, t) :: wd (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine Sim.of_eq fun D i => ?_
    rw [wordPoint_cons, ht, gam_zero_left, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : wd (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [wd, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, wd]
    refine X.wordProduct_sim_of_perm (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem wordProduct_sim_word_formalSum (𝔴 : WittWord p m ι) : Sim p (X.pf 𝔴) (X.pf (wd (fs 𝔴))) := by
  induction 𝔴 with
  | nil => exact Sim.of_eq fun D i => by simp [fs, wd]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.wordProduct_word_sim_cons_erase (fs 𝔴) l.2)).smul fun D i => X.gam 0 l.1 D (l.2 i)
    refine ((Sim.of_eq fun D i => X.wordPoint_cons l 𝔴 D i).trans h).trans
      ((Sim.of_eq fun D i => ?_).trans (X.wordProduct_word_sim_cons_erase (fs (l :: 𝔴)) l.2).symm)
    rw [fs_cons, wordPoint_cons, wordPoint_cons, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, gam_add, mul_smul]
theorem wordProduct_sim_of_formalSum_eq {𝔴 𝔴' : WittWord p m ι} (h : fs 𝔴 = fs 𝔴') : Sim p (X.pf 𝔴) (X.pf 𝔴') :=
  (X.wordProduct_sim_word_formalSum 𝔴).trans (h ▸ (X.wordProduct_sim_word_formalSum 𝔴').symm)
def gx (x : FormalSum p m ι) : ℕ → ι → ValuePreservingAut (Ω.Sub Unit) := X.gf (wd x)
def px (x : FormalSum p m ι) : ℕ → ι → Ω.F := X.pf (wd x)
theorem wordProduct_sim_formalSumProduct (𝔴 : WittWord p m ι) : Sim p (X.pf 𝔴) (X.px (fs 𝔴)) := X.wordProduct_sim_of_formalSum_eq (fs_wd _).symm
theorem formalPoint_zero (D : ℕ) (i : ι) : X.px (0 : FormalSum p m ι) D i = X.ζ (sp (eA 0)) := by
  simp [px, wd, wordProduct_nil]
theorem gf_smul_px_sim_px_formalSum_add (𝔴 : WittWord p m ι) (x : FormalSum p m ι) : Sim p (fun D i => X.gf 𝔴 D i • X.px x D i) (X.px (fs 𝔴 + x)) :=
  (Sim.of_eq fun D i => (X.wordProduct_append 𝔴 (wd x) D i).symm).trans (X.wordProduct_sim_of_formalSum_eq (by rw [fs_append, fs_wd, fs_wd]))
theorem gx_smul_px_sim_px_add (x y : FormalSum p m ι) : Sim p (fun D i => X.gx x D i • X.px y D i) (X.px (x + y)) := by
  simpa only [fs_wd, gx] using X.gf_smul_px_sim_px_formalSum_add (wd x) y
theorem gx_smul_zeta_of_le_hyperplane (x : FormalSum p m ι) (D : ℕ) (i : ι) {N : Sm p m} (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 0) :
    X.gx x D i • X.ζ N = X.ζ N := by
  rw [gx]
  induction wd x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [gf_cons_eq_gam_mul, mul_smul, ih, X.gam_zeta 0 _ D _ h hN]
theorem formalPoint_single_one (w : AA p m) : Sim p (X.px (Finsupp.single (1 : ι → Kb p) w)) fun _ _ => (X.lv w).up := by
  have h : fs [(w, (1 : ι → Kb p))] = Finsupp.single 1 w := by simp [fs]
  refine (h ▸ (X.wordProduct_sim_formalSumProduct [(w, 1)]).symm).trans (Sim.of_eq fun D i => ?_)
  have h1 : Units.mk0 (1 : Kb p) one_ne_zero = 1 := Units.ext rfl
  rw [wordPoint_cons, wordProduct_nil]
  change X.gam 0 w D 1 • _ = _
  rw [gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.a_zeta _ (isAdmissibleModule_span _), map_span_singleton₂, basisShear_apply, Finsupp.single_eq_same, one_smul]
  rfl
theorem over_formalPoint {𝒩 : Set (Sm p m)} {W : Sm p m} (hW : ∀ u ∈ W, sp (eA 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : FormalSum p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.px x D i) := by
  refine X.over_listPoint hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact mem_wd hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : IntMonoidRing (ι → Kb p)) {y : FormalSum p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem torus_smul_px_sim_px_sm_br_mul (r : ι → (Kb p)ˣ) : Sim p (fun D i => ofUnit ((X.nl a).tor p D (r i)) • X.px (sm χ (eA a) + y) D i)
    (X.px (sm (br (fun i => (r i : Kb p)) * χ) (eA a) + y)) := by
  have c₁ : ∀ D i, CommutesWithLevel (X.wl (Finsupp.single 0 1 + Finsupp.single a 1)) (X.gx (sm χ (eA a)) D i) :=
    X.commutesWithLevel_gf_of_weight_eq fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [mem_wd hx, formalSmul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, CommutesWithLevel (X.nl a) (X.gx y D i) := X.commutesWithLevel_gf_of_weight_eq fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [mem_wd hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : FamilyLevelFixedProperty (X.nl 0) p (X.px y) := X.wordProduct_levelFixed _
  have yₐ : FamilyLevelFixedProperty (X.nl a) p (X.px y) :=
    (FamilyLevelFixedProperty.of_keeps fun _ _ => X.weightedLevel_keeps_zeta_of_homog (isAdmissibleModule_span (eA 0)) (homog_span_basis _ 0)).smul_of_commutesWithLevel c₂
  have fix : ∀ D i, ofUnit ((X.nl a).tor p D (r i)) • X.px y D i = X.px y D i := fun D i => by
    rw [px, wordPoint_eq, ← mul_smul, ← gx, ← (c₂ D i).mul_tor, mul_smul, nl, tor_zeta]
  have q₀ := (X.wordProduct_levelFixed (wd (sm χ (eA a) + y))).sim (X.gx_smul_px_sim_px_add _ y).symm
  have qₐ := familyLevelFixedProperty_weightLevel_add ((familyLevelFixedProperty_weightLevel_add y₀ yₐ).smul_of_commutesWithLevel c₁) (familyLevelFixedProperty_weightLevel_neg q₀)
  rw [add_neg_cancel_comm] at qₐ
  have s₁ := ((sim_tor_add q₀ qₐ r).smul fun D i => ofUnit ((X.nl 0).tor p D (r i))⁻¹).symm
  have s₂ := (sim_tor_add y₀ yₐ r).smul fun D i => ofUnit ((X.nl 0).tor p D (r i))⁻¹ * X.gx (sm χ (eA a)) D i
  have s₃ := X.gf_smul_px_sim_px_formalSum_add ((wd (sm χ (eA a))).map fun x => (x.1, (fun i => (r i : Kb p)) * x.2)) y
  rw [fs_map_mul, fs_wd, ← sm_br_mul_eq_mapDomain] at s₃
  refine ((X.gx_smul_px_sim_px_add _ y).symm.smul _).trans (((Sim.of_eq fun D i => ?_).trans s₁).trans
    (((Sim.of_eq fun D i => ?_).trans s₂).trans ((Sim.of_eq fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.gx _ D i), ← (c₁ D i).mul_tor, mul_smul]
  · rw [map_mul, mul_smul (ofUnit _) (ofUnit _), ← X.torus_conj_wordElement, mul_smul _ (ofUnit _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem gamma_smul_formalPoint (hb : b ≠ 0) (hab : a ≠ b) (s : ι → Kb p) :
    Sim p (fun D i => X.gam a (eA b) D (s i) • X.px (sm χ (eA a) + y) D i)
      (X.px (sm χ (eA a) + (sm (br s * χ) (eA b) + y))) := by
  classical
  let r : ι → (Kb p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → Kb p := fun i => if s i = 0 then 0 else 1
  let g : ι → ValuePreservingAut (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (basisShear a (eA b))
  have hs : br ε * br (fun i => (r i : Kb p)) = br s := by
    rw [br, br, MonoidAlgebra.single_mul_single, one_mul, br]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.gam a (eA b) D (s i) =
      (ofUnit ((X.nl a).tor p D (r i)))⁻¹ * g i * ofUnit ((X.nl a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [gam, r, g, h]
  have hy' := sm_eA_add_apply_eq_zero_of_ne hab (br s * χ) hy
  set χ' := br (fun i => (r i : Kb p)) * χ with hχ'
  have hc : car a b (sm χ' (eA a) + y) = sm χ' (eA b) := by
    ext1 t
    rw [car_apply_eq_smul_eA, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, formalSmul_apply, formalSmul_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.torus_smul_px_sim_px_sm_br_mul ha χ hy r).smul fun _ i => g i
  have s₂ := X.wordProduct_sim_formalSumProduct ((wd (sm χ' (eA a) + y)).flatMap fun l => [l, (l.1 a • eA b, ε * l.2)])
  rw [fs_flatMap, fs_wd, hc, ← sm_br_mul_eq_mapDomain, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((Sim.of_eq fun D i => X.shear_word_product_formula ha hb hab s _ D i).trans s₂)).trans (X.torus_smul_px_sim_px_sm_br_mul ha χ hy' r).symm
  refine (Sim.of_eq fun D i => ?_).trans ((s₃.smul fun D i => (ofUnit ((X.nl a).tor p D (r i)))⁻¹).trans
    (Sim.of_eq fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem gamma_inv_smul_formalPoint (hb : b ≠ 0) (hab : a ≠ b) (s : ι → Kb p) :
    Sim p (fun D i => (X.gam a (eA b) D (s i))⁻¹ • X.px (sm χ (eA a) + y) D i)
      (X.px (sm χ (eA a) + (sm (-(br s * χ)) (eA b) + y))) := by
  have hy' := sm_eA_add_apply_eq_zero_of_ne hab (-(br s * χ)) hy
  have h := X.gamma_smul_formalPoint ha χ hy' hb hab s
  rw [formalSmul_neg, add_neg_cancel_left, ← formalSmul_neg] at h
  exact (h.smul fun D i => (X.gam a (eA b) D (s i))⁻¹).symm.trans (Sim.of_eq fun D i => inv_smul_smul _ _)
end ExactModuleSystem

end AbcFoundations.WittJets
