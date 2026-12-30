module

public import AbcConjecture.Foundations.WittJets.LevelOperators.GeneralLinear

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.PlaneCurves
open AbcFoundations.JetTheory
variable {p m a b : ℕ}

def kv (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem planeWeight_apply (h : a ≠ b) (l : ℕ) : kv a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [kv, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem weightSpace_planeWeight (h : a ≠ b) : onW p m (kv a b) 1 = .span _ {eA a, eA b} := by
  have : {l | kv a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, planeWeight_apply h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [onW, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem span_singleton_neg₂ (v : AA p m) : sp (-v) = sp v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem span_singleton_unit_smul {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : AA p m) : sp (n • u • v) = sp (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem fg_planeModule (i : ℕ) (s : ZMod (p ^ (m + 1))) : (ph i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem fg_pair (v w : AA p m) : (Submodule.span _ {v, w} : Sm p m).FG := Submodule.fg_span (Set.toFinite _)
theorem planeModule_le (i : ℕ) (s : ZMod (p ^ (m + 1))) : ph i a b s ≤ .span _ {eA a, eA b} := by
  have ha : eA a ∈ (.span _ {eA a, eA b} : Sm p m) := Submodule.subset_span (by simp)
  have hb : eA b ∈ (.span _ {eA a, eA b} : Sm p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem slopeSubmodule_eq_planeModule {g : FinitaryGLZModPow p m} (h₀ : JetTheory.fr g 0 = eA a) (h₁ : JetTheory.fr g 1 = eA b) (s : ZMod (p ^ (m + 1))) :
    slopeSubmodule g s = ph 0 a b s := by
  rw [slopeSubmodule, ph, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem hyp_sup_plane [Fact p.Prime] : hyp 1 a ⊔ .span _ {eA a, eA b} = (⊤ : Sm p m) :=
  top_le_iff.1 ((isCompl_hyp (1 : FinitaryGLZModPow p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [fr_one])) _))
theorem hyp_inf_plane [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {eA a, eA b} = (sp (eA b) : Sm p m) := by
  have le : (sp (eA b) : Sm p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_hyp.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← fr_one a, (isCompl_hyp (1 : FinitaryGLZModPow p m) a).inf_eq_bot, sup_bot_eq]

theorem mv_diagUnit_ph (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    mv (diagonalUnit₅ b u) (ph i a b s) = ph i a b (s * u.1) := by
  rw [ph, ph, mv, Submodule.map_sup, ← mv, ← mv, map_span_singleton₂, map_span_singleton₂, map_nsmul, map_nsmul, map_add, map_smul, diagUnit_apply_eA_self,
    diagUnit_apply_eA_of_ne u h, span_singleton_unit_smul u.isUnit, smul_smul]

def gOne (p m a b : ℕ) : FinitaryGLZModPow p m := basisShear a (eA b) * diagonalUnit₅ b (-1)
theorem gOne_X (h : a ≠ b) : (gOne p m a b).1 (eA a) = eA a + eA b := by
  rw [gOne, FinitaryGeneralLinear.mul_apply, diagUnit_apply_eA_of_ne _ h, shear_apply_eA_self, Finsupp.erase_single_ne h]
theorem gOne_Y (h : a ≠ b) : (gOne p m a b).1 (eA b) = -eA b := by
  rw [gOne, FinitaryGeneralLinear.mul_apply, diagUnit_apply_eA_self, map_smul, shear_apply_eA_of_ne _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem map_gOne_planeModule (h : a ≠ b) : mv (gOne p m a b) (ph 0 a b 1) = ph 0 a b 0 := by
  rw [ph, ph, mv, Submodule.map_sup, ← mv, ← mv, map_span_singleton₂, map_span_singleton₂, map_nsmul, map_nsmul, map_add, map_smul, gOne_X h,
    gOne_Y h, smul_neg (p ^ (0 + 1)), span_singleton_neg₂, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem grMap_gOne (h : a ≠ b) : GrMap (gOne p m a b) (kv a b) (kv a b) := by
  refine (grMap_basisShear ?_).mul (grMap_diagonalUnit _ b _)
  rw [Finsupp.erase_single_ne h, planeWeight_apply h a, ite_eq_left (by simp), weightSpace_planeWeight h]
  exact Submodule.subset_span (by simp)

end AbcFoundations.WittJets.PlaneCurves
