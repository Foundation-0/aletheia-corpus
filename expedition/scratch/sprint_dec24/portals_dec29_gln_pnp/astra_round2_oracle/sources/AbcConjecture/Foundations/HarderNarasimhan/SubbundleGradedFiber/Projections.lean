module

public import AbcConjecture.Foundations.HarderNarasimhan.Contact
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.UnderlyingSubmodule

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def st (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem st_anti (z : M.F) : Antitone (st z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem step_eq_st (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = st z m := by rw [h, st]

theorem st_eq_top {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) {m : ℤ} (hm : m ≤ -R) : st z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem st_eq_bot {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) {m : ℤ} (hm : (R : ℤ) < m) : st z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : Cells M)

def swap : Cells M := ⟨c.z', c.z, c.R, (box_comm _ _).trans c.opp, c.int'⟩

def idem (m : ℤ) : M.toPP.defEnd := c.exists_idem.choose m

def pr (m : ℤ) : M.W →ₗ[K] M.W := (idem c m).1

theorem idem_apply (m : ℤ) (w : M.W) : (idem c m).1 w = pr c m w := rfl

theorem cellProj_cellProj_self (m : ℤ) (w : M.W) : pr c m (pr c m w) = pr c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idem.choose_spec.1 m)) w

theorem cellProj_cellProj_of_ne {l m : ℤ} (h : l ≠ m) (w : M.W) : pr c l (pr c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idem.choose_spec.2.1 l m h)) w

theorem sum_cellProjection (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, pr c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.exists_idem.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem cellProj_mem_inf (m : ℤ) (w : M.W) : pr c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).el := by
  rw [← c.exists_idem.choose_spec.2.2.2.1 m]
  exact mem_elements_mapEnd₂.2 ⟨w, mem_elements_top₂ w, rfl⟩

theorem proj_mem₂ (m : ℤ) (w : M.W) : pr c m w ∈ (st c.z m).el := (cellProj_mem_inf c m w).1

theorem cellProj_mem_step_neg (m : ℤ) (w : M.W) : pr c m w ∈ (st c.z' (-m)).el := by
  rw [← step_eq_st _ (Int.cast_neg m).symm]
  exact (cellProj_mem_inf c m w).2

private theorem cell_le_ker {l m : ℤ} (h : l ≠ m) :
    Sub.mapEnd (c.exists_idem.choose m) (⊤ : M.Sub Unit) ≤ Sub.comapEnd (idem c l) ⊥ := le_of_elements_subset₂ fun _ hw => by
  obtain ⟨v, -, rfl⟩ := mem_elements_mapEnd₂.1 hw
  exact mem_elements_comapEnd.2 (mem_elements_bot₂.2 (cellProj_cellProj_of_ne c h v))

variable {c} {m : ℤ} {w : M.W}

theorem mem_st_iff : w ∈ (st c.z m).el ↔ ∀ l < m, pr c l w = 0 := by
  constructor
  · intro hw l hl
    have : st c.z m ≤ Sub.comapEnd (idem c l) ⊥ :=
      (c.exists_idem.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => cell_le_ker c (hl.trans_le hi).ne)
    exact mem_elements_bot₂.1 (mem_elements_comapEnd.1 (elements_mono₃ this hw))
  · intro h
    rw [← sum_cellProjection c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact elements_mono₃ (st_anti _ hl) (proj_mem₂ c l w)

theorem mem_st'_iff : w ∈ (st c.z' (-m)).el ↔ ∀ l > m, pr c l w = 0 := by
  constructor
  · intro hw l hl
    have : st c.z' (-m) ≤ Sub.comapEnd (idem c l) ⊥ :=
      (step_eq_st _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.exists_idem.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => cell_le_ker c (hi.trans_lt hl).ne')
    exact mem_elements_bot₂.1 (mem_elements_comapEnd.1 (elements_mono₃ this hw))
  · intro h
    rw [← sum_cellProjection c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact elements_mono₃ (st_anti _ (neg_le_neg hl)) (cellProj_mem_step_neg c l w)

theorem eq_of_cellProjection_eq {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → pr c l w = pr c l w') : w = w' := by
  rw [← sum_cellProjection c w, ← sum_cellProjection c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem cellProj_eq_zero_of_lt (h : (c.R : ℤ) < m) (w : M.W) : pr c m w = 0 := by
  simpa only [st_eq_bot c.int h, mem_elements_bot₂] using proj_mem₂ c m w

theorem cellProj_eq_zero_of_gt (h : m < -(c.R : ℤ)) (w : M.W) : pr c m w = 0 := by
  simpa only [st_eq_bot c.int' (lt_neg_of_lt_neg h), mem_elements_bot₂] using cellProj_mem_step_neg c m w

theorem eq_zero_of_mem (h : w ∈ (st c.z (m + 1)).el) (h' : w ∈ (st c.z' (-m)).el) : w = 0 :=
  eq_of_cellProjection_eq fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (mem_st'_iff.1 h' l) fun hl => mem_st_iff.1 h l (by omega)

theorem sub_cellProjection_mem (h : w ∈ (st c.z m).el) : w - pr c m w ∈ (st c.z (m + 1)).el :=
  mem_st_iff.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hne
    · rw [map_sub, cellProj_cellProj_self, sub_self]
    · rw [map_sub, cellProj_cellProj_of_ne c hne, mem_st_iff.1 h l (by omega), sub_self]

theorem sub_cellProjection_mem_opposite (h : w ∈ (st c.z' (-m)).el) : w - pr c m w ∈ (st c.z' (-(m - 1))).el :=
  mem_st'_iff.2 fun l hl => by
    rcases eq_or_ne l m with rfl | hne
    · rw [map_sub, cellProj_cellProj_self, sub_self]
    · rw [map_sub, cellProj_cellProj_of_ne c hne, mem_st'_iff.1 h l (by omega), sub_self]

theorem cellProjection_eq_self (h : w ∈ (st c.z m).el) (h' : w ∈ (st c.z' (-m)).el) : pr c m w = w :=
  (sub_eq_zero.1 (eq_zero_of_mem (sub_cellProjection_mem h) (Submodule.sub_mem _ h' (cellProj_mem_step_neg c m w)))).symm

theorem keepsSub_swap {S : M.Sub Unit} : Fil.KeepsSub (swap c).z (swap c).z' S ↔ Fil.KeepsSub c.z c.z' S := by
  rw [Fil.KeepsSub, Fil.KeepsSub, add_comm]; rfl

theorem grSub_unit (c : Cells M) (S : M.Sub Unit) :
    c.grSub Unit S = ⨆ m : ℤ, ((S ⊓ st c.z m) ⊔ st c.z (m + 1)) ⊓ st c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (directSumSub fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (mem_directSumSub _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [Cells.grSub, one, st, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem cellProj_mem_grSub {S : M.Sub Unit} (h : w ∈ S.el) (h' : w ∈ (st c.z m).el) : pr c m w ∈ (c.grSub Unit S).el := by
  rw [grSub_unit]
  refine elements_mono₃ (le_iSup (fun m => ((S ⊓ st c.z m) ⊔ st c.z (m + 1)) ⊓ st c.z' (-m)) m)
    (mem_elements_inf₂.2 ⟨mem_elements_sup_iff_sub.2 ⟨w, mem_elements_inf₂.2 ⟨h, h'⟩, ?_⟩, cellProj_mem_step_neg c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (sub_cellProjection_mem h')

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
