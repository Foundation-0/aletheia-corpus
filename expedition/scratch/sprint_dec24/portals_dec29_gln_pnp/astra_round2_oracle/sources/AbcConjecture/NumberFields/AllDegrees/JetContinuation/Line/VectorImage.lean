import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace MoveVecFacts
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem moveVec_eq_linearCombination (g : FinitaryGLZModPow p m) (v : WittVec p) :
    moveVec g v = Finsupp.linearCombination (Witt p) (fun l => liftVec (g.1 (eA l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem moveVec_apply_eq_zero (g : FinitaryGLZModPow p m) (v : WittVec p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (eA l) i = 0) : moveVec g v i = 0 := by
  unfold moveVec
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [liftVec, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem apply_zero_of_mem_hyp {a : AA p m} (ha : a ∈ WittJets.hyp (1 : FinitaryGLZModPow p m) 0) : a 0 = 0 := by
  have hle : WittJets.hyp (1 : FinitaryGLZModPow p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def castResidue (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* Kb p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (Kb p)

def residue : WittVec p →+ (ℕ →₀ Kb p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := Kb p)).toAddMonoidHom

def reduce (g : FinitaryGLZModPow p m) : (ℕ →₀ Kb p) →ₗ[Kb p] (ℕ →₀ Kb p) :=
  Finsupp.linearCombination (Kb p) fun l => (g.1 (eA l)).mapRange (castResidue p m) (map_zero _)

theorem constantCoeff_natCast_val (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : Witt p)) = castResidue p m x := by
  rw [map_natCast, castResidue, ZMod.castHom_apply, ZMod.natCast_val]

theorem residue_smul_liftVec (x : Witt p) (a : AA p m) :
    residue (x • liftVec a) = WittVector.constantCoeff x • a.mapRange (castResidue p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : Witt p)) = WittVector.constantCoeff x * castResidue p m (a i)
  rw [map_mul, constantCoeff_natCast_val]

theorem residue_moveVec (g : FinitaryGLZModPow p m) (v : WittVec p) : residue (moveVec g v) = reduce g (residue v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [moveVec_eq_linearCombination]
  | add v w hv hw =>
    rw [moveVec_eq_linearCombination, map_add, ← moveVec_eq_linearCombination,
      ← moveVec_eq_linearCombination, map_add, hv, hw, map_add, map_add]
  | single l x =>
    rw [moveVec, Finsupp.sum_single_index (by rw [zero_smul]), residue_smul_liftVec]
    simp [residue, reduce, Finsupp.linearCombination_single]

theorem reduce_mapRange (g : FinitaryGLZModPow p m) (a : AA p m) :
    reduce g (a.mapRange (castResidue p m) (map_zero _)) = (g.1 a).mapRange (castResidue p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hsingle : (Finsupp.single l r : AA p m) = r • eA l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hsingle, map_smul]
    ext i
    simp

theorem reduce_injective (g : FinitaryGLZModPow p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hback : (g⁻¹).1 (g.1 (eA l)) = eA l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hsingle : reduce g (Finsupp.single l b) = b • (g.1 (eA l)).mapRange (castResidue p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hsingle, map_smul, reduce_mapRange, hback, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem isUnit_iff_constantCoeff_ne_zero (x : Witt p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem unimodular_moveVec (g : FinitaryGLZModPow p m) {v : WittVec p} (hv : v.Unimodular) : (moveVec g v).Unimodular := by
  obtain ⟨l, hl⟩ := hv
  have hne : residue v ≠ 0 := fun h =>
    (isUnit_iff_constantCoeff_ne_zero _).1 hl (by simpa [residue] using DFunLike.congr_fun h l)
  have hne' : residue (moveVec g v) ≠ 0 := by
    rw [residue_moveVec]
    exact fun h => hne (reduce_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnit_iff_constantCoeff_ne_zero _).2 (by simpa [residue] using hi)⟩

end MoveVecFacts

open MoveVecFacts in
theorem moveVecFacts : MoveVecFacts := by
  intro p _ m g v i hv0 _ hmv hv
  refine ⟨moveVec_apply_eq_zero g v 0 fun l hl => ?_, unimodular_moveVec g hv,
    moveVec_apply_eq_zero g v i, fun c => ?_⟩
  · have hl0 : l ≠ 0 := by
      rintro rfl
      exact hl hv0
    have hmem : eA l ∈ WittJets.hyp (1 : FinitaryGLZModPow p m) 0 := Submodule.subset_span ⟨l, hl0, rfl⟩
    refine apply_zero_of_mem_hyp ?_
    rw [← hmv]
    exact Submodule.mem_map_of_mem hmem
  · simp only [moveVec_eq_linearCombination, map_smul]

end AbcNumberFields.DegreeFree.Continued.Line
