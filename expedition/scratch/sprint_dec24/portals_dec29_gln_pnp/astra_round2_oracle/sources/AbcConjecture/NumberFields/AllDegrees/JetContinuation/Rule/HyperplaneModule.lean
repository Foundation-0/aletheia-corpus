import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Lemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace HypZeta
open JetTheory LevelFrame SubspacePoints

variable {p m : ℕ}

theorem hyp_inf_low (l : ℕ) : (hyp (1 : FinitaryGLZModPow p m) l ⊓ low p m (l + 1) : Sm p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, CoordinateModules.mem_hyp_one, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem basis_mem_hyperplane {l k : ℕ} (hk : l + 1 ≤ k) : (eA k : AA p m) ∈ hyp (1 : FinitaryGLZModPow p m) l := by
  rw [CoordinateModules.mem_hyp_one]
  simp [Finsupp.single_apply]
  omega

end HypZeta

open JetTheory LevelFrame SubspacePoints HypZeta in
theorem hypZeta : HypZeta := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := fm ι (eA l : AA p m)
  set I₀ := nms (p ^ (m + 1)) ι l
  set B := finsetBoxSum (Finset.range l) fun k => S.co (gam U) lam (m + 1) (fm ι (eA k : AA p m))
  have coE := co_mem S ok.pf (unif_form_basisVector (ι := ι) (m := m) l) lam
  have onE : DependsOn E ({nam p m ι l} : Finset Name) := dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _)
  have bB := normal_and_fix_boxSum_range (fun k => co_mem S ok.pf (unif_form_basisVector (ι := ι) (m := m) k) lam) l
  have fZ := fix_zetaFG (ι := ι) S ok.pf (le_refl (low p m l))
  have union : nms (p ^ (m + 1)) ι (l + 1) = {nam p m ι l} ∪ I₀ := by
    rw [names_succ, Finset.union_comm]
    simp [nmS]
    rfl
  have disj : Disjoint ({nam p m ι l} : Finset Name) I₀ := by
    simpa [nmS] using (disjoint_names_singleton (ι := ι) (p ^ (m + 1)) l).symm
  have sub₀ : I₀ ⊆ nms (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have onZ := (fZ.livesOn (dependsOn_coordinateRestriction₅ _)).mono sub₀
  have onB := (bB.2.livesOn (dependsOn_coordinateRestriction₅ _)).mono sub₀
  have onC := (fix_TI_nms_of_fix_fm_eA (Nat.lt_succ_self l) coE.2).livesOn (dependsOn_coordinateRestriction₅ _)
  have onF := (fix_varFiltration (W := W) ⟨_, dependsOn_coordinateRestriction₅ I₀⟩).livesOn (dependsOn_coordinateRestriction₅ I₀) |>.mono sub₀
  have swap := (N_prod_var (indep_fm_eA_TI_nms (ι := ι) (m := m) l) inInvariantPolarCone_zero₂ coE.1 (by rw [zero_box]; exact coE.1)
    ((cone_fix _).1.zero) coE.2 fZ bB.2).2.2
  rw [zero_box, zero_box] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) l) =
      S.co (gam U) lam (m + 1) E ⊞₂ lam • negCoordinateFiltration W {nam p m ι l} := by
    rw [S.zM_eq_zF_inf_low_box_negV ok (d := l + 1) fun k hk => basis_mem_hyperplane hk, hyp_inf_low, Sys.oppositeZetaLow,
      S.boxSum_complement_eq_erase ok (Nat.lt_succ_self l), range,
      assoc_smul_neg onZ ((cone_livesOn _).1.box _ onC _ onB), swap, low_box_co S ok.pf ok.le l,
      ← assoc_smul_neg onC ((cone_livesOn _).1.smul lam _ onF), ← smul_box, negCoordinateFiltration_eq_box_union disj, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (cone_livesOn _).1.box _ (coE.2.livesOn onE) _ ((cone_livesOn _).1.smul lam _ (CutMap.livesOn_negRestriction _))

end AbcNumberFields.DegreeFree.Continued
