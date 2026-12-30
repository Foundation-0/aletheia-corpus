import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Statement
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.RelationProducts
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.TaylorExpansionModuloGrid

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

open AbcNumberFields.DegreeFree.Calc.RelStage in
theorem relStage [Size] : RelStage := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (TemplateTower ι κ Unit s)) l, 0 ≤ towerIndicator T l := fun T l => by unfold towerIndicator; split_ifs <;> norm_num
  rw [← ev_splitPt_sum (s := s) p ρ B, sum_split _ _ A (fun a => thC k s * N < deg p (towerIndicator (relSide κ)) a)]
  set G := ev (JetTheory.Kb p) (fun _ : κ => n) (splitSum κ n p) (monomial B 1) with hG
  set σ := ev (JetTheory.Kb p) (splitDep κ n) (splitPt (n := n) s p ρ) with hσ
  set y := pointVal (s := s) (k := k) n z ρ pl with hy
  have hdeg : ∀ a ∈ G.support, deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a = deg p 1 B := fun a ha => by
    have e1 : deg p (1 : κ → ℝ) B = deg p (towerIndicator (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [towerIndicator]
    rw [e1, deg_eq_weight (p := p) (dep := splitDep κ n) (n := n) (fun _ => le_rfl) _ a,
      deg_eq_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, splitSum_isobaric p B a ha]
  have hOT : ∀ S : Finset (Mon (splitDep κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ Unit n s) (JetTheory.Kb p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := splitPt_monomial_dLe (s := s) p hn hk ρ hρ a
      rw [hdeg a (hS ha)] at h1
      have h2 := dLe_mul (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_dLt.2 fun b hb => (mem_dLe.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => thC k s * N < deg p (towerIndicator (relSide κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p) (y (.inl ()))
          (towerIndicator (RelationTowers (ι := ι) (φ := Unit) (s := s) κ)) (thC k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, indGt_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2 := (Finset.mem_filter.1 ha).2
    have h1 := splitPt_monomial_zero (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightedDegreeGT p (templateDepth ι κ Unit n s) (JetTheory.Kb p)
        (towerIndicator (RelationTowers (ι := ι) (φ := Unit) (s := s) κ)) (thC k s * N) :=
      mem_dGt.2 fun b hb => ha2.trans_le (mem_dGe.1 h1 b hb)
    have h3 := dGt_mul_dGe h2 (mem_dGe.2 fun b _ => deg_nonneg (hω _) b : A ∈ weightedDegreeGE p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hgrid : ∀ g : ι → Fin (bT ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ thC k s * N < deg p (towerIndicator (relSide κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p) (y (.inr (.inr (i, g))))
          (towerIndicator (StageTowers (ι := ι) (φ := Unit) κ i)) (2 * thC k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    have hsplit : deg p (towerIndicator (Finset.univ : Finset (Bool × κ))) a =
        deg p (towerIndicator (relSide κ)) a + deg p (towerIndicator (errSide κ)) a := by
      rw [← deg_add_weights]; congr 1; funext bc
      rcases bc with ⟨b, c⟩; cases b <;> simp [towerIndicator, relSide, errSide]
    have hE : 2 * thC k s * N < deg p (towerIndicator (errSide κ)) a := by
      have := hdeg a ha1; push Not at ha2; linarith
    have h1 := splitPt_monomial_grid (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ indGt (templateDepth ι κ Unit n s) (JetTheory.Kb p) (y (.inr (.inr (i, g))))
        (towerIndicator (StageTowers (ι := ι) (φ := Unit) κ i)) (2 * thC k s * N) :=
      Submodule.mem_comap.2 (mem_dGt.2 fun b hb => hE.trans_le (mem_dGe.1 h1 b hb))
    have h3 := indGt_mul (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold InWord
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ aWord p (templateDepth ι κ Unit n s) N y (Gam κ n i) ⊔ aWord p (templateDepth ι κ Unit n s) N y (RelationTowerWord κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold Gam
  refine mem_aWord_sups p _ N y _ _ (hgrid _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hgrid _

open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (dLe_of_le towerIndicator_nonneg) in
theorem copyStage [Size] : CopyStage := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A DC DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have htay : emb (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support,
        embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
          ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← TowerCopyTaylorExpansion.eval_mainPoint (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← TowerCopyTaylorExpansion.copyPoint_add_difference (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [TowerCopyTaylorExpansion.eval_copyPoint]
  have hdeg : ∀ J : Mon (fun _ : ι => m + 1),
      embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
        ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weightedDegreeLE p _ _ 1 DC := by
    intro J
    have hB := TowerCopyTaylorExpansion.ev_dLe' (Calc.CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_univ (p := p) i) (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (Calc.CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s))
      (TowerCopyTaylorExpansion.delta_isobaric_one (p := p) Finset.univ i) J 1
    rw [TowerCopyTaylorExpansion.eval_copyPoint, AbcFoundations.WittJets.WittPolynomials.DiagonalLocus.towerIndicator_univ] at hB
    rw [AbcFoundations.WittJets.WittPolynomials.DiagonalLocus.towerIndicator_univ] at hH
    exact dLe_of_le (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (dLe_mul hB hH)
  have hoff : ∀ J : Mon (fun _ : ι => m + 1), deg p 1 J ≤ 2 * thC k s * N → ∀ i' : Fin s, i' < i →
      embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
        ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i')) (2 * thC k s * N) := by
    intro J hJ i' hi'
    have hB := TowerCopyTaylorExpansion.ev_dLe' (Calc.CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_of_lt (p := p) hi') (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (Calc.CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s))
      (TowerCopyTaylorExpansion.delta_isobaric_one (p := p) (StageTowers κ i') i) J 1
    rw [TowerCopyTaylorExpansion.eval_copyPoint] at hB
    exact dLe_of_le (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJ) (dLe_mul hB hH)
  refine ⟨(cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter (fun J => deg p 1 J ≤ 2 * thC k s * N),
    fun J hJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJ).2
    exact ⟨hJ', hdeg J, hoff J hJ'⟩
  ·
    have hsplit : emb (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => ¬ deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [htay, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support (fun J => deg p 1 J ≤ 2 * thC k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => ¬ deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        PolynomialsDegreeLT p (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) N :=
      Submodule.sum_mem _ fun J _ => mem_dLt.2 fun a ha => (mem_dLe.1 (dLe_mul (hdeg J) hA) a ha).trans_lt hN
    have hpt : ∀ g : ι → Fin (bT ι (m + 1) s k + 1),
        ∑ J ∈ (cop p (fun _ : ι => m + 1) (JetTheory.Kb p) C).support.filter
            (fun J => ¬ deg p 1 J ≤ 2 * thC k s * N),
          embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => m + 1) (dlt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        indGt (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (pointVal (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (towerIndicator (StageTowers κ i)) (2 * thC k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJ => ?_
      have hJ' : 2 * thC k s * N < deg p 1 J := not_le.1 (Finset.mem_filter.1 hJ).2
      have hI := TowerCopyTaylorExpansion.ev_monomial_indGt' (Calc.CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s))
        (Calc.CopyStage.delta_indexWeight_neg_one (p := p) i _ (Calc.CopyStage.pointVal_copy (m + 1) z ρ pl i g)) hJ'
      have := indGt_mul (towerIndicator_nonneg _) hI (embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold Gam
    refine Calc.CopyStage.mem_aWord_sups _ _ (hpt _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hpt _

end AbcNumberFields.BlockC.Gridded.Over
