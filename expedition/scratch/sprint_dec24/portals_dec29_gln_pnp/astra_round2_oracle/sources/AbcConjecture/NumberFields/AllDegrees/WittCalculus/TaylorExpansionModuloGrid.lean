import AbcConjecture.NumberFields.AllDegrees.WittCalculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.Calculus.TaylorExpansionModuloGrid

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace CopyStage

theorem mem_aWord_sups {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → Witt p} {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (x₀ : LatticeWord (Letter ι V)) (l : List (LatticeWord (Letter ι V)))
    (h0 : q ∈ aWord p dep N y x₀) (hl : ∀ w ∈ l, q ∈ aWord p dep N y w) : q ∈ aWord p dep N y (LatticeWord.sups x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ aWord p dep N y a ⊓ aWord p dep N y (LatticeWord.sups x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem towerDepth_le_succ : ∀ t : TemplateTower ι κ Unit s, templateDepth ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold templateDepth
  split <;> omega

theorem delta_indexWeight_neg_one [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (TemplateTower ι κ Unit s) (JetTheory.Kb p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (m + 1) (StageTowers κ i) y) (-1) m
      (dlt (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := uni_sub_isobaric_indFil (dep := templateDepth ι κ Unit (m + 1) s) (K := JetTheory.Kb p) (n := m + 1) (StageTowers κ i)
    y (.inl l : TemplateTower ι κ Unit s) (show m < templateDepth ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := uni_sub_isobaric_indFil (dep := templateDepth ι κ Unit (m + 1) s) (K := JetTheory.Kb p) (n := m + 1) (StageTowers κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ Unit s)
    (show m < templateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [TowerCopyTaylorExpansion.main_mem_towerSet, TowerCopyTaylorExpansion.copy_mem_towerSet, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - templateDepth ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - templateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : dlt (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (uni p (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (.inl l) -
          Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) y (.inl l)) -
        (uni p (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [dlt, templateUniversalPoint, Pt.map, hy]
    abel
  rw [key]
  exact TowerCopyTaylorExpansion.isobaric_sub hm hc

theorem pointVal_copy [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (bT ι n s k + 1)) (l : ι) :
    pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [pointVal, Pt.frob, pointBase, templateDepth]

end CopyStage

open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (dLe_of_le towerIndicator_nonneg) in
theorem copyStage : CopyStage := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A DC DA _ hC hA hN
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
    have hB := TowerCopyTaylorExpansion.ev_dLe' (CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_univ (p := p) i) (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s))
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
    have hB := TowerCopyTaylorExpansion.ev_dLe' (CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (TowerCopyTaylorExpansion.copyPoint_mem_degreeFiltration_of_lt (p := p) hi') (D_dLe J hC)
    have hH := TowerCopyTaylorExpansion.ev_monomial_dLe' (CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s))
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
      have hI := TowerCopyTaylorExpansion.ev_monomial_indGt' (CopyStage.towerDepth_le_succ (ι := ι) (κ := κ) (s := s))
        (CopyStage.delta_indexWeight_neg_one (p := p) i _ (CopyStage.pointVal_copy (m + 1) z ρ pl i g)) hJ'
      have := indGt_mul (towerIndicator_nonneg _) hI (embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold Gam
    refine CopyStage.mem_aWord_sups _ _ (hpt _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hpt g

end AbcNumberFields.DegreeFree.Calc
