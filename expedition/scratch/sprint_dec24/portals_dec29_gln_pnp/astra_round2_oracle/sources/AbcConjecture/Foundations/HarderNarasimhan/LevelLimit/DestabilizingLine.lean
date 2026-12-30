module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Splitting
public import AbcConjecture.Foundations.JetTheory.RankTwo.Mobius

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace AbcFoundations.JetTheory.LevelLimit
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem lineVanishingForm_map (l : OnePoint k) (x y : k[X]) : lineVanishingForm (l.map φ) (x.map φ) (y.map φ) = (lineVanishingForm l x y).map φ := by
  cases l <;> simp [lineVanishingForm]

theorem ordAt_map (b : OnePoint k) (D : ℕ) (q : k[X]) : ordAt (b.map φ) D (q.map φ) = ordAt b D q := by
  cases b
  · simp [ordAt]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem isSec_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : IsSec n N b l D x y) :
    IsSec n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v hv => ?_⟩
  simpa only [lineVanishingForm_map, ordAt_map, Polynomial.map_eq_zero] using h.2.2 v hv

theorem nodePoly_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    nodePoly n N (fun v => (b v).map φ) = (nodePoly n N b).map φ := by
  rw [nodePoly, nodePoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem gapAt_le_of_best {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsBest (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    gapAt (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ lineGap (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := exists_splitting n N id id (Set.injOn_id _)
  have up : gapAt (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have gap := gapAt_of_split (Option.map_injective φ.injective).injOn hG (isSec_map φ s) (isSec_map φ s')
      ((by simp [← hd] : _ = (nodePoly n N id).map φ).trans (nodePoly_map φ n N id).symm) h'
    by_cases hpar : f' * y.map φ = g' * x.map φ
    · exact (gap.1 hpar).le
    · exact (gap.2 hpar).trans (by omega)
  obtain ⟨f₀, g₀, best, nonneg⟩ := exists_best (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ best.1
  have gap := gapAt_of_split (Set.injOn_id _) hG s s' hd h.1
  rw [← lineGap] at gap
  by_cases hpar : f * y = g * x
  · exact up.trans (gap.1 hpar).ge
  · have := gap.2 hpar
    omega

theorem gapAt_reindex (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    gapAt (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = gapAt a N b l f g := by
  rw [gapAt, gapAt, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem exists_mobius_points_finite [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem exists_moved {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsBest (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      gapAt (fun v => 2 * n v) N b (fun v => v.map φ) F G = lineGap (fun v => 2 * n v) N f g ∧
      (∀ s, lineVal F G (b s) = (lineVal f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        gapAt (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ lineGap (fun v => 2 * n v) N f g := by
  obtain ⟨co, gap, val⟩ := gapAt_lineVal_mobius_base γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨gap', val'⟩ := gapAt_map φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [gap, hb]
    exact gap'
  · obtain ⟨co', back, -⟩ := gapAt_lineVal_mobius_base γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact gapAt_le_of_best φ h co'

end AbcFoundations.JetTheory.LevelLimit
