/- Reading edition
Shows evaluation rows commute with ring maps, maps do not increase relative valuation,
reductions do not lower dimension, and bounds the distance between reduced and locally
computed evaluated subobjects by dimension defects.
-/

module
public import P.AuxiliaryBounds.E.ExpansionHeightCostEstimates
public import P.AuxiliaryBounds.G.GlobalDefectSummationBounds
public import P.AuxiliaryBounds.R.ReductionDefectOfSaturatedFamilies
public import P.AuxiliaryBounds.R.ReductionDefectAndFiberNorms
public import P.AuxiliaryBounds.J.JetIndexCountAndLocalEvaluationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace ReductionErrors

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem evalRow_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (LocalModels.evalRow x e).map φ = LocalModels.evalRow (φ x.1, φ x.2) e := by
  ext i j
  simp [LocalModels.evalRow, map_mul, map_pow]

theorem rel_map_le3 {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : ValuedLattice.rel (A.map t) (B.map t) ≤ ValuedLattice.rel A B := by
  rw [← FiniteRankModel.rel_toReal, ← FiniteRankModel.rel_toReal]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ t A B)

theorem is_reduction_unique {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) {E₁ E₂ : LocalModels.Data2 (h.A.res p.1.P).M k}
    (h₁ : E.IsReduction p E₁) (h₂ : E.IsReduction p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', gData, ap', z', R', it'⟩
  obtain ⟨hg1, hZFirst, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hRSecond⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (hZFirst v).trans (hz2 v).symm
  have hExpEqPow2 : R = R' := hR1.trans hRSecond.symm
  subst e1 e2 hExpEqPow2
  rfl

theorem dim_reduction_sub_nonneg {k : ℕ} (E : h.ExpansionData k) (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k) (hE : E.IsReduction q E')
    (e : ℕ) : 0 ≤ FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) := by
  have h1 := FiniteRankModel.dim_strictMono.monotone (h.red_sections_le E q E' hE e)
  rw [(h.res q).dim_red] at h1
  linarith

theorem red_map_evalRow_le {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (q : Place2 L) (e : ℕ) :
    ((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) := by
  have hToFEvalRow : toF (LocalModels.evalRow p e) = LocalModels.evalRow ((p.1 : L), (p.2 : L)) e := evalRow_map _ p e
  have hMapEvalRow : (LocalModels.evalRow p e).map q.1.ι = LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e := evalRow_map _ p e
  rw [← hToFEvalRow, ← hMapEvalRow]
  exact (h.res q).red_shift_bounds _ _

theorem dim_map_evalRow_sub_nonneg {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (q : Place2 L) (e : ℕ) :
    0 ≤ FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) -
      FiniteRankModel.size2 (M := (h.A.res q.1.P).M) (((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := FiniteRankModel.dim_strictMono.monotone (red_map_evalRow_le h E p q e)
  rw [(h.res q).dim_red] at h1
  linarith

theorem dist_map_le {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : Place2 L)
    (E' : LocalModels.Data2 (h.A.res q.1.P).M k) (hE : E.IsReduction q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    ValuedLattice.dist2 ((h.res q).red ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)))
        ((E'.shiftPreimageFamily e e).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) -
        FiniteRankModel.size2 (M := (h.A.res q.1.P).M) (((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e))) +
        ValuedLattice.rel ((h.res q).red (E.shiftPreimageFamily e e)) (E'.shiftPreimageFamily e e)) +
      (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) := by
  have hxa := red_map_evalRow_le h E p q e
  set a := (h.res q).red ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.shiftPreimageFamily e e).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : FiniteRankModel.size2 (M := (h.A.res q.1.P).M) a =
      FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) := (h.res q).dim_red _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have hFstZero : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext hFstZero h2'
  have hMappedDimEqRho : FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) = E.rho2 e := by
    rw [← E.eval_generatedFamily_eq_diagonal e hp', LocalModels.SaturatedFamily.dim_eval_eq_growthRate _ hp', E.growthRate_generatedFamily]
  have hDimBEqRhoPrime : FiniteRankModel.size2 b = E'.rho2 e := by
    rw [hb, ← E'.eval_generatedFamily_eq_diagonal e hq, LocalModels.SaturatedFamily.dim_eval_eq_growthRate _ hq, E'.growthRate_generatedFamily]
  have hRelTriangle : ValuedLattice.rel a b ≤ ValuedLattice.rel a x + ValuedLattice.rel x b := ValuedLattice.rel_triangle _ _ _
  have hax : ValuedLattice.rel a x = FiniteRankModel.size2 a - FiniteRankModel.size2 x := by
    rw [ValuedLattice.rel_eq_val_sup_sub, sup_eq_left.2 hxa, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  have hxb : ValuedLattice.rel x b ≤ ValuedLattice.rel ((h.res q).red (E.shiftPreimageFamily e e)) (E'.shiftPreimageFamily e e) :=
    rel_map_le3 _ _ _
  have hd : ValuedLattice.dist2 a b = 2 * ValuedLattice.rel a b + (FiniteRankModel.size2 b - FiniteRankModel.size2 a) := by
    have hRelDimSpec := ValuedLattice.val_sub_eq_rel_sub a b
    rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim] at hRelDimSpec
    rw [ValuedLattice.valDist_eq_rel_add_rel]
    linarith
  have hg1 := dim_reduction_sub_nonneg h E q E' hE (e - 1)
  have hRhoDiffLeDimDiff : E'.rho2 e - E.rho2 e ≤ FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) := by
    unfold LocalModels.Data2.rho2
    linarith
  rw [hd]
  linarith

end ReductionErrors

namespace ReductionErrors

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem height_radius_bound_le {k : ℕ} (E : h.ExpansionData k) (c : ℝ) :
    2 * (E.degree2 : ℝ) * (∑ v, h.negativeDegreeIntegral (E.z v) + c * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)) ≤
      scaledExpansionCost h (2 + 2 * max c 0) E 1 := by
  have hS := sum_expansion_heights_nonneg h E
  have hΛ := expansion_log_factor_nonneg h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have hCLeMax : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [scaledExpansionCost_eq_mul_bracket]
  unfold expansionHeightCost
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.negativeDegreeIntegral (E.z v)
  set r : ℝ := (E.degree2 : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.degree2 := by
        rcases Nat.eq_zero_or_pos E.degree2 with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.degree2 : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have hLogTwoHrNonneg : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) hLogTwoHrNonneg
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl hLogTwoHrNonneg (by positivity)
      have hExpEqPow2 : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end ReductionErrors

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

open ReductionErrors in
theorem graded_piece_map_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ExpansionData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → Place2 L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.degree2 → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (Place2 L), ∑ q ∈ s, ε e q * h.logPrimeWeight q ≤ scaledExpansionCost h c E Hp) ∧
      ∀ (q : Place2 L) (E' : LocalModels.Data2 (h.A.res q.1.P).M k), E.IsReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ValuedLattice.dist2 ((h.res q).red ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)))
          ((E'.shiftPreimageFamily e e).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := exists_sum_eval_dim_defect_bound h
  obtain ⟨c2, hCTwoSpec, H2⟩ := exists_reduction_defect_bound h
  obtain ⟨localEvalConstant, hSumLocalEvaluationsLe⟩ := LocalEvaluationBound.exists_weighted_dim_jump_bound h
  have hc3 : 0 ≤ 2 + 2 * max localEvalConstant 0 := by have := le_max_right localEvalConstant 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max localEvalConstant 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → Place2 L → ℝ := fun e q =>
    FiniteRankModel.size2 ((E.shiftPreimageFamily e e).map (LocalModels.evalRow ((p.1 : L), (p.2 : L)) e)) -
      FiniteRankModel.size2 (M := (h.A.res q.1.P).M) (((h.res q).red (E.shiftPreimageFamily e e)).map (LocalModels.evalRow (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → Place2 L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.degree2 then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : Place2 L → ℝ := fun q =>
    if hx : ∃ E' : LocalModels.Data2 (h.A.res q.1.P).M k, E.IsReduction q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (hx.choose.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) else 0
  have hXNonneg : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => dim_reduction_sub_nonneg h E q _ hx.choose_spec e
    · exact le_rfl
  have hWeightedSumXLe : ∀ s : Finset (Place2 L), ∑ q ∈ s, X q * h.logPrimeWeight q ≤ scaledExpansionCost h (2 + 2 * max localEvalConstant 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.logPrimeWeight q =
        ∑ q ∈ s.filter (fun q => ∃ E' : LocalModels.Data2 (h.A.res q.1.P).M k, E.IsReduction q E'), X q * h.logPrimeWeight q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (hSumLocalEvaluationsLe E _ X fun q hq => ?_).trans (height_radius_bound_le h E localEvalConstant)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 heLeTwiceRadius
  have hG : G e = Classical.choose (H2 E e he1 heLeTwiceRadius) := by simp only [G, dif_pos (And.intro he1 heLeTwiceRadius)]
  have hGSpec := Classical.choose_spec (H2 E e he1 heLeTwiceRadius)
  rw [← hG] at hGSpec
  obtain ⟨hGNonneg, hGSumBound, hGLocalBound⟩ := hGSpec
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := dim_map_evalRow_sub_nonneg h E p q e
    have := hGNonneg q
    have := hXNonneg q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 heLeTwiceRadius s
    have h2 := hGSumBound s
    have h3 := hWeightedSumXLe s
    have hb1 := scaledExpansionCost_one_le h hCTwoSpec E hHp
    have hXBound := scaledExpansionCost_one_le h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.logPrimeWeight q =
        2 * ∑ q ∈ s, ev e q * h.logPrimeWeight q + 2 * ∑ q ∈ s, G e q * h.logPrimeWeight q + ∑ q ∈ s, X q * h.logPrimeWeight q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have hCombinedBoundEq : scaledExpansionCost h (2 * c1 + 2 * c2 + (2 + 2 * max localEvalConstant 0)) E Hp =
        2 * scaledExpansionCost h c1 E Hp + 2 * scaledExpansionCost h c2 E Hp + scaledExpansionCost h (2 + 2 * max localEvalConstant 0) E Hp := by
      simp only [scaledExpansionCost_eq_mul_bracket]; ring
    rw [hCombinedBoundEq]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := dist_map_le h E p hp q E' hE hq e
    have hrel := hGLocalBound q E' hE
    have hDimDiffLeX : FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) ≤ X q := by
      have hx : ∃ E'' : LocalModels.Data2 (h.A.res q.1.P).M k, E.IsReduction q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := is_reduction_unique h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e))
        (fun e _ => dim_reduction_sub_nonneg h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, heLeTwiceRadius⟩)
    simp only [ev]
    linarith

end ZeroEstimates.Field.ReductionErrorBounds.ExpansionHeightCosts
