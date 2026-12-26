/- Reading edition
Proves local height is additive over block sums and stacks, invariant under unimodular
maps and reindexing, and zero for empty index types. Derives a lower bound for adjusted
degrees of sections.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart3
import P.NumberFields.A.ArithmeticSupportEstimateAssemblyPart4
import P.NumberFields.F.FrobeniusLiftCompatibilityPart3
import P.NumberFields.S.SupportValuationEvaluationDefectPart4
import P.NumberFields.A.AdaptedEvaluationTowerSummationPart4

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.BoxEstimates SubmoduleModel.Sub

namespace SectionAdjustedDegreeLowerBound

section Graph
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem evalGraphClosure_eq_map (t : Matrix κ ι K) (Λ : M.Sub κ) :
    SupportReduction.evalGraphClosure t Λ = (Λ.comap2 t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine ext2 fun x => ?_
  rw [SupportReduction.mem_endGraph]
  simp only [mem_map2, mem_comap2, arithmeticAction_fromRows, arithmeticAction_one_apply]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q}

theorem localHeight_bot {ι : Type} [Fintype ι] (n : A.X q) : A.B.localHeight q (⊥ : A.M.Sub ι) n = 0 := by
  rw [ArithmeticModel2.localHeight, Lengths.ClosureAxioms.frobeniusLiftCompat.lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero {ι : Type} [Fintype ι] (hn : (A.bracket2 q).volume3 n = 0) : A.B.localHeight q (⊤ : A.M.Sub ι) n = 0 := by
  have volume3 : (A.bracket2 q).T.toMeasuredLattice.volume3 n.pt.1 = 0 := hn
  rw [ArithmeticModel2.localHeight, Lengths.ClosureAxioms.frobeniusLiftCompat.lift_top2, Closed2.heightAt_origin_pow n.pt.2, volume3, mul_zero]

theorem localHeight_blockSum {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.localHeight q (S.blockSum S' : A.M.Sub (ι ⊕ κ)) n = A.B.localHeight q S n + A.B.localHeight q S' n := by
  rw [ArithmeticModel2.localHeight, A.B.blockSum3, Closed2.heightAt_blockSum (A.B.pure2 q S).1 (A.B.pure2 q S').1 n.pt.2]
  rfl

theorem localHeight_map_unimodular {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.localHeight q (S.map (intMatrixCast A.F t)) n = A.B.localHeight q S n := by
  rw [ArithmeticModel2.localHeight, Inputs3.LocalEvalDefectLowerBound.lift_map_eq_map_of_left_inverse A q h S, Closed2.heightAt_map_invertible h (A.B.pure2 q S).1 n.pt.2]
  rfl

theorem localHeight_reindex2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.localHeight q T n = A.B.localHeight q S n := by
  classical
  have act : ∀ x : ι → A.M.W, act2 A.M.W (equivMatrix A.F e) x = fun k => x (e.symm k) :=
    arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) fun k i hi => by
      simp only [equivMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (intMatrixCast A.F (equivMatrix ℤ e)) := by
    rw [intMatrixCast_permMatrix]
    refine ext2 fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, localHeight_map_unimodular A q (permMatrix_symm_mul e)]

theorem localHeight_of_isEmpty {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.localHeight q S n = 0 := by
  have eq : S = ⊥ := ext2 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, localHeight_bot]

theorem localHeight_stack {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.localHeight q (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) n = ∑ j, A.B.localHeight q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.localHeight q (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) n = ∑ j, A.B.localHeight q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine localHeight_reindex2 A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [mem_pi2, mem_pi2]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (localHeight_of_isEmpty A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← localHeight_blockSum]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine localHeight_reindex2 A q e _ (fun x => ?_) n
    rw [mem_pi2, mem_prod2, mem_pi2, Option.forall]
    rfl

theorem localHeight_sigmaTensor {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.localHeight q (LocalModels.productSub U) n = ∑ j, A.B.localHeight q (U j) n := by
  rw [← localHeight_stack A q n ι U]
  refine localHeight_reindex2 A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [mem_pi2, LocalModels.mem_sigmaTensor_iff]
  rfl

variable {A q} {k : ℕ} (E : A.B.IntegralSupportData k)

theorem localHeight_lam (hn : (A.bracket2 q).volume3 n = 0) :
    A.B.localHeight q (SupportReduction.lam E.z E.R) n = ∑ v, (A.bracket2 q).b (E.z v) n := by
  rw [SupportReduction.lam, localHeight_sigmaTensor A q (fun i : SupportReduction.JetIndex E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Inputs3.AdaptedEvalTowerInequality.local_b_eq_sum_height q (E.int v) hn,
    Inputs3.AdaptedEvalTowerInequality.sum_Ioc_eq_sum_range_reverse (E.R v) fun a => A.B.localHeight q ((E.z v).step a) n, Finset.sum_range]

theorem generated_lam : A.B.toEquivariantModel.Generated (SupportReduction.lam E.z E.R) := by
  rw [SupportReduction.lam, LocalModels.productSub, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleModel.Generated.finset_inf _ fun i _ => ((E.fin i.1).2 _).comap _

theorem localHeight_section_lower_bound (hn : (A.bracket2 q).volume3 n = 0) {e : ℕ} (he : 2 * E.degree2 ≤ e) :
    ∑ v, (A.bracket2 q).b (E.z v) n - (A.B.localMapDefect q (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e))
      ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))).toReal ≤ A.B.localHeight q (E.sectionSubmodule e) n := by
  classical
  set co := SupportReduction.co E.mappedLift E.R e
  set Λ := SupportReduction.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ SupportReduction.JetIndex E.R) := (⊤ : A.M.Sub (Fin e)).blockSum Λ
  set t := SupportReduction.binomialRowFactor co
  have word : A.B.toEquivariantModel.Generated S :=
    SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.top _) (generated_lam E)
  have fin : A.B.localMapDefect q t S ≠ ∞ := Inputs3.SectionEvalLocalHeightLowerBound.extendedLocalDefect_ne_top A q (A.dg.summable t S word)
  have hK : (A.bracket2 q).T.isIntegralSaturated ((A.B.placeImage q S) ⊓ SubmoduleModel.Sub.comap2 t ⊥) := by
    rw [← Lengths.ClosureAxioms.frobeniusLiftCompat.lift_kernel]
    exact (A.B.pure2 q _).1
  have law := Closed2.heightAt_le_kernel_add t (A.B.pure2 q S).1 hK (A.B.pure2 q (S.map (intMatrixCast A.F t))).1
    (Lengths.ClosureAxioms.frobeniusLiftCompat.frobeniusLift_map_le A q t S) fin n.pt.2
  rw [← Lengths.ClosureAxioms.frobeniusLiftCompat.lift_kernel] at law
  change A.B.localHeight q S n ≤ A.B.localHeight q _ n + A.B.localHeight q (S.map (intMatrixCast A.F t)) n + (A.B.localMapDefect q t S).toReal at law
  have hMapEqTop : S.map (intMatrixCast A.F t) = ⊤ := by
    rw [SupportReduction.cast_graph_matrix]
    exact SupportReduction.map_graph_matrix_eq_top _ _ (SupportReduction.map_co_top_eq_top E.toData2 E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (SupportReduction.JetIndex E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : intMatrixCast A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (intMatrixCast A.F co) := by
    ext (i | i) j <;> simp [intMatrixCast, Matrix.one_apply]
  have ker : S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) ⊥ = (E.sectionSubmodule e).map (intMatrixCast A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [SupportReduction.cast_graph_matrix, cast, SupportReduction.sections_eq_iInf_branchSpace E.toData2 E.cast E.one e]
    exact evalGraphClosure_eq_map _ _
  rw [ker, localHeight_map_unimodular A q split, hMapEqTop, localHeight_top_of_volume_zero A q hn, add_zero] at law
  rw [localHeight_blockSum, localHeight_top_of_volume_zero A q hn, zero_add, localHeight_lam E hn] at law
  linarith

end SectionAdjustedDegreeLowerBound

open SectionAdjustedDegreeLowerBound in
theorem adjusted_degree_section_bound : SectionAdjustedDegreeLowerBound := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.localFiltrationValue q n (E.z v) = -A.D (E.z v) + Real.log q * (A.bracket2 q).b (E.z v) n := fun v => by
    rw [LocalExpansionData.localFiltrationValue]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have hREqZero : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := Lengths.LamDegreeFormula.D_eq_neg_sum_indexWeight_of_integerStep A (E.z v) (E.int v)
      rw [hREqZero v] at this
      simpa using this
    have hb : ∀ v, (A.bracket2 q).b (E.z v) n = 0 := fun v => by
      have := Inputs3.AdaptedEvalTowerInequality.local_b_eq_sum_height q (E.int v) hn
      rw [hREqZero v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [degreeWithLocalHeight, hR, mul_zero, Lengths.LamDegreeFormula.deg_eq_zero_of_isEmpty, localHeight_of_isEmpty A q]
    simp
  · have hAtSingleton := Lengths.section_degree_with_defects_bound A E (2 * E.degree2) {q} hR (by omega)
    rw [Finset.sum_singleton] at hAtSingleton
    have twist := localHeight_section_lower_bound E hn (le_refl (2 * E.degree2))
    have hNonneg := Inputs3.SectionDegreeLowerBound.log_two_mul_height_radius_nonneg E.H E.degree2 hR
    have hsq : 0 ≤ (E.degree2 : ℝ) ^ 2 := sq_nonneg _
    have hProdNonneg := mul_nonneg hsq hNonneg
    have hTwistMulLe := mul_le_mul_of_nonneg_left twist hL
    rw [degreeWithLocalHeight]
    nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
