/- Reading edition
Combines root charts, separability of the combined polynomial and right limit sheets to
construct marked branch data with disjoint original and marked roots.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Polynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open RootMonodromy

private lemma root_chart_labels_injective {D : ℕ} (R : RootTrackingData D) (b : SeparableCoeffs D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma eval_prod_x_sub_c_eq_zero_iff {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma mem_roots_combined_iff {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← eval_prod_x_sub_c_eq_zero_iff, h, eval_mul, mul_eq_zero, eval_prod_x_sub_c_eq_zero_iff, eval_prod_x_sub_c_eq_zero_iff]

private lemma roots_ne_of_separable_product {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro hCoprime
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (eval_prod_x_sub_c_eq_zero_iff a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (eval_prod_x_sub_c_eq_zero_iff x _).2 ⟨l, hCoprime.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem marked_branch_data_exists : MarkedBranchDataExistenceStep := by
  intro hc hj hv k d n hk hParam
  classical
  obtain ⟨R⟩ := hc.hCellComparison (d + 2)
  obtain ⟨R'⟩ := hc.hCellComparison (d + n + 2)
  obtain ⟨S⟩ := hc.frameExists3 k (d + 2) hk
  choose ε hε using fun u : RootMonodromy.Good k (d + 2) => hc.hInfinityEstimate k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : AdmissibleParameters2 k (d + 2) n → SeparableCoeffs (d + n + 2) := fun u => ⟨markedPolynomialCoeff _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have hProdRoots : ∀ u : AdmissibleParameters2 k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.toRootMonodromyGood.degreeSteps i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : monicPolyOfCoeffs (joined u).1 = _ := R'.prod (joined u)
    have h2 : monicPolyOfCoeffs u.1.1.2 = _ := R.prod u.toRootMonodromyGood.degreeSteps
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : AdmissibleParameters2 k (d + 2) n,
      ((∏ i, (X - C (R.y u.toRootMonodromyGood.degreeSteps i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← hProdRoots u, ← R'.prod (joined u)]
    exact (joined u).2
  have hGadgetEntry : ∀ (u : AdmissibleParameters2 k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.toRootMonodromyGood.degreeSteps i :=
    fun u i => (mem_roots_combined_iff (hProdRoots u) _).2 (Or.inl ⟨i, rfl⟩)
  have hInputEntry : ∀ (u : AdmissibleParameters2 k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (mem_roots_combined_iff (hProdRoots u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ hBranch12 using hGadgetEntry
  choose m hm using hInputEntry
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.toRootMonodromyGood.degreeSteps hii'
    simp only at this
    rw [← hBranch12 u i, ← hBranch12 u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose vertex2 hvx using fun (u : AdmissibleParameters2 k (d + 2) n) l =>
    (hv k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : AdmissibleParameters2 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.toRootMonodromyGood h.choose
    else if h' : ∃ l, m u l = p then s(vertex2 u h'.choose, vertex2 u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply roots_ne_of_separable_product (hsep u) i l
    rw [← hBranch12, ← hm, h]
  have hInj : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have hEdgeOld : ∀ u i, ε' u (j₀ u i) = ε u.toRootMonodromyGood i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have hEdgeLoop : ∀ u l, ε' u (m u l) = s(vertex2 u l, vertex2 u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [hInj u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, genus2 := hParam, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => hBranch12 u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, vertex2 u l, hvx u l, hEdgeLoop u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (mem_roots_combined_iff (hProdRoots u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, root_chart_labels_injective R' _ ((hBranch12 u i).trans hi)⟩ hp
      · exact ⟨l, root_chart_labels_injective R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨hEdgeOld u i, (hε u.toRootMonodromyGood).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [hEdgeLoop]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
