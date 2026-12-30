import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.NumberFields.UniformInequality.Gaps

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

section alg
variable {K : Type} [Field K] {d r : ℕ}

def fct (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (FieldLetter r × Fin d) K :=
  if j ≤ (i : ℕ) then binFormAt K d r h i else stepFactor K d r κ δ i

theorem stageForm_eq_prod₂ (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    stageForm K d r h κ δ j = ∏ i, fct (r := r) h κ δ j i := by
  unfold stageForm fct
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem stageForm_eq_binFormAt_mul_prod (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    stageForm K d r h κ δ j = binFormAt K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, fct (r := r) h κ δ j i ∧
    stageForm K d r h κ δ (j + 1) = stepFactor K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, fct (r := r) h κ δ j i := by
  constructor
  · rw [stageForm_eq_prod₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [fct]
  · rw [stageForm_eq_prod₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [fct]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hne : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [fct]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem totalDegree_prod_X_le_card (s : Finset (Fin d)) (y : FieldLetter r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (FieldLetter r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem hi_deg (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (binFormAt K d r h i).totalDegree ≤ δ := by
  have H : (binFormAt K d r h i).IsHomogeneous (1 * δ) := by
    unfold binFormAt
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem totalDegree_stepFactor_le (κ δ : ℕ) (i : Fin d) :
    (stepFactor K d r κ δ i).totalDegree ≤ δ + stepExp d κ i + stepExp d κ i * d := by
  unfold stepFactor
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_prod_X_le_card _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem bar_dLe {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    bar p dep K f ∈ weightedDegreeLE p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_dLe.2 fun b hb => ?_
  rw [mem_dEq.1 (bar_mem_dEq (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem cofactor_degree_le_kA_half {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * GG d κ j) + GG d κ (j + 1) * d + 3 * GG d κ (j + 1) + κ ≤ kA d r s l m κ / 2 := by
  have hG : GG d κ (j + 1) = 8 * d * GG d κ j := by unfold GG; ring
  have hge := mul_le_gap_succ hd κ j
  have hmono := gap_mono₂ hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hkA : 50 * d * GG d κ (d + 1) ≤ kA d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (GG d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * GG d κ (d + 1) ≤ kA d r s l m κ := by
      unfold kA
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * GG d κ (d + 1) * 2 = 100 * d * 1 * GG d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * GG d κ j ≤ GG d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : GG d κ (j + 1) ≤ d * GG d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have hdG := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem stageStep : StageStep := by
  intro hRel hRen hL0 s l m κ d r k hd hr hl hk p _ hkp h δ hh0 hh hδ j hj
  have hB := cofactor_degree_le_kA_half hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    hL0 (AbcFoundations.JetTheory.Kb p) d r h δ (GG d κ (j + 1)) ⟨j, hj⟩ hh0 hh
  obtain ⟨hFj, hFj1⟩ := stageForm_eq_binFormAt_mul_prod (K := AbcFoundations.JetTheory.Kb p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0
  set G := GG d κ (j + 1) with hGdef
  set R := ∏ i ∈ Finset.univ.erase i0, fct (K := AbcFoundations.JetTheory.Kb p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (FieldLetter.c, i') : MvPolynomial (FieldLetter r × Fin d) (AbcFoundations.JetTheory.Kb p))) ^ G with hC'
  have hmi : stepFactor (AbcFoundations.JetTheory.Kb p) d r κ δ i0 = X (FieldLetter.c, i0) ^ δ * X (FieldLetter.m, i0) ^ G * C' := rfl
  have hcG : (X (FieldLetter.c, i0) : MvPolynomial (FieldLetter r × Fin d) (AbcFoundations.JetTheory.Kb p)) ^ G * C' =
      (∏ i, X (FieldLetter.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (FieldLetter.c, i) : MvPolynomial (FieldLetter r × Fin d) (AbcFoundations.JetTheory.Kb p))) (Finset.mem_univ i0))
  have key : stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ (j + 1) =
      stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ j * (C' * Q₁) + (∏ i, X (FieldLetter.c, i)) ^ G * (R * Q₂) +
      relAt (AbcFoundations.JetTheory.Kb p) d r 4 i0 * (R * C' * Q₃) + relAt (AbcFoundations.JetTheory.Kb p) d r 5 i0 * (R * C' * Q₄) := by
    rw [hFj1, hFj, hmi, hE, ← hcG]; ring
  have hk1 : 1 ≤ k := by
    have := (kA_lower_bounds s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, bar p (depEmb d r m) _ (relAt (AbcFoundations.JetTheory.Kb p) d r t i0) ∈
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k := by
    intro t
    have a1 := hRel p r m k t hk1
    obtain ⟨b1, b2, -⟩ := hRen p d r m k i0
    have a2 := b1 (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, b2] at a2
    exact a2
  have hfct : ∀ i : Fin d, (fct (K := AbcFoundations.JetTheory.Kb p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * GG d κ j := by
    intro i
    unfold fct
    split_ifs with hji
    · exact (hi_deg h hh i).trans (by omega)
    · refine (totalDegree_stepFactor_le κ δ i).trans ?_
      have : stepExp d κ i ≤ GG d κ j := gap_mono₂ hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold stepExp at *
      nlinarith
  have hRd : R.totalDegree ≤ d * (κ + (d + 1) * GG d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfct i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hCd : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_prod_X_le_card _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : FieldLetter r × Fin d, 1 ≤ depEmb d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (FieldLetter r × Fin d) (AbcFoundations.JetTheory.Kb p),
      y.totalDegree ≤ kA d r s l m κ / 2 →
      bar p (depEmb d r m) _ y ∈ weightedDegreeLE p (depEmb d r m) _ 1 ((kA d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => bar_dLe h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end AbcNumberFields.A
