module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.StepDegrees

public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace StepOfLevelZero

section Forms
variable {K : Type} [Field K] {d r : ℕ}

def factor (aPow : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (Letter r × Fin d) K :=
  if j ≤ (i : ℕ) then firstFactor K d r aPow h i else stepFactor K d r aPow (E ((i : ℕ) + 1)) δ i

theorem stageForm_eq_prod (aPow : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    stageForm K d r aPow E h δ j = ∏ i, factor (r := r) aPow E h δ j i := by
  unfold stageForm factor
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem stageForm_split (aPow : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    stageForm K d r aPow E h δ j = firstFactor K d r aPow h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, factor (r := r) aPow E h δ j i ∧
      stageForm K d r aPow E h δ (j + 1) = stepFactor K d r aPow (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, factor (r := r) aPow E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [stageForm_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [factor]
  · congr 1
    · simp [factor]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hne : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [factor]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem totalDegree_mul_le {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem totalDegree_C_pow {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem totalDegree_binFormAt (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (binFormAt K d r h i).totalDegree ≤ δ i := by
  have e : binFormAt K d r h i = rename ![(Letter.numer, i), (Letter.denom, i)] (h i) := by
    unfold binFormAt
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem totalDegree_prod_numer (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (Letter.numer, i) : MvPolynomial (Letter r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem totalDegree_firstFactor (aPow : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (firstFactor K d r aPow h i).totalDegree ≤ aPow + δ i :=
  totalDegree_mul_le (totalDegree_X_pow _ _).le (totalDegree_binFormAt h δ i hh)

theorem totalDegree_stepFactor (aPow e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (stepFactor K d r aPow e δ i).totalDegree ≤ aPow + δ i + e * d :=
  totalDegree_mul_le (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_prod_numer _)))

end Forms

theorem bar_mem_dLe {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    bar p dep K f ∈ weightedDegreeLE p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_dLe.2 fun b hb => ?_
  rw [mem_dEq.1 (bar_mem_dEq (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem size_facts (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    aExp q s l m ≤ stepBase q s l m κ ∧ κ + 1 ≤ stepBase q s l m κ ∧
      stepBase q s l m κ ≤ stageExp d q s l m κ (j + 1) ∧
      (∀ i < j, stageExp d q s l m κ (i + 1) ≤ stageExp d q s l m κ (j + 1)) ∧
      8 * d * stageExp d q s l m κ (j + 1) ≤ stageExp d q s l m κ (d + 1) ∧
      50 * d * stageExp d q s l m κ (d + 1) ≤ sizeBound d q r s l m κ / 2 := by
  have h8 : 1 ≤ 8 * d := by omega
  refine ⟨by unfold stepBase; omega, by unfold stepBase; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [stageExp]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos h8)
  · simp only [stageExp]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h8 (by omega))
  · simp only [stageExp]
    calc 8 * d * ((8 * d) ^ (j + 1) * stepBase q s l m κ) = (8 * d) ^ (j + 2) * stepBase q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h8 (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold sizeBound
    calc 50 * d * stageExp d q s l m κ (d + 1) * 2 = 100 * d * 1 * stageExp d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem bar_bezoutAt_mem (hRel : BarRelMem) (hCopy : CopyMapFacts) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : LocalData p (JetTheory.Kb p) d q) (i : Fin d) :
    bar p (depConj d r m) _ (bezoutAt (JetTheory.Kb p) d r (twist p (JetTheory.Kb p) m (L.unitConst i 2)) i) ∈
      relIdealConj p (JetTheory.Kb p) d r m k (L.relations r K') := by
  obtain ⟨hmap, hbar, -⟩ := hCopy p (JetTheory.Kb p) d r m k (L.relations r K') i
  have e : bezoutAt (JetTheory.Kb p) d r (twist p (JetTheory.Kb p) m (L.unitConst i 2)) i =
      rename (fun y => (y, i)) (map (twist p (JetTheory.Kb p) m) (L.relations r K' i 4)) := by
    simp [bezoutAt, LocalData.relations, relation]
  rw [e, ← hbar]
  exact hmap (Submodule.mem_map_of_mem (hRel p (JetTheory.Kb p) r m k (L.relations r K' i) 4 hk))

end StepOfLevelZero

open StepOfLevelZero in
theorem stepOfLevelZero : StepOfLevelZero := by
  intro hRel hCopy hL0 q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨hKB, hκB, hBG, hEi, hGG, hN⟩ := size_facts q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set Kb := JetTheory.Kb p
  set aP := aExp q s l m
  set E := stageExp d q s l m κ (j + 1)
  set G' := stageExp d q s l m κ (d + 1)
  set B := stepBase q s l m κ
  set N := sizeBound d q r s l m κ / 2
  set c := twist p Kb m (L.unitConst i0 2)
  have hc : c ≠ 0 := ((L.const_unit i0 2).map (twist p Kb m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0 Kb d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨hFj, hFj1⟩ := stageForm_split (K := Kb) (r := r) aP (stageExp d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, factor (K := Kb) (r := r) aP (stageExp d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (Letter.numer, i) : MvPolynomial (Letter r × Fin d) Kb) with hP
  set a := (X (Letter.numer, i0) : MvPolynomial (Letter r × Fin d) Kb) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (Letter r × Fin d) Kb) with hu
  have hprod : (∏ i, (X (Letter.numer, i) : MvPolynomial (Letter r × Fin d) Kb)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : stageForm Kb d r aP (stageExp d q s l m κ) h δ (j + 1) =
      stageForm Kb d r aP (stageExp d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (Letter.numer, i) : MvPolynomial (Letter r × Fin d) Kb)) ^ E * (u * a ^ aP * R * Q₂) +
        bezoutAt Kb d r c i0 * (u * a ^ aP * P ^ E * R * Q₃) := by
    rw [hFj1, hFj, hprod]
    simp only [stepFactor, firstFactor]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ aP * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ aP * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (factor (K := Kb) (r := r) aP (stageExp d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold factor
    split_ifs with hji
    · have := totalDegree_firstFactor (r := r) aP h δ i (hh i).2.1
      nlinarith
    · have e1 := totalDegree_stepFactor (K := Kb) (r := r) aP (stageExp d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (hEi i (by omega))
      omega
  have hRd : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hPd : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_prod_numer _))
  have haK : (a ^ aP).totalDegree ≤ aP := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := totalDegree_C_pow _ _
  have hEG' : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans hGG
  have hBG' : B ≤ G' := hBG.trans hEG'
  have hEd : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans hGG
  have hdG : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d hEd
  have hdB : d * B ≤ d * G' := Nat.mul_le_mul_left d hBG'
  have hG'd : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : Letter r × Fin d, 1 ≤ depConj d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (Letter r × Fin d) Kb, y.totalDegree ≤ N →
      bar p (depConj d r m) _ y ∈ weightedDegreeLE p (depConj d r m) _ 1 (N : ℝ) := fun y hy => bar_mem_dLe h0 y hy
  have hk1 : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ sizeBound d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegree_mul_le (totalDegree_mul_le hu0 hPd) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le hu0 haK) hRd) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (bar_bezoutAt_mem hRel hCopy p d q r m k _ hk1 L i0))
  · have := totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le (totalDegree_mul_le hu0 haK) hPd) hRd) h3
    omega

end AbcNumberFields.BinaryForm.AlgebraAtPrime
