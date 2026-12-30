import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement
import ZilberPink.Modular.ConvergentSeries.WeightedSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.PowerSeriesDivision

open scoped NNReal ENNReal Topology
open Filter ZilberPinkModular.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem wt_add (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem wt_ne_zero (ρ : σ → ℝ≥0) (hρ : PositiveRadii ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem wt_ne_top (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem coeff_mul_wt_le (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ wnorm ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem wnorm_neg (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : wnorm ρ (-f) = wnorm ρ f := by
  simp only [wnorm, map_neg, nnnorm_neg]

theorem wnorm_sum_le (h1a : B1a) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : wnorm ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, wnorm ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wnorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h1a σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def sel (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem le_of_sel_eq_some (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : sel α β = some j) : α j ≤ β := by
  unfold sel at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem not_le_of_sel_eq_none (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : sel α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold sel at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def MonomialQuotient (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if sel α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def DivisionRemainderPart (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if sel α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem coeff_monomialQuotient (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (MonomialQuotient α j f) =
      if sel α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem coeff_monomialRemainder (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (DivisionRemainderPart α f) = if sel α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem coeff_monomialQuotient_mul_monomial (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (MonomialQuotient α j f * MvPowerSeries.monomial (α j) 1) =
      if sel α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, coeff_monomialQuotient, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : sel α β = some j
    · exact absurd (le_of_sel_eq_some α hs) hle
    · rw [if_neg hs]

theorem decomp (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, MonomialQuotient α j f * MvPowerSeries.monomial (α j) 1 + DivisionRemainderPart α f := by
  ext β
  rw [map_add, map_sum]
  simp only [coeff_monomialQuotient_mul_monomial, coeff_monomialRemainder]
  cases h : sel α β with
  | none => simp
  | some j0 =>
    rw [Finset.sum_eq_single j0 (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ j0) h), if_pos rfl, if_neg (Option.some_ne_none j0),
      add_zero]

open Classical in
theorem weightedNorm_Qd_mul_weight_eq_tsum (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    wnorm ρ (MonomialQuotient α j f) * wt ρ (α j) =
      ∑' β, if sel α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if sel α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : sel α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (le_of_sel_eq_some α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold wnorm
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [coeff_monomialQuotient]
  by_cases hs : sel α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, wt_add, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem sum_weightedNorm_Qd_mul_weight_le (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, wnorm ρ (MonomialQuotient α j f) * wt ρ (α j) ≤ wnorm ρ f := by
  simp only [weightedNorm_Qd_mul_weight_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold wnorm
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : sel α β with
  | none => simp
  | some j0 =>
    rw [Finset.sum_eq_single j0 (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ j0) h), if_pos rfl]

def DivisionErrorTerm (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, MonomialQuotient α j f * u j

theorem wnorm_divisionErrorTerm_le (h1a : B1a) (h1b : B1b) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, wnorm ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : wnorm ρ (DivisionErrorTerm α u f) ≤ wnorm ρ f / 2 := by
  unfold DivisionErrorTerm
  calc wnorm ρ (∑ j, MonomialQuotient α j f * u j) ≤ ∑ j, wnorm ρ (MonomialQuotient α j f * u j) := wnorm_sum_le h1a _ _ _
    _ ≤ ∑ j, wnorm ρ (MonomialQuotient α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, wnorm ρ (MonomialQuotient α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ wnorm ρ f / 2 := ENNReal.div_le_div_right (sum_weightedNorm_Qd_mul_weight_le ρ α f) 2

noncomputable def it (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -DivisionErrorTerm α u (it α u f n)

theorem divisionIterate_zero (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    it α u f 0 = f := rfl

theorem divisionIterate_succ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    it α u f (n + 1) = -DivisionErrorTerm α u (it α u f n) := rfl

theorem weightedNorm_divisionIterate_le (h1a : B1a) (h1b : B1b) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, wnorm ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : wnorm ρ (it α u f n) ≤ 2⁻¹ ^ n * wnorm ρ f := by
  induction n with
  | zero => rw [divisionIterate_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [divisionIterate_succ, wnorm_neg]
    calc wnorm ρ (DivisionErrorTerm α u (it α u f n)) ≤ wnorm ρ (it α u f n) / 2 :=
          wnorm_divisionErrorTerm_le h1a h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * wnorm ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * wnorm ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem summable_coeff_divisionIterate (h1a : B1a) (h1b : B1b) (ρ : σ → ℝ≥0) (hρ : PositiveRadii ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, wnorm ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : wnorm ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (it α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (it α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (wnorm ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (wt_ne_zero ρ hρ β)) (Or.inl (wt_ne_top ρ β))]
    exact (coeff_mul_wt_le ρ _ β).trans (weightedNorm_divisionIterate_le h1a h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (it α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (wt_ne_zero ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem summable_ite' {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def tS (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem coeff_seriesTsum (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tS G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem weightedNorm_tS_le_tsum (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    wnorm ρ (tS G) ≤ ∑' i, wnorm ρ (G i) := by
  unfold wnorm
  calc ∑' β, (‖MvPowerSeries.coeff β (tS G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, coeff_seriesTsum]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem coeff_seriesTsum_mul (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tS G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, coeff_seriesTsum]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem coeff_seriesTsum_mul_monomial (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tS G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, coeff_seriesTsum]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem convergent_series_division_of_norm (h1a : B1a) (h1b : B1b) : B4 := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (it α u f i)) :=
    fun γ => summable_coeff_divisionIterate h1a h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (MonomialQuotient α j (it α u f i))) := by
    intro j γ
    simp only [coeff_monomialQuotient]
    exact summable_ite' _ _ (sc _)
  refine ⟨fun j => tS (fun i => MonomialQuotient α j (it α u f i)), tS (fun i => DivisionRemainderPart α (it α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (MonomialQuotient α j (it α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (MonomialQuotient α j (it α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (DivisionRemainderPart α (it α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (it α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (decomp α (it α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (it α u f (i + 1)) = _
      rw [divisionIterate_succ, DivisionErrorTerm, map_neg, map_sum]
    have sA : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, coeff_monomialQuotient_mul_monomial]
      exact summable_ite' _ _ (sc β)
    have sB : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have sR : Summable R := by
      simp only [hR, coeff_monomialRemainder]
      exact summable_ite' _ _ (sc β)
    have sC : Summable c := by rw [hc]; exact sc β
    have hAj : ∀ j, MvPowerSeries.coeff β (tS (fun i => MonomialQuotient α j (it α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact coeff_seriesTsum_mul_monomial _ _ β
    have hBj : ∀ j, MvPowerSeries.coeff β (tS (fun i => MonomialQuotient α j (it α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact coeff_seriesTsum_mul _ (u j) (sQ j) β
    have hRr : MvPowerSeries.coeff β (tS (fun i => DivisionRemainderPart α (it α u f i))) = ∑' i, R i := by
      rw [hR, coeff_seriesTsum]
    have hf0 : MvPowerSeries.coeff β f = c 0 := by simp only [hc, divisionIterate_zero]
    rw [map_add, map_sum, hf0, hRr]
    simp only [mul_add, map_add, hAj, hBj]
    have hsumA : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => sA j).symm
    have hsumB : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => sB j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have hAR : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => sA j) sR]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, hsumA, hsumB, hBc, add_right_comm, hAR, sC.tsum_eq_zero_add]
    ring
  · calc ∑ j, wnorm ρ (tS (fun i => MonomialQuotient α j (it α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, wnorm ρ (MonomialQuotient α j (it α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact weightedNorm_tS_le_tsum ρ _
      _ = ∑' i, ∑ j, wnorm ρ (MonomialQuotient α j (it α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, wnorm ρ (it α u f i) :=
          ENNReal.tsum_le_tsum fun i => sum_weightedNorm_Qd_mul_weight_le ρ α (it α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * wnorm ρ f :=
          ENNReal.tsum_le_tsum fun i => weightedNorm_divisionIterate_le h1a h1b ρ α u hu f i
      _ = 2 * wnorm ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : sel α β ≠ none := fun h => not_le_of_sel_eq_none α h j hj
    rw [coeff_seriesTsum]
    simp only [coeff_monomialRemainder, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem prod_min_le (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem prod_min_pos (ρ : σ → ℝ≥0) (hρ : PositiveRadii ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem prod_min_le_one (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem key_pow (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (hcρ : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (hcρ i) _

end Weights

theorem weights_admissible_for_division : B5a := by
  intro σ _ ω hω g α₀ hg h1 hord
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc_def ▸ prod_min_pos ρ hρ
  have hc1 : c ≤ 1 := hc_def ▸ prod_min_le_one ρ
  have hcρ : ∀ i, c ≤ ρ i := fun i => hc_def ▸ prod_min_le ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M : ℝ≥0, wnorm ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, hθ1⟩ := hθ
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have hθct : θ = c * t := by rw [ht_def]; field_simp
  have ht1 : t < m := by
    rw [ht_def, div_lt_iff₀ hc0, mul_comm]
    exact hθ1
  have ht_le1 : t ≤ 1 := ht1.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := ht1.le.trans (hm ▸ min_le_right _ _)
  have htM : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have hwθ : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [hθct]
    push_cast
    rfl
  have hterm : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ hord α hα hg0
        have hk := key_pow ω hω c t hc1 ht_le1 ρ hcρ α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [hwθ]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [hwθ, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc wnorm (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum hterm
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * wnorm ρ g = _
        rw [hMe]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem weierstrass_division_series_of (h1a : B1a) (h1c : B1c) (h4 : B4) (h5a : B5a) : B5b := by
  intro Y _ P μ hP hlow hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, hωd⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [hωd]
  have hgO : g ∈ ConvergentSeries (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((h1a (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have hω0 : ω none = 1 := by rw [hωd]; rfl
  have hω1 : ∀ y, ω (some y) = μ + 1 := by intro y; rw [hωd]; rfl
  have hord : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α hne hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, hω0]
    simp only [hω1, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have hαeq : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply hne
      rw [hαeq, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [hαeq]; exact hlow _ hlt)
  obtain ⟨ρf, hρf, hfρ⟩ := hf
  have hcf0 := prod_min_pos ρf hρf
  have hev := h5a (Option Y) ω hω g α₀ hgO hg1 hord
  have hev2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (ρf k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos hcf0)
  obtain ⟨θ, hθ5, hθ0, hθc⟩ := (hev.and hev2).exists
  have hρpos : PositiveRadii (fun i => θ ^ ω i) := fun i => pow_pos hθ0 _
  have hρle : ∀ i, θ ^ ω i ≤ ρf i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (hθc.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (ρf k) := hθc.le.trans (min_le_right _ _)
      _ ≤ ρf i := prod_min_le ρf i
  have hfB : f ∈ Bρ (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (h1c (Option Y) _ ρf hρle f) hfρ
  obtain ⟨h, r, hfe, hbd, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) hρpos (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => hθ5) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, hρpos, ?_⟩
    rw [((h1a (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : wnorm (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * wnorm (fun i => θ ^ ω i) f := by
      simpa using hbd
    have hb2 : wnorm (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (wt_ne_zero _ hρpos α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra hne
    exact hsupp α hne () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem convergent_series_division : B4 :=
  convergent_series_division_of_norm ZilberPinkModular.B.WeightedPowerSeries.B1a_holds ZilberPinkModular.B.WeightedPowerSeries.B1b_holds

theorem weierstrass_division_series : B5b :=
  weierstrass_division_series_of ZilberPinkModular.B.WeightedPowerSeries.B1a_holds ZilberPinkModular.B.WeightedPowerSeries.B1c_holds convergent_series_division weights_admissible_for_division

end

end ZilberPinkModular.B.PowerSeriesDivision
