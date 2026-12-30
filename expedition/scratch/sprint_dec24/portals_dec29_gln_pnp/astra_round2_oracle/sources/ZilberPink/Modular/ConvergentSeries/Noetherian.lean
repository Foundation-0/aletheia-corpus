import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.ConvergentSeriesNoetherian

open scoped NNReal ENNReal Topology
open Filter ZilberPinkModular.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem coeff_fun (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem wt_zero' (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem wt_add' (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem wt_ne_zero' {ρ : σ → ℝ≥0} (hρ : PositiveRadii ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem wt_ne_top' (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem wt_coe (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem coeff_le_wnorm (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ wnorm ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem lt_top_of_mul_le {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem wnorm_neg' (ha : B1a) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    wnorm ρ (-f) = wnorm ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem wnorm_sub_le' (ha : B1a) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    wnorm ρ (f - g) ≤ wnorm ρ f + wnorm ρ g := by
  rw [sub_eq_add_neg, ← wnorm_neg' ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem wnorm_sum_le' (ha : B1a) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : wnorm ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, wnorm ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ZilberPinkModular.B.wnorm_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc wnorm ρ (F i + ∑ j ∈ s, F j) ≤ wnorm ρ (F i) + wnorm ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem wnorm_monomial' (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    wnorm ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold wnorm
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem mem_convergentSeries {ρ : σ → ℝ≥0} (hρ : PositiveRadii ρ) {f : MvPowerSeries σ ℂ} (hf : wnorm ρ f < ⊤) :
    f ∈ ConvergentSeries σ := ⟨ρ, hρ, hf⟩

theorem posR_one : PositiveRadii (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem convergentSeries_monomial (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ ConvergentSeries σ :=
  mem_convergentSeries posR_one (by
    rw [wnorm_monomial']
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (wt_ne_top' _ _)))

theorem convergentSeries_zero : (0 : MvPowerSeries σ ℂ) ∈ ConvergentSeries σ :=
  mem_convergentSeries posR_one (by simp [ZilberPinkModular.B.wnorm_zero])

theorem convergentSeries_one : (1 : MvPowerSeries σ ℂ) ∈ ConvergentSeries σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact convergentSeries_monomial 0 1

theorem posR_min {ρ ρ' : σ → ℝ≥0} (h : PositiveRadii ρ) (h' : PositiveRadii ρ') :
    PositiveRadii (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem convergentSeries_add (ha : B1a) (hc : B1c) {f g : MvPowerSeries σ ℂ} (hf : f ∈ ConvergentSeries σ)
    (hg : g ∈ ConvergentSeries σ) : f + g ∈ ConvergentSeries σ := by
  obtain ⟨ρ, hρ, hfρ⟩ := hf
  obtain ⟨ρ', hρ', hgρ⟩ := hg
  refine mem_convergentSeries (posR_min hρ hρ')
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) hfρ
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) hgρ

theorem convergentSeries_mul (hb : B1b) (hc : B1c) {f g : MvPowerSeries σ ℂ} (hf : f ∈ ConvergentSeries σ)
    (hg : g ∈ ConvergentSeries σ) : f * g ∈ ConvergentSeries σ := by
  obtain ⟨ρ, hρ, hfρ⟩ := hf
  obtain ⟨ρ', hρ', hgρ⟩ := hg
  refine mem_convergentSeries (posR_min hρ hρ')
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) hfρ
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) hgρ

theorem convergentSeries_neg (ha : B1a) {f : MvPowerSeries σ ℂ} (hf : f ∈ ConvergentSeries σ) : -f ∈ ConvergentSeries σ := by
  obtain ⟨ρ, hρ, hfρ⟩ := hf
  exact mem_convergentSeries hρ (by rwa [wnorm_neg' ha])

theorem convergentSeries_sub (ha : B1a) (hc : B1c) {f g : MvPowerSeries σ ℂ} (hf : f ∈ ConvergentSeries σ)
    (hg : g ∈ ConvergentSeries σ) : f - g ∈ ConvergentSeries σ := by
  rw [sub_eq_add_neg]
  exact convergentSeries_add ha hc hf (convergentSeries_neg ha hg)

def ConvergentSeriesSubring₂ (ha : B1a) (hb : B1b) (hc : B1c) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := ConvergentSeries σ
  mul_mem' := convergentSeries_mul hb hc
  one_mem' := convergentSeries_one
  add_mem' := convergentSeries_add ha hc
  zero_mem' := convergentSeries_zero
  neg_mem' := convergentSeries_neg ha

theorem mem_convergentSeriesSubring₂ (ha : B1a) (hb : B1b) (hc : B1c) {x : MvPowerSeries σ ℂ} :
    x ∈ ConvergentSeriesSubring₂ ha hb hc σ ↔ x ∈ ConvergentSeries σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def VariablePrime (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem variablePrime_prime (i : σ) : (VariablePrime σ i).Prime := Nat.prime_nth_prime _

theorem Pr_injective₂ : Function.Injective (VariablePrime σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def PrimeProductOfExponent (α : σ →₀ ℕ) : ℕ := ∏ i, VariablePrime σ i ^ α i

theorem Nn_pos (α : σ →₀ ℕ) : 0 < PrimeProductOfExponent α :=
  Finset.prod_pos fun i _ => pow_pos (variablePrime_prime i).pos _

theorem Nn_fact (α : σ →₀ ℕ) (i : σ) : (PrimeProductOfExponent α).factorization (VariablePrime σ i) = α i := by
  classical
  unfold PrimeProductOfExponent
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (variablePrime_prime j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (variablePrime_prime i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (variablePrime_prime j).factorization]
    simp [Finsupp.single_apply, Pr_injective₂.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem Nn_inj : Function.Injective (PrimeProductOfExponent (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← Nn_fact a i, ← Nn_fact b i, h]

open Classical in
def initialExponent (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn PrimeProductOfExponent {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem exists_coeff_ne {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem coeff_initialExponent_ne_zero {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (initialExponent f) f ≠ 0 := by
  have h := exists_coeff_ne hf
  unfold initialExponent
  rw [dif_pos h]
  exact Function.argminOn_mem PrimeProductOfExponent {α | MvPowerSeries.coeff α f ≠ 0} h

theorem primeProduct_initialExponent_lt {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (hne : α ≠ initialExponent f) : PrimeProductOfExponent (initialExponent f) < PrimeProductOfExponent α := by
  have h := exists_coeff_ne hf
  have hle : PrimeProductOfExponent (initialExponent f) ≤ PrimeProductOfExponent α := by
    unfold initialExponent
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn PrimeProductOfExponent {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => hne (Nn_inj e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def rs (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((VariablePrime σ i : ℝ≥0) ^ s)⁻¹

theorem rs_pos (s : ℕ) : PositiveRadii (rs σ s) := fun i => by
  unfold rs
  have : (0 : ℝ≥0) < (VariablePrime σ i : ℝ≥0) := by exact_mod_cast (variablePrime_prime i).pos
  positivity

theorem wt_rs_eq_inv_primeProduct_pow (s : ℕ) (α : σ →₀ ℕ) :
    wt (rs σ s) α = ((((PrimeProductOfExponent α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [wt_coe]
  congr 1
  unfold rs PrimeProductOfExponent
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem rs_le_inv_two_pow (s : ℕ) (i : σ) : rs σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold rs
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (VariablePrime σ i : ℝ≥0) := by exact_mod_cast (variablePrime_prime i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem eventually_radii_lt (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, rs σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (rs_le_inv_two_pow s i) hs

theorem ev_wnorm (hc : B1c) (t : MvPowerSeries σ ℂ) (ht : t ∈ ConvergentSeries σ) :
    ∀ᶠ s in atTop, wnorm (rs σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, rs σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (eventually_radii_lt (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section Lead

variable {σ : Type} [Fintype σ]

theorem ev_lead (ha : B1a) (hc : B1c) (g : MvPowerSeries σ ℂ) (hg : g ∈ ConvergentSeries σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → PrimeProductOfExponent a < PrimeProductOfExponent α) :
    ∀ᶠ s in atTop, wnorm (rs σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (rs σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with hu_def
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → PrimeProductOfExponent a + 1 ≤ PrimeProductOfExponent α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (ev_wnorm hc u (convergentSeries_sub ha hc hg (convergentSeries_monomial a 1))).exists
  set M : ℝ≥0 := (wnorm (rs σ s₀) u).toNNReal with hM
  have hMeq : wnorm (rs σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((PrimeProductOfExponent a : ℕ) : ℝ≥0) with hc_def
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast Nn_pos a
  set d : ℝ≥0 := c + 1 with hd_def
  have hbound : ∀ t : ℕ, wnorm (rs σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← hMeq]
    unfold wnorm
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [wt_rs_eq_inv_primeProduct_pow, wt_rs_eq_inv_primeProduct_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((PrimeProductOfExponent α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 hs2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs2
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [wt_rs_eq_inv_primeProduct_pow, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end Lead

section Basis

variable {σ : Type} [Fintype σ]

theorem coeff_const_mul (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem std_basis (ha : B1a) (hb : B1b) (hc : B1c) (I : Ideal (ConvergentSeriesSubring₂ ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ ConvergentSeries σ, (⟨g a, hg⟩ : ConvergentSeriesSubring₂ ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → PrimeProductOfExponent a < PrimeProductOfExponent α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ initialExponent (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ initialExponent (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have hPWO : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have hMfin : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy hne hle
      exact hne (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → ConvergentSeriesSubring₂ ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have hpick : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      initialExponent (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨hMfin.toFinset, g, ?_, ?_, ?_⟩
  · intro a haA
    have haE : a ∈ E := ((Set.Finite.mem_toFinset hMfin).1 haA).1
    refine ⟨convergentSeries_mul hb hc (convergentSeries_monomial _ _) (pick a).2, ?_⟩
    have : (⟨g a, convergentSeries_mul hb hc (convergentSeries_monomial _ _) (pick a).2⟩ : ConvergentSeriesSubring₂ ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          convergentSeries_monomial _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (hpick a haE).1
  · intro a haA
    have haE : a ∈ E := ((Set.Finite.mem_toFinset hMfin).1 haA).1
    obtain ⟨-, hne, hini⟩ := hpick a haE
    have hmem := coeff_initialExponent_ne_zero hne
    rw [hini] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [coeff_const_mul, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [coeff_const_mul] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := primeProduct_initialExponent_lt hne hα' (by rw [hini]; exact hαa)
      rwa [hini] at this
  · intro f hf hf0
    have hE : initialExponent (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, hf0, rfl⟩
    obtain ⟨m, hm, hmin⟩ := hPWO.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset hMfin).2 hmin, hm⟩

theorem two_mul_lt_top {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem core_div (ha : B1a) (hb : B1b) (hc : B1c) (h4 : B4) (I : Ideal (ConvergentSeriesSubring₂ ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (hgI : ∀ a ∈ A, ∃ hg : g a ∈ ConvergentSeries σ, (⟨g a, hg⟩ : ConvergentSeriesSubring₂ ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → PrimeProductOfExponent a < PrimeProductOfExponent α)
    (hmin : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ initialExponent (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, wnorm (rs σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ ConvergentSeries σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, wnorm (rs σ s) (q a) * wt (rs σ s) (a : σ →₀ ℕ) ≤
          2 * wnorm (rs σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have hev : ∀ᶠ s in atTop, ∀ a : A,
      wnorm (rs σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (rs σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      ev_lead ha hc (g a) (hgI a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [hev] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, hrem⟩ := h4 σ A (rs σ s) (rs_pos s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have hfr' : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have hhO : ∀ a, h a ∈ ConvergentSeries σ := by
    intro a
    refine mem_convergentSeries (rs_pos s) (lt_top_of_mul_le (wt_ne_zero' (rs_pos s) (a : σ →₀ ℕ)) ?_
      (two_mul_lt_top hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => wnorm (rs σ s) (h a) *
      wt (rs σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : ConvergentSeriesSubring₂ ha hb hc σ := f - ∑ a, (⟨h a, (mem_convergentSeriesSubring₂ ha hb hc).2 (hhO a)⟩ : ConvergentSeriesSubring₂ ha hb hc σ) *
    ⟨g a, (mem_convergentSeriesSubring₂ ha hb hc).2 (hgI a a.2).1⟩
  have hrrI : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (hgI a a.2).2)
  have hrr : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [hfr']
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, haA, hle⟩ := hmin rr hrrI (by rw [hrr]; exact hr)
    rw [hrr] at hle
    exact hrem (initialExponent r) (coeff_initialExponent_ne_zero hr) ⟨a, haA⟩ hle
  exact ⟨h, hhO, by rw [hfr', hr0, add_zero], hbound⟩

end Basis

section B6

theorem B6a_of (ha : B1a) (hb : B1b) (hc : B1c) (h4 : B4) : B6a := by
  intro σ K _ _ J _ a haO ε hε
  classical
  let a' : ∀ k, J k → ConvergentSeriesSubring₂ ha hb hc σ := fun k j => ⟨a k j, (mem_convergentSeriesSubring₂ ha hb hc).2 (haO k j)⟩
  let I : K → Ideal (ConvergentSeriesSubring₂ ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g hgI hlead hmin using fun k => std_basis ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → ConvergentSeriesSubring₂ ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (mem_convergentSeriesSubring₂ ha hb hc).2 (hgI k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (hgI k e e.2).2
  choose c hcsum using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    core_div ha hb hc h4 (I k) (A k) (g k) (hgI k) (hlead k) (hmin k)
  have E3 : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      wnorm (rs σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => ev_wnorm hc _ (c k e j).2
  obtain ⟨s, hs1, hs2, hs3⟩ := ((eventually_radii_lt (σ := σ) ε hε).and (E2.and E3)).exists
  set ρ := rs σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * wnorm ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * wnorm ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (two_mul_lt_top (hs3 k e j)).ne (wt_ne_zero' (rs_pos s) _)).ne
  refine ⟨ρ, rs_pos s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf hfid
  have hfO : f ∈ ConvergentSeries σ := mem_convergentSeries (rs_pos s) hf
  have hfI : (⟨f, (mem_convergentSeriesSubring₂ ha hb hc).2 hfO⟩ : ConvergentSeriesSubring₂ ha hb hc σ) ∈ I k := by
    obtain ⟨h, hhO, hfh⟩ := hfid
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (mem_convergentSeriesSubring₂ ha hb hc).2 (hhO j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, hqO, hfq, hqb⟩ := hs2 k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (hcsum k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, wnorm ρ (q e) ≤ 2 * wnorm ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (wt_ne_zero' (rs_pos s) _))
        (Or.inl (wt_ne_top' _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => wnorm ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc wnorm ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, wnorm ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := wnorm_sum_le' ha ρ _ _
      _ ≤ ∑ e : A k, wnorm ρ (q e) * wnorm ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * wnorm ρ f / wt ρ (e : σ →₀ ℕ)) *
            wnorm ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * wnorm ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * wnorm ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * wnorm ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem B6b_of (ha : B1a) (hb : B1b) (hc : B1c) (h4 : B4) : B6b := by
  intro σ _ S hS
  classical
  let S' : Set (ConvergentSeriesSubring₂ ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (ConvergentSeriesSubring₂ ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, hgI, hlead, hmin⟩ := std_basis ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (ConvergentSeriesSubring₂ ha hb hc σ), (↑T : Set (ConvergentSeriesSubring₂ ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (mem_convergentSeriesSubring₂ ha hb hc).2 (hgI e e.2).1⟩ : ConvergentSeriesSubring₂ ha hb hc σ) ∈
        Submodule.span (ConvergentSeriesSubring₂ ha hb hc σ) (↑T : Set (ConvergentSeriesSubring₂ ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (hgI e e.2).2
  choose T hTS hTmem using hT
  let Tall : Finset (ConvergentSeriesSubring₂ ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨Tall.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have hfO : f ∈ ConvergentSeries σ := hS hf
    have hfI : (⟨f, (mem_convergentSeriesSubring₂ ha hb hc).2 hfO⟩ : ConvergentSeriesSubring₂ ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, hs2⟩ :=
      ((core_div ha hb hc h4 I A g hgI hlead hmin).and (ev_wnorm hc f hfO)).exists
    obtain ⟨q, hqO, hfq, -⟩ := hs1 _ hfI hs2
    have hspan : (⟨f, (mem_convergentSeriesSubring₂ ha hb hc).2 hfO⟩ : ConvergentSeriesSubring₂ ha hb hc σ) ∈
        Submodule.span (ConvergentSeriesSubring₂ ha hb hc σ) (↑Tall : Set (ConvergentSeriesSubring₂ ha hb hc σ)) := by
      have : (⟨f, (mem_convergentSeriesSubring₂ ha hb hc).2 hfO⟩ : ConvergentSeriesSubring₂ ha hb hc σ) =
          ∑ e : A, (⟨q e, (mem_convergentSeriesSubring₂ ha hb hc).2 (hqO e)⟩ : ConvergentSeriesSubring₂ ha hb hc σ) *
            ⟨g e, (mem_convergentSeriesSubring₂ ha hb hc).2 (hgI e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (hTmem e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 hspan
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ ConvergentSeries σ then
      ((cf ⟨x, (mem_convergentSeriesSubring₂ ha hb hc).2 hx⟩ : ConvergentSeriesSubring₂ ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact convergentSeries_zero
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (Tall.image Subtype.val) (fun x => (if hx : x ∈ ConvergentSeries σ then
        ((cf ⟨x, (mem_convergentSeriesSubring₂ ha hb hc).2 hx⟩ : ConvergentSeriesSubring₂ ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ ConvergentSeries σ := y.2
      rw [dif_pos hy]

end B6

section Slices

variable {Λ X : Type}

abbrev sx (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem sumExp_splitExponent (e : Λ ⊕ X →₀ ℕ) : sumExp (sx e).1 (sx e).2 = e := by
  simp [sumExp, sx]

theorem sx_sumExp_eq_pair (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : sx (sumExp γ β) = (γ, β) := by
  simp [sumExp, sx]

theorem sumExp_inl (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : sumExp γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem sumExp_inr (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : sumExp γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem sumExp_add (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    sumExp γ β + sumExp γ' β' = sumExp (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [sumExp_inl, sumExp_inr]

theorem sumExp_le {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    sumExp γ β ≤ sumExp γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, sumExp_inl, sumExp_inr]

theorem sumExp_sub (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    sumExp γ β - sumExp γ' β' = sumExp (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [sumExp_inl, sumExp_inr]

theorem sumExp_inj {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    sumExp γ β = sumExp γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg sx h
    rw [sx_sumExp_eq_pair, sx_sumExp_eq_pair] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem splitExponent_add (P Q : Λ ⊕ X →₀ ℕ) : sx (P + Q) = sx P + sx Q := by
  rw [← sumExp_splitExponent P, ← sumExp_splitExponent Q, sumExp_add, sx_sumExp_eq_pair, sx_sumExp_eq_pair, sx_sumExp_eq_pair]
  rfl

theorem coeff_slice (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (sumExp γ β) F := rfl

theorem slice_ext {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (sx e).1) (h (sx e).2)
  rwa [coeff_slice, coeff_slice, sumExp_splitExponent] at this

theorem slice_sum {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [coeff_slice, map_sum, map_sum]
  simp only [coeff_slice]

theorem coeff_includeLeftSeries_of_eq_zero (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (sx e).2 = 0) :
    MvPowerSeries.coeff e (includeLeftSeries (X := X) a) = MvPowerSeries.coeff (sx e).1 a := by
  change includeLeftSeries (X := X) a e = _
  simp only [includeLeftSeries]
  rw [if_pos h]

theorem coeff_includeLeftSeries_of_ne_zero (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (sx e).2 ≠ 0) :
    MvPowerSeries.coeff e (includeLeftSeries (X := X) a) = 0 := by
  change includeLeftSeries (X := X) a e = _
  simp only [includeLeftSeries]
  rw [if_neg h]

theorem slice_includeLeftSeries_mul (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (includeLeftSeries a * V) η = a * slice V η := by
  classical
  ext δ
  rw [coeff_slice, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [coeff_slice]
  have hval : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (sumExp p.2 η) V =
        MvPowerSeries.coeff (sumExp p.1 0) (includeLeftSeries (X := X) a) *
          MvPowerSeries.coeff (sumExp p.2 η) V := by
    intro p
    rw [coeff_includeLeftSeries_of_eq_zero a _ (by rw [sx_sumExp_eq_pair]), sx_sumExp_eq_pair]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (sumExp p.1 0, sumExp p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [sumExp_add, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, sumExp_inj] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP hne
    have h1 : (sx P.1).2 = 0 := by
      by_contra h
      apply hne
      rw [coeff_includeLeftSeries_of_ne_zero a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg sx hP
    rw [splitExponent_add, sx_sumExp_eq_pair] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have hPeq : (sumExp (sx P.1).1 0, sumExp (sx P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show sumExp (sx P.1).1 0 = P.1
        rw [← h1, sumExp_splitExponent]
      · show sumExp (sx P.2).1 η = P.2
        rw [← hsx.2, sumExp_splitExponent]
    refine ⟨((sx P.1).1, (sx P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, hPeq⟩
    rw [hval]
    have e1 : sumExp ((sx P.1).1, (sx P.2).1).1 0 = P.1 := congrArg Prod.fst hPeq
    have e2 : sumExp ((sx P.1).1, (sx P.2).1).2 η = P.2 := congrArg Prod.snd hPeq
    rw [e1, e2]
    exact hne
  · intro p _ _
    exact hval p

theorem slice_rightMonomial_mul (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (rightMonomial γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [coeff_slice, rightMonomial, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (sumExp_le.2 ⟨zero_le, h⟩), if_pos h, one_mul, sumExp_sub, tsub_zero,
      coeff_slice]
  · rw [if_neg (fun h' => h (sumExp_le.1 h').2), if_neg h, map_zero]

theorem slice_term (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (includeLeftSeries c * rightMonomial γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show includeLeftSeries c * rightMonomial γ * V = rightMonomial γ * (includeLeftSeries c * V) by ring, slice_rightMonomial_mul]
  split_ifs
  · rw [slice_includeLeftSeries_mul]
  · rfl

end Slices

section B7

theorem B7_of (ha : B1a) (hb : B1b) (hc : B1c) (h3b : B3b) (h6a : B6a) (h6b : B6b) : B7 := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, hρ₀, hΦfin⟩ := hΦ
  let ρL : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let ρX : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have hρL : PositiveRadii ρL := fun i => hρ₀ _
  have hρX : PositiveRadii ρX := fun i => hρ₀ _
  have hρ₀eq : ρ₀ = Sum.elim ρL ρX := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with ha_def
  have haO : ∀ β, a β ∈ ConvergentSeries Λ := by
    intro β
    refine mem_convergentSeries hρL (lt_top_of_mul_le (wt_ne_zero' hρX β) ?_ hΦfin)
    rw [hρ₀eq, h3b Λ X ρL ρX Φ]
    exact ENNReal.le_tsum (f := fun β => wnorm ρL (a β) * wt ρX β) β
  let a' : (X →₀ ℕ) → ConvergentSeriesSubring₂ ha hb hc Λ := fun β => ⟨a β, (mem_convergentSeriesSubring₂ ha hb hc).2 (haO β)⟩
  let Jb : (X →₀ ℕ) → Ideal (ConvergentSeriesSubring₂ ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let Aset : Set (X →₀ ℕ) := {β | a' β ∉ Jb β}
  have hAfin : Aset.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding Aset hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE Aset) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have hβinj : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have hβlt : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (hβinj h))
    obtain ⟨F, hFS, hGeneratingGradedModule⟩ := h6b Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact haO _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => hFS hx
    choose! nF hnF using hFn
    set N := F.sup nF with hN
    have hmemJ : a' (β (N + 1)) ∈ Jb (β (N + 1)) := by
      obtain ⟨h, hhO, hsum⟩ := hGeneratingGradedModule (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (mem_convergentSeriesSubring₂ ha hb hc).2 (hhO x)⟩ :
          ConvergentSeriesSubring₂ ha hb hc Λ) * a' (β (nF x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (mem_convergentSeriesSubring₂ ha hb hc).2 (hhO x)⟩ :
          ConvergentSeriesSubring₂ ha hb hc Λ) * a' (β (nF x)) : ConvergentSeriesSubring₂ ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (nF x))
        rw [hnF x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (nF x), hβlt _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 hmemJ
  set A : Finset (X →₀ ℕ) := hAfin.toFinset with hA_def
  have hmemA : ∀ β, β ∈ A ↔ a' β ∉ Jb β := fun β => hAfin.mem_toFinset
  have hAne : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (hmemA β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (Jb β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ Jb β := not_not.1 ((hmemA β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ ρL i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρL,
        (Finset.lt_inf'_iff _).2 fun i _ => hρL i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨ρΛ, hρΛ, hρΛlt, C, hC⟩ := h6a Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => haO _) ε hε
  have hle : ∀ x, Sum.elim ρΛ ρX x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (hρΛlt i).le.trans (hεle i)
    | inr i => exact le_rfl
  have hSa : ∑' β, wnorm ρΛ (a β) * wt ρX β < ⊤ := by
    rw [← h3b Λ X ρΛ ρX Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) hΦfin
  have haB : ∀ β, wnorm ρΛ (a β) < ⊤ := fun β =>
    lt_top_of_mul_le (wt_ne_zero' hρX β)
      (ENNReal.le_tsum (f := fun β => wnorm ρΛ (a β) * wt ρX β) β) hSa
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, wnorm ρΛ (h j) ≤ (C : ℝ≥0∞) * wnorm ρΛ (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (haB β) ?_
    have hset : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [hset, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr hrsum hrbound using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [hrsum β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ hne
        by_contra hle
        apply hne
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : wnorm ρΛ (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ ρΛ 0 0 0).2.2
  have H3 : ∀ γ η, wnorm ρΛ (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * wnorm ρΛ (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, ZilberPinkModular.B.wnorm_zero]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (hrbound _ _)
      · rw [dif_neg h, ZilberPinkModular.B.wnorm_zero]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (sx e).1 (H ((sx e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [coeff_slice]
    show MvPowerSeries.coeff (sx (sumExp δ η)).1 (H ((sx (sumExp δ η)).2 + γ) γ) = _
    rw [sx_sumExp_eq_pair]
  have hpos : PositiveRadii (Sum.elim ρΛ ρX) := by
    intro x
    cases x with
    | inl i => exact hρΛ i
    | inr i => exact hρX i
  have hUO : ∀ γ, U γ ∈ ConvergentSeries (Λ ⊕ X) := by
    intro γ
    refine mem_convergentSeries hpos ?_
    rw [h3b Λ X ρΛ ρX (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt ρX η = wt ρX (η + γ) * (wt ρX γ)⁻¹ := by
      intro η
      rw [wt_add', mul_assoc, ENNReal.mul_inv_cancel (wt_ne_zero' hρX γ) (wt_ne_top' _ _),
        mul_one]
    calc ∑' η, wnorm ρΛ (H (η + γ) γ) * wt ρX η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * wnorm ρΛ (a (η + γ))) * wt ρX η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (H3 γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt ρX η + (C : ℝ≥0∞) *
            ((∑' η, wnorm ρΛ (a (η + γ)) * wt ρX (η + γ)) * (wt ρX γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [wt_zero']
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => wnorm ρΛ (a β) * wt ρX β)) hSa
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (wt_ne_zero' hρX γ))
  refine ⟨A, U, fun β hβ => hAne β hβ, fun β hβ => ⟨hUO β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply slice_ext
    intro β
    rw [slice_sum]
    simp_rw [slice_term, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra hne
        exact h (H2 β γ hne)
      rw [this, zero_mul]

end B7

theorem B7_of_B4 (ha : B1a) (hb : B1b) (hc : B1c) (h3b : B3b) (h4 : B4) : B7 :=
  B7_of ha hb hc h3b (B6a_of ha hb hc h4) (B6b_of ha hb hc h4)

end

end ZilberPinkModular.B.ConvergentSeriesNoetherian
