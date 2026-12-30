import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

noncomputable section
namespace PCurvatureTheory.Abel.Lowest
open MvPowerSeries Finset
variable {K σ : Type} [Field K] {f g : MvPowerSeries σ K} {α β : σ →₀ ℕ}

section
variable {o : MonomialOrder σ}

def From (o : MonomialOrder σ) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : Prop := ∀ β, coeff β f ≠ 0 → o.toSyn α ≤ o.toSyn β

theorem exists_from (o : MonomialOrder σ) (h : f ≠ 0) : ∃ α, coeff α f ≠ 0 ∧ From o f α := by
  obtain ⟨α, h⟩ := exists_minimalFor_of_wellFoundedLT (fun α => coeff α f ≠ 0) o.toSyn ((ne_zero_iff_exists_coeff_ne_zero f).1 h)
  exact ⟨α, h.1, fun β hβ => (le_total _ _).elim id (h.2 hβ)⟩

theorem From.mul (hf : From o f α) (hg : From o g β) : From o (f * g) (α + β) := fun γ h => by
  classical
  rw [coeff_mul] at h
  obtain ⟨p, hp, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← mem_antidiagonal.1 hp, map_add, map_add]
  exact add_le_add (hf _ (left_ne_zero_of_mul h)) (hg _ (right_ne_zero_of_mul h))

theorem From.coeff_mul (hf : From o f α) (hg : From o g β) : coeff (α + β) (f * g) = coeff α f * coeff β g := by
  classical
  rw [MvPowerSeries.coeff_mul, sum_eq_single_of_mem (α, β) (by simp)]
  intro p hp hne
  contrapose! hne
  have := (add_eq_add_iff_eq_and_eq (hf _ (left_ne_zero_of_mul hne)) (hg _ (right_ne_zero_of_mul hne))).1
    (by rw [← map_add, ← map_add, mem_antidiagonal.1 hp])
  exact Prod.ext (o.toSyn.injective this.1.symm) (o.toSyn.injective this.2.symm)

end

theorem exists_coeff_pow_mul [Finite σ] (hf : f ≠ 0) : ∃ γ, coeff γ f ≠ 0 ∧ ∀ (g : MvPowerSeries σ K) β, coeff β g ≠ 0 →
    ∃ α : σ →₀ ℕ, α.degree ≤ β.degree ∧ coeff α g ≠ 0 ∧ ∀ k : ℕ, coeff (k • γ + α) (f ^ k * g) = coeff γ f ^ k * coeff α g := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT σ
  obtain ⟨γ, h0, hγ⟩ := exists_from .degLex hf
  refine ⟨γ, h0, fun g β hβ => ?_⟩
  obtain ⟨α, h1, hα⟩ := exists_from (f := g) .degLex (by rintro rfl; simp at hβ)
  refine ⟨α, Finsupp.DegLex.monotone_degree (hα β hβ), h1, fun k => And.right (a := From .degLex (f ^ k * g) (k • γ + α)) ?_⟩
  induction k with
  | zero => simpa using hα
  | succ k ih =>
    simp only [succ_nsmul', pow_succ', add_assoc, mul_assoc]
    exact ⟨hγ.mul ih.1, by rw [hγ.coeff_mul ih.1, ih.2]⟩

def Near (c : K) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : Prop :=
  ∀ β : σ →₀ ℕ, β.degree ≤ α.degree → coeff β f = coeff β (monomial α (c ^ α.degree))

variable {c : K}

theorem Near.one : Near c (1 : MvPowerSeries σ K) 0 := fun β _ => by simp

theorem Near.mul (hf : Near c f α) (hg : Near c g β) : Near c (f * g) (α + β) := fun γ h => by
  classical
  rw [map_add, pow_add, ← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, map_add, map_add] at h
  by_cases h1 : p.1.degree < α.degree
  · rw [hf _ h1.le, coeff_monomial_ne (ne_of_apply_ne _ h1.ne), zero_mul, zero_mul]
  by_cases h2 : p.2.degree < β.degree
  · rw [hg _ h2.le, coeff_monomial_ne (ne_of_apply_ne _ h2.ne), mul_zero, mul_zero]
  rw [hf _ (by omega), hg _ (by omega)]

theorem Near.pow (hf : Near c f α) : ∀ n : ℕ, Near c (f ^ n) (n • α)
  | 0 => by simpa using Near.one
  | n + 1 => by simpa only [pow_succ, succ_nsmul] using (hf.pow n).mul hf

variable [Finite σ] {μ : σ → MvPowerSeries σ K} (hμ : ∀ i, 2 ≤ (μ i - c • X i).order)
include hμ

theorem hasSubst : HasSubst μ := hasSubst_of_constantCoeff_zero fun i => by
  simpa using coeff_of_lt_order (d := 0) (lt_of_lt_of_le (by simp) (hμ i))

theorem coeff_subst_of_le (h : α.degree ≤ f.order) : coeff α (subst μ f) = c ^ α.degree * coeff α f := by
  have h1 (i) : Near c (μ i) (.single i 1) := fun β hβ => by
    rw [Finsupp.degree_single] at hβ ⊢
    have := coeff_of_lt_order (d := β) (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hβ) (hμ i))
    rw [map_sub, sub_eq_zero] at this
    rw [this, X, ← map_smul, smul_eq_mul, mul_one, pow_one]
  have h2 (β : σ →₀ ℕ) : Near c (β.prod fun i n => μ i ^ n) β := by
    induction β using Finsupp.induction_linear with
    | zero => simpa using Near.one
    | add a b ha hb => rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add])]; exact ha.mul hb
    | single i n => simpa using (h1 i).pow n
  rw [coeff_subst (hasSubst hμ), finsum_eq_single _ α, h2 α α le_rfl, coeff_monomial_same, smul_eq_mul, mul_comm]
  intro β hβ
  by_cases h0 : coeff β f = 0
  · rw [h0, zero_smul]
  rw [h2 β α (by exact_mod_cast h.trans (order_le h0)), coeff_monomial_ne hβ.symm, smul_zero]

end PCurvatureTheory.Abel.Lowest
