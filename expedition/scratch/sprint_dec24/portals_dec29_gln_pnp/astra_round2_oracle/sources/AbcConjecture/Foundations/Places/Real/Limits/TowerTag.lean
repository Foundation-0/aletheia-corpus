module

public import AbcConjecture.Foundations.Places.Real.Limits.SlimSequences
public import AbcConjecture.Foundations.Places.Real.Limits.TagComparison
import AbcConjecture.Foundations.Places.DegreeExistence.Preparation.Elements

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTag
open Arith
variable {A : Arith} {σ : RScale}

theorem abs_cast_zpow {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def towerCol (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem normLe_towerCol {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    NormLe (towerCol x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [towerCol, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, abs_cast_zpow (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem carries_towerCol {z : A.M.F} {r : ℕ} (hz : HarderNarasimhan.IsIntegerLabel z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    Carries (towerCol x r a N) S (N • 1) (towerSub z r) (towerRow x r) := fun w hw => by
  have col : ∀ i, act A.M.W (towerCol x r a N) w i = towerCol x r a N i () • w () := fun i => by simp [act_apply]
  constructor
  · refine SubobjectElements.mem_tensorDirectSum_iff_forall.2 fun i => ?_
    rw [col, towerCol, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [act_smul, act_one, act_apply, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, towerCol,
        Matrix.of_apply, ite_eq_left hj, towerRow, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, towerCol, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [SubobjectElements.mem_bot.1 ((hz.within.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem tower_rank (hl : σ.Cubic lam) (hr : ∀ J, r J ≤ c * lam J) : σ.Cubic fun J => 2 * r J + 1 :=
  (((hl.const_mul c).mono hr).const_mul 2).add σ.cubic_one

theorem tower_norm (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), NormLe (towerRow (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.eventually_pos] with J hJ hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [towerRow, abs_cast_zpow (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJ
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJ c.cast_nonneg

structure TowerData (σ : RScale) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  cubic : σ.Cubic lam
  fin : ∀ J, A.Fin' (z J)
  int : ∀ J, HarderNarasimhan.IsIntegerLabel (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace TowerData
variable (h : TowerData σ lam c z r x ξ)
def tag : RealTag A σ :=
  ⟨fun J => 2 * r J + 1, fun J => towerSub (z J) (r J), fun J => towerRow (x J) (r J),
    fun J => word_towerSub (h.fin J) _, tower_rank h.cubic h.range, tower_norm h.range h.one_le h.lim⟩

theorem sh_sub_le_tag (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.Word (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : sh (ξ * b) (sub S hS) ≤ h.tag := by
  refine sh_sub_le_iff.2 ⟨fun J => towerCol (x J) (r J) (b * lam J) (Npow (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => carries_towerCol (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendsto_log_Npow (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.eventually_pos] with J hJ hu k i
  refine (normLe_towerCol (h.one_le J) _ _ (Npow_pos _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJ

theorem o_le_tag : sh (ξ * -c) o ≤ h.tag :=
  h.sh_sub_le_tag (-c) _ fun J => ((h.int J).within.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem floored : h.tag.IsBoundedBelowTag := ⟨ξ * c, by simpa only [mul_neg] using h.o_le_tag⟩

theorem vol_le {d : Degree A} (R : (sys d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mean * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toNormSys.vol (R.U h.tag) ≤ μ := by
  obtain ⟨C, hC, inf4⟩ := d.ratVolume_towerRow_le
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.cubic.const_mul c).mono h.range).tendsto_div (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * mg (r J)) by rw [mg]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (margin_nonneg₂ _)))
  refine le_of_tendsto_of_tendsto (h.floored.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.eventually_pos] with J hu
  rw [← add_div]
  gcongr
  exact inf4 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end TowerData

end RealTag
end AbcFoundations
