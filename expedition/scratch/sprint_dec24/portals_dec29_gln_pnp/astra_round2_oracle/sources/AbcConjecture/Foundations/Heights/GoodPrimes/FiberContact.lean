module

public import AbcConjecture.Foundations.Heights.Transfer.FiberBounds
public import AbcConjecture.Foundations.Heights.GoodPrimes.PrimePlace
import AbcConjecture.Foundations.HarderNarasimhan.ContactBound
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.PlaceIncrements.Limits

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
namespace GoodPrimes

theorem exists_tau {A : Arith} {d : Degree A} {C : ℝ} (hG : d.ContactLaw C) {k : ℕ} (hk : 2 ≤ k) (E : Arith.IntegerNodeData A k)
    (off : E.Off (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.Off (qq (ℓ, 1)) → A.Fin' z' → HarderNarasimhan.IsIntegerLabel z' ρ →
      HCone.nrm (E.fib (qq (0, 1))).ctr ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.fib (qq (0, 1))) * HCone.nrm (E.fib (qq (0, 1))).ctr - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.fib (qq (ℓ, 1))) ((A.pl ℓ).nu z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ offℓ fin int => ?_⟩
  simp only [qq, Int.cast_zero, Int.cast_one] at offℓ ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) offℓ fin int
  have ct := HarderNarasimhan.ct A.mass E.toData hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := Fil.dist_centered_le₂ (A.pl ℓ).mass_one z' ((k : ℝ≥0)⁻¹ • E.fib (0, 1))
  rw [Fil.centering_smul] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at ct
  linarith [mul_le_mul_of_nonneg_right short (HCone.nrm_nonneg (E.fib (0, 1)).ctr)]

variable {R : Regime} {S : Setup R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.FibData Z α γ w k N a)

theorem off_of_ne {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).Off (qq (s, 1)) := by
  refine ⟨fun e => by simpa [qq] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).lin v (qq (s, 1)) = (s - N v : ℤ) := by
    simp [HarderNarasimhan.Data.lin, (F.E i).cast, F.gz, intCastMatrix₂, qq, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem tau_bound_le : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).RR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).RR) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto Regime.tendsto_J).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((height_isBigO F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.D_mv _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).RR : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := TameOperations.ceil_isBigO_range (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((TameOperations.lam_isBigO_range S).const_mul_left _) 0
    refine .of_bound' ((range_le (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [HarderNarasimhan.Data.RR, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).RR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).RR : ℝ) = (2 * F.H * (F.E i).RR : ℕ) := by norm_cast
    rw [F.H_eq, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine le_pow_of_isBigO (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem generic_contact (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.Rep y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).fib (qq (0, 1))) : R.Generic fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.Rep y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).fib (qq (P i, 1))) →
      nrm x₀ ^ 2 / k - dist (S.clip a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * nrm x₀ ≤
        (S.place (.fin P)).auxiliaryFunction₃ x ((S.place (.fin P)).ν (S.clip a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    exists_tau S.hA.contact hk (F.E i) (by simpa [qq] using off_of_ne F (fun v => (hN v).ne') i)
  have small := R.mostPrimes_le_of_sum_le τ₀ (.of_forall nonneg) ((tau_bound_le F).mono fun i hi s => (sum i s).trans hi)
  refine ((Regime.generic_of_mostPrimes small).and Regime.generic_admissible_prime_place).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, near, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (nrm x₀)) := hy₀.tendsto_nrm.2.1
  have gap := (Setup.Rep.tendsto_dist_rep_div (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (TameOperations.lam_top S))
  have left := (((norm.pow 2).div_const k).sub (gap.mul norm)).sub (tendsto_div_lam_sq S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_busemann_nu hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, range_le hρ, TameOperations.one_le_J R] with i ⟨eq, hτ⟩ e e₀ h₁ hJ
  have main := law i (ℓ i) (F.zt i) (ρ i) (off_of_ne F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hJ two_ne_zero
  have tri := mul_le_mul_of_nonneg_right ((dist_triangle (F.zt i) (y' i) _).trans (add_le_add le_rfl (near i)))
    (HCone.nrm_nonneg (y₀ i).ctr)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := HCone.nrm (y₀ i).ctr ^ 2 / k -
    (dist (F.zt i) (y' i) + 2) * HCone.nrm (y₀ i).ctr - 2) (by linarith) (by positivity))
  ring

end GoodPrimes
end AbcFoundations.Heights
