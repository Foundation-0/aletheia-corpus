module

public import AbcConjecture.Foundations.JetTheory.BandMoments.DigitBandVariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] (D : Digits W)
namespace Digits
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedBorelProfile p (γ α))
  {E : σ → NameSampleSpace → ZMod p} (hE : Unif fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Fil.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.band (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem rep_others (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.bandBoxSum (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, bandBoxSum] using rep_finsetBox (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem allMom_others (j : σ) : HasAllMoments ν fun ω => ∑ i, X i ω - X j ω :=
  have mom := fun α => D.allMom (hγ α) (hE.one α) (rep α)
  (HasAllMoments.sum _ fun α _ => mom α).sub (mom j)

private theorem centred (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have unif := hE.reindex (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.fix_bandSum (fun i : {i // i ≠ j} => hγ i) unif
  have orth := D.inner_band_eq_zero_of_fix (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_mul_eq_zero (hγ j) (hE.one j) unif.1 fix fix orth orth (rep j) (D.rep_others rep j)
    (D.rep_others rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.allMom (hγ j) (hE.one j) (rep j)).mul ((D.allMom_others hγ hE rep j).pow n)).integrable

private theorem variance (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    nrm (D.band (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.allMom_others hγ hE rep j).pow n
  exact Fil.Flat.integral_sq_mul (rep j) (D.rep_others rep j) (fun a => D.sqRest_eq (fun i : {i // i ≠ j} => hγ i)
    (hE.reindex (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.allMom (hγ j) (hE.one j) (rep j)).pow 2).mul others).integrable others.integrable

private theorem level_pow_le (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, nrm (D.band (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.band (γ j) (E j)).law) := by
  simp only [fun j => Fil.Flat.integral_law (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact integral_sum_pow_le (fun α => D.allMom (hγ α) (hE.one α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.centred hγ hE rep) fun j => D.variance hγ hE rep hp j _
end Flat

theorem integrable_pow_bandSum (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.bandBoxSum γ E).law := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat hE id γ hγ
  exact (Fil.Flat.integrable_law (rep_finsetBox _ rep) (by fun_prop)).2
    ((HasAllMoments.sum _ fun α _ => D.allMom (hγ α) (hE.one α) (rep α)).pow n).integrable

theorem sum_nrm_sq_le : ∑ α, nrm (D.band (γ α) (E α)) ^ 2 ≤ nrm (D.bandBoxSum γ E) ^ 2 := by
  rw [← coneInner_self (D.bandBoxSum γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (inner_finsetBoxSum _ _ _)
  rw [coneInner_comm, ← coneInner_self]
  refine le_trans ?_ (inner_finsetBoxSum _ _ _)
  exact Finset.single_le_sum (f := fun β => ip (D.band (γ α) (E α)) (D.band (γ β) (E β))) (fun β _ =>
    inner_nonneg_of_le_self (D.isNormalPoint₂ (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.one α) ((D.fix_band_of_unif (hγ β) hE β).inPlus hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem law_band_eq_of_uniform (α : σ) {e e' : NameSampleSpace → ZMod p} (he : Unif e) (he' : Unif e') :
    (D.band (γ α) e).law = (D.band (γ α) e').law := by
  obtain ⟨g, rfl⟩ := conj' he.1 he'.1 fun c => (he.2 c).trans (he'.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (g_mean g _).1]

theorem moment_le_of_pow (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.bandBoxSum γ E).law ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, nrm (D.band (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.bandBoxSum γ E).law) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.band (γ α) (E α)).law) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have tq : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right tq, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', hE'⟩ := exists_unif_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hE'
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat hE' id (fun j => γ j.1) fun j => hγ j.1
  have left : FiniteLengthSystem.mapFiltration₂ φ hφ (finsetBoxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.bandBoxSum γ E := by
    rw [mapFiltration_finsetBox]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (FiniteLengthSystem.mapFiltration₂ ψ hψ (finsetBoxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [mapFiltration_finsetBox]
    refine rep_finsetBox _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.band_comp_rotation_of_even_pow (hγ α) (hE'.one _) hq, ← root]
    exact Φ.smul _ (rep_finsetBox _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.bandBoxSum γ E).law = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, law_mapFiltration₂, ← law_mapFiltration₂ ψ hψ, Fil.Flat.integral_law right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have laws : ∀ j : Σ _ : σ, Fin q, (D.band (γ j.1) (E' j)).law = (D.band (γ j.1) (E j.1)).law := fun j =>
    D.law_band_eq_of_uniform hγ j.1 (hE'.one j) (hE.one j.1)
  have main := D.level_pow_le (fun j => hγ j.1) hE' rep hp tpos m
  simp only [Fil.nrm_sq_eq, laws, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.band (γ j.1) (E j.1)).law),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [Fil.nrm_sq_eq, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.band (γ α) (E α)).law) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.band (γ α) (E α)).law) * tq

theorem moment_le (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.bandBoxSum γ E).law ≤
    (2 * m + 1) * (nrm (D.bandBoxSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.bandBoxSum γ E).law) := by
  set c := ∑ α, nrm (D.band (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.bandBoxSum γ E).law
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.band (γ α) (E α)).law
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.moment_le_of_pow hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.sum_nrm_sq_le hγ hE)

theorem subGaussian_bandSum (hp : 3 ≤ p) : HasSubGaussianMoments (D.bandBoxSum γ E) := fun k => by
  refine ⟨D.integrable_pow_bandSum hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((Fil.law_univ (D.bandBoxSum γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Fil.nrm_sq_eq]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.moment_le hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end Digits

end AbcFoundations.JetTheory
