module

public import AbcConjecture.Foundations.JetTheory.BandMoments.EvenMoments
public import AbcConjecture.Foundations.Preliminaries.Probability.Stein
import all AbcConjecture.Foundations.JetTheory.BandMoments.EvenMoments

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open JetTheory HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] (D : Digits W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedBorelProfile p (γ α))
  {E : σ → NameSampleSpace → ZMod p} (hE : Unif fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Fil.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.band (γ α) (E α)))
include rep

private theorem centred_bdd (j : σ) {F : ℝ → ℝ} (hF : BddFn F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have unif := hE.reindex (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.fix_bandSum (fun i : {i // i ≠ j} => hγ i) unif
  have orth := D.inner_band_eq_zero_of_fix (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_mul_eq_zero (hγ j) (hE.one j) unif.1 fix fix orth orth (rep j) (D.rep_others rep j)
    (D.rep_others rep j) (hF.meas.comp measurable_fst)
    (hF.integrable_mul (D.allMom (hγ j) (hE.one j) (rep j)).integrable (D.allMom_others hγ hE rep j).meas)

private theorem variance_bdd (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : BddFn F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      nrm (D.band (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.allMom_others hγ hE rep j).meas
  exact Fil.Flat.integral_sq_mul (rep j) (D.rep_others rep j) (fun a => D.sqRest_eq (fun i : {i // i ≠ j} => hγ i)
    (hE.reindex (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.meas
    (hF.integrable_mul ((D.allMom (hγ j) (hE.one j) (rep j)).pow 2).integrable others) (hF.integrable others)

private theorem level_stein (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinFn f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, nrm (D.band (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.band (γ j) (E j)).law +
        nrm (D.band (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.band (γ j) (E j)).law) := by
  simp only [fun j => Fil.Flat.integral_law (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => Fil.Flat.integral_law (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.sum_le (fun α => D.allMom (hγ α) (hE.one α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => centred_bdd D hγ hE rep j h.bdd) fun j => variance_bdd D hγ hE rep hp j h.bdd'
end Flat

private theorem exists_copies {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → NameSampleSpace → ZMod p)
    (_ : Unif fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : Fil.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.band (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.bandBoxSum γ E).law = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', hE'⟩ := exists_unif_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hE'
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_flat hE' id (fun j => γ j.1) fun j => hγ j.1
  have left : FiniteLengthSystem.mapFiltration₂ φ hφ (finsetBoxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.bandBoxSum γ E := by
    rw [mapFiltration_finsetBox]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (FiniteLengthSystem.mapFiltration₂ ψ hψ (finsetBoxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [mapFiltration_finsetBox]
    refine rep_finsetBox _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.band_comp_rotation_of_even_pow (hγ α) (hE'.one _) hq, ← root]
    exact Φ.smul _ (rep_finsetBox _ fun l => rep ⟨α, l⟩)
  refine ⟨E', hE', ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, law_mapFiltration₂, ← law_mapFiltration₂ ψ hψ, Fil.Flat.integral_law right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem stein_le_of_pow (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinFn f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.bandBoxSum γ E).law - (∑ α, nrm (D.band (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.bandBoxSum γ E).law| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.band (γ α) (E α)).law +
        nrm (D.band (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.band (γ α) (E α)).law)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hE', ν, _, Φ, rep, law⟩ := exists_copies D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have upos : 0 < u := by rw [hu]; positivity
  have uq : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have laws : ∀ j : Σ _ : σ, Fin q, (D.band (γ j.1) (E' j)).law = (D.band (γ j.1) (E j.1)).law := fun j =>
    D.law_band_eq_of_uniform hγ j.1 (hE'.one j) (hE.one j.1)
  have copies : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := level_stein D (fun j => hγ j.1) hE' rep hp (h.scale u)
  simp only [Fil.nrm_sq_eq, laws] at main
  rw [copies fun α => ∫ a, a ^ 2 ∂(D.band (γ α) (E α)).law, copies fun α => ∫ t, |t| ^ 3 ∂(D.band (γ α) (E α)).law +
    (∫ a, a ^ 2 ∂(D.band (γ α) (E α)).law) * ∫ t, |t| ∂(D.band (γ α) (E α)).law, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.meas), law _ h.bdd'.meas, ← hu]
  simp only [Fil.nrm_sq_eq, mul_assoc u, integral_const_mul]
  have scaled := mul_le_mul_of_nonneg_left main upos.le
  rw [← abs_of_pos upos, ← abs_mul, abs_of_pos upos] at scaled
  convert scaled using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.band (γ α) (E α)).law) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * uq
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.band (γ α) (E α)).law +
      (∫ a, a ^ 2 ∂(D.band (γ α) (E α)).law) * ∫ t, |t| ∂(D.band (γ α) (E α)).law)) * uq

theorem stein_identity_bandSum_law (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinFn f f' L) :
    ∫ s, s * f s ∂(D.bandBoxSum γ E).law = (∑ α, nrm (D.band (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.bandBoxSum γ E).law := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (stein_le_of_pow D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end AbcFoundations.WittJets
