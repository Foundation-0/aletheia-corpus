import PCurvature.Hull.Unit.Code.Boxes
import GaussianModel.Foundations.Theta.CountLimit

noncomputable section

namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations GaussianFoundations.Theta Filter Topology Finset
open Ideles hiding Class

variable {K : Type} [Field K] [NumberField K]

theorem tendsto_fine {I : Type} {l : Filter I} {x : I → Idele K} : Tendsto x l (fine K) ↔ Tendsto (fun i => inorm (x i)) l (𝓝 0) := tendsto_comap_iff

theorem tendsto_mul_fine (v : Idele K) : Tendsto (· * v) (fine K) (fine K) := tendsto_fine.2 (by simpa using tendsto_inorm.mul_const (inorm v))

variable [PrimeFacts K]

theorem exists_mass {P : Place K → Prop} (big : ∀ᶠ p in cofinite, P p) {M : ℝ} (pos : 0 ≤ M) :
    ∃ S : Finset (Place K), (∀ p ∈ S, P p) ∧ M ≤ ∑ p ∈ S, Real.log (pnorm p) / pnorm p := by
  obtain ⟨b, B⟩ := ((eventually_cofinite.1 big).image fun p => Real.log (pnorm p)).bddAbove
  obtain ⟨a, mass, far⟩ := ((PrimeFacts.mertens (K := K) 2⁻¹ (by simp)).and (eventually_gt_atTop b)).exists
  obtain ⟨S, eS⟩ := ((finite_log_le K (a + (2 * M + 1))).subset
    (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a (a + (2 * M + 1))}) fun _ h => h.2).exists_finset_coe
  replace mass := (abs_le.1 (mass (a + (2 * M + 1)) (by linarith))).1
  rw [← eS, primeMass, finsum_mem_coe_finset] at mass
  refine ⟨S.map (.subtype _), forall_mem_map.2 fun p h => not_not.1 fun n => (B ⟨p.1, n, rfl⟩).not_gt (far.trans (eS.le h).1), ?_⟩
  rw [sum_map]; exact le_trans (b := ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1) (by linarith) le_rfl

variable {L : Lin} [World L] [Reductions L] {𝓜 : Responses K L} [Lines 𝓜] {C ε : ℝ} (T : Test 𝓜) (B : Bubbles 𝓜 C)
include B

theorem Test.count_larger (e : 0 < ε) : ∀ᶠ w in fine K, ∀ᶠ y in fine K, ∀ g k, 0 < g * k → T.count g k (y * w) ≤ T.count g k y + 2 * ε := by
  have c := B.one_le
  obtain ⟨b, b0, F⟩ := exists_fits 𝓜 (h := ε / C) (by positivity)
  obtain ⟨V, v, -, H⟩ := T.exists_near e
  filter_upwards [exists_prime v (F T) 1] with w ⟨p, F, v, _⟩
  filter_upwards [H, (tendsto_mul_fine (w / primeIdele p)).eventually (tendsto_inorm.eventually_le_const b0)] with y H l g k m
  have h1 := count_prime B (F _ l) m 1
  rw [pow_one, mul_assoc, div_mul_cancel, mul_div_cancel₀ _ (by positivity)] at h1
  have h2 : T.count g k (y * (w / primeIdele p)) ≤ 1 * T.count g k y + ε :=
    mean_le_affine (T.integrable _ (·.count g k)) (T.integrable _ (·.count g k)) _ _ fun z m => by
      rw [one_mul]; exact (H _ (by rwa [mul_div_cancel_left, ← div_one (w / _)]) z m).2 g k
  linarith

theorem Test.count_near (e : 0 < ε) (v : Idele K) : ∀ᶠ x in fine K, ∀ g k, 0 < g * k → T.count g k x ≤ T.count g k (x * v) + 4 * ε := by
  have c := B.one_le
  have d := density_pos K
  have r := radiusSize_pos K
  obtain ⟨b, b0, F⟩ := exists_fits 𝓜 (h := ε / C) (by positivity)
  have t : Tendsto (primeIdele (K := K)) cofinite (fine K) := tendsto_fine.2 <|
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_log_pnorm).congr fun p => by simp [Real.exp_neg, Real.exp_log (pnorm_pos p)]
  obtain ⟨S, good, mass⟩ := exists_mass ((F T).and (((tendsto_mul_fine v⁻¹).comp t).eventually (T.count_larger B e)))
    (M := 2 * (C * radiusSize K) / (ε / C * density K) / ε) (by positivity)
  filter_upwards [(tendsto_mul_fine v).eventually ((tendsto_inorm.eventually_le_const one_pos).and (S.eventually_all.2 fun p s =>
    (tendsto_mul_fine (primeIdele p)⁻¹).eventually ((tendsto_inorm.eventually_le_const b0).and (good p s).2)))] with x ⟨one, H⟩ g k m
  by_contra! n
  have total := Test.sum_count B (T := T) one (fun p s => (good p s).1 (x * v / primeIdele p) (div_eq_mul_inv (x * v) _ ▸ (H p s).1)) m
  have low p (s : p ∈ S) : ε ≤ T.count g k (x * v / primeIdele p) - T.count g k (x * v) - C * (ε / C) := by
    have := (H p s).2 g k m
    rw [Function.comp_apply, show x * v * (primeIdele p)⁻¹ * (primeIdele p * v⁻¹) = x by group, ← div_eq_mul_inv] at this
    rw [mul_div_cancel₀ _ (by positivity)]; linarith
  grw [← sum_le_sum fun p s => mul_le_mul_of_nonneg_left (low p s) (by positivity : 0 ≤ Real.log (pnorm p) / pnorm p), ← sum_mul, ← mass,
    div_mul_cancel₀ _ e.ne', mul_div_cancel₀ _ (by positivity)] at total
  linarith [(by positivity : 0 < C * radiusSize K)]

theorem Test.congruent : ∃ C', ∀ g : ℕ, 0 < g → ∀ᶠ p in cofinite, ∀ j : ℕ, ∀ᶠ x in fine K, ∀ m > 0, g ∣ m → ∀ h ≥ (g : ℝ)⁻¹,
    meanDist ((h / m / inorm x * Real.log (pnorm p)) • 𝓜.div (some p)) (T.val m (x * primeIdele p ^ j)) (T.val m x) ≤ C' * h := by
  obtain ⟨C', -, H⟩ := exists_congruent B
  refine ⟨C', fun g g0 => ?_⟩
  obtain ⟨b, b0, H⟩ := H g g0
  filter_upwards [H T] with p H j
  filter_upwards [tendsto_inorm.eventually_le_const b0, T.count_near B (ε := (g : ℝ)⁻¹ ^ 2 / 4) (by positivity) (primeIdele p ^ j)] with x l near
  rintro _ m ⟨k, rfl⟩
  exact H k (Nat.pos_of_mul_pos_left m) x l j (by linarith [near g k m])

end PCurvatureTheory.Hull.Thin
