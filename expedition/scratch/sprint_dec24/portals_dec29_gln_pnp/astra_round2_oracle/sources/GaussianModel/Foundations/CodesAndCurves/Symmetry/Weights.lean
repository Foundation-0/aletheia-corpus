import GaussianModel.Foundations.CodesAndCurves.Symmetry.CodeOperations
import GaussianModel.Foundations.Integers.Defs

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Set Symmetry
open scoped ENNReal

theorem Symmetry.sum_short [PrimeNumbers] {η : ℝ} (e : 0 < η) : ∀ᶠ P in atTop, ∑ p ∈ primesIn η P, Real.log p / p ≤ 5 * η := by
  let f : ContDiffBump (0 : ℝ) := ⟨η, 2 * η, e, by linarith⟩
  have l : ∫ t, f t < 5 * η := (f.integral_le_measure_closedBall _).trans_lt (by rw [Real.volume_real_closedBall f.rOut_pos.le]; simp only [f]; linarith)
  filter_upwards [(PrimeNumbers.out f f.continuous f.hasCompactSupport).eventually_le_const l] with P h
  have s : Summable fun p : Nat.Primes => Real.log p / p * f (Real.log p - P) := summable_of_ne_finset_zero (s := primesIn (4 * η) (P - 2 * η)) fun p m => by
    rw [f.zero_of_le_dist, mul_zero]
    contrapose! m
    simp only [f, Real.dist_0_eq_abs, abs_lt] at m
    exact mem_primesIn.2 ⟨by linarith, by linarith⟩
  refine le_trans (Finset.sum_le_sum fun p m => ?_) ((s.sum_le_tsum _ fun p _ => mul_nonneg (weight_pos p).le f.nonneg).trans h)
  obtain ⟨a, b⟩ := mem_primesIn.1 m
  rw [f.one_of_mem_closedBall (by simp only [f, Real.closedBall_eq_Icc]; constructor <;> linarith), mul_one]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Z : Flow} {D : PrimeDivisors L Nat.Primes} {ℓ : ℝ} {S : Set (PrimePlace L)}

namespace Symmetry

def weights (D : PrimeDivisors L Nat.Primes) : Measure (PrimePlace L) :=
  .sum fun p : Nat.Primes => ENNReal.ofReal (Real.log p / p) • (placesOver D p).map (Prod.mk p)

theorem window_eq (ℓ P S) : window D ℓ P S = weights D {x ∈ S | Real.log x.1 ∈ Ico P (P + ℓ)} := by
  rw [window_apply, weights, Measure.sum_apply_of_countable, sum_eq_tsum_indicator]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]
  by_cases m : Real.log p ∈ Ico P (P + ℓ) <;> simp [-mem_Ico, m]

theorem most_of_window (p : 0 < ℓ) (H : ∀ ε > 0, ∀ᶠ P in atTop, window D ℓ P S ≤ .ofReal ε) : ∀ᶠ x in most D, x ∉ S := by
  have t : Tendsto (window D ℓ · S) atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε e =>
    have ⟨r, _, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
    (H r (by simpa using a)).mono fun _ h => h.trans b.le
  have t (n : ℕ) : Tendsto (window D (n • ℓ) · S) atTop (𝓝 0) := by
    induction n with
    | zero => simp [window_eq]
    | succ n ih =>
      refine tendsto_nhds_bot_mono' (by simpa only [add_zero, bot_eq_zero] using t.add (ih.comp (tendsto_atTop_add_const_right _ ℓ tendsto_id))) fun P => ?_
      simp only [window_eq, Function.comp, succ_nsmul]
      exact (measure_mono (by grind)).trans (measure_union_le ..)
  refine most_iff.1 fun ℓ' => ?_
  obtain ⟨n, l⟩ := exists_lt_nsmul p ℓ'
  exact tendsto_nhds_bot_mono' (t n) fun P => by simp only [window_eq]; exact measure_mono (by grind)

theorem tendsto_log_most : Tendsto (fun x : PrimePlace L => Real.log x.1) (most D) atTop := fun _ h =>
  most_le_likely (likely_of_ae ((tendsto_log_prime.eventually h).mono fun _ m => .of_forall fun _ => m))

end Symmetry

namespace Classes
variable (θ : Classes D Z)

theorem length_pos : 0 < θ.length := by
  obtain ⟨c, p, h⟩ := θ.heavy
  obtain ⟨P, h⟩ := h.exists
  by_contra n
  exact p.not_ge (h.trans (by simp [window_eq, -mem_Ico, n]))

instance : (most D ⊓ 𝓟 θ.given).NeBot := frequently_mem_iff_neBot.1 fun h => by
  obtain ⟨c, p, k⟩ := θ.heavy
  exact p.not_ge (ge_of_tendsto (by simpa using most_iff.2 h θ.length) k)

theorem exists_gap [PrimeNumbers] {δ : ℝ} (d : 0 < δ) :
    ∃ η > 0, ∃ᶠ x in (most D ⊓ 𝓟 θ.given) ×ˢ (most D ⊓ 𝓟 θ.given), Real.log x.2.1 - Real.log x.1.1 ∈ Icc η δ := by
  by_contra! n
  refine frequently_mem_iff_neBot.2 (inferInstance : (most D ⊓ 𝓟 θ.given).NeBot) (most_of_window d fun ε e => ?_)
  obtain ⟨U, u, H⟩ := mem_prod_self_iff.1 (n (ε / 20) (by positivity))
  obtain ⟨P₀, short⟩ := eventually_atTop.1 (sum_short (η := ε / 10) (by positivity))
  refine window_le_of_most e ((eventually_ge_atTop (P₀ + ε)).mono fun P l => ?_) (mem_inf_principal.1 u)
  rw [window_eq]
  obtain h | ⟨x, m, a, b⟩ := eq_empty_or_nonempty {x ∈ U | Real.log x.1 ∈ Ico P (P + δ)}
  · rw [h]; simp
  trans window D (ε / 10) (Real.log x.1 - ε / 20) univ
  · rw [window_eq]
    refine measure_mono fun y ⟨m', a', b'⟩ => ⟨trivial, not_lt.1 fun l => H (mk_mem_prod m' m) ?_, not_le.1 fun l => H (mk_mem_prod m m') ?_⟩ <;>
      constructor <;> linarith
  · simp only [window_apply, mem_univ, ofPred_true, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]
    exact ENNReal.ofReal_le_ofReal ((short _ (by linarith)).trans (by linarith))

theorem IsCode.tendsto_dist {θ : Classes D Z} {A : Z → L.Sub ι} {K} (c : θ.IsCode A) (k : Neutral K) :
    Tendsto (fun x => dist (A (θ.cls x)⁻¹) K) (most D ⊓ 𝓟 θ.given) (𝓝 (dist (A 1) K)) := by
  refine Metric.tendsto_nhds.2 fun δ d => eventually_inf_principal.2 <|
    (most_of_window (S := {x ∈ θ.given | δ ≤ dist (dist (A (θ.cls x)⁻¹) K) (dist (A 1) K)}) θ.length_pos fun ε e => ?_).mono (by simp)
  obtain ⟨h, p, H⟩ := c.crosses (min (δ / 2) (ε / 2)) (by positivity)
  refine window_le_of_most e ((H 1).mono fun _ l => l.trans (ENNReal.ofReal_le_ofReal (min_le_right ..))) ?_
  filter_upwards [most_depth_pos D, (c.tendsto_loss p k 1).eventually_lt_const (half_pos d)] with x q s ⟨g, m⟩
  refine ⟨g, min_lt_of_left_lt ?_⟩
  rw [dist_comm, Real.dist_eq] at m
  simp only [thickDist, Z.exp_one, one_mul, mul_one] at s ⊢
  linarith [Symmetry.abs_dist_sub_le x.2 (A 1) (A (θ.cls x)⁻¹) K (mul_pos p q)]

end Classes
end GaussianFoundations.Integers
