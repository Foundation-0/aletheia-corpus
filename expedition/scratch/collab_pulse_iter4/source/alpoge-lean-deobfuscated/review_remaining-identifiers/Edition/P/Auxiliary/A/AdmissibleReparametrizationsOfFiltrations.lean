/- Reading edition
Studies monotone linearly bounded reparametrizations of filtrations, introducing step sums
and their piecewise-linear ramp approximations, and proves convergence, distance
comparisons with scaled sums, and comparability of step values.
-/

module

public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem MonotoneWithLinearGrowth.of_abs_le {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : MonotoneWithLinearGrowth φ :=
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem admissible_mul_const (t : ℝ≥0) : MonotoneWithLinearGrowth fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem box_comp_add_eq_box_smul {φ ψ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : Filtration2 L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : MonotoneWithLinearGrowth (ψ + φ) := by rw [e]; exact admissible_mul_const K
  rw [box_comm (z ⊞₂ _), box_comm z, box_comp_box_comp _ _ hψ hφ h, smul_eq_comp K (admissible_mul_const K),
    box_comm]
  congr

theorem box_smul_add (x V : Filtration2 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [smul_eq_comp s (admissible_mul_const s), smul_eq_comp t (admissible_mul_const t)]
  exact box_comp_add_eq_box_smul _ _ (by ext; simp; ring) x V

theorem dist_box_smul_le {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : Filtration2 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.linear_growth
  have hψ : MonotoneWithLinearGrowth fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := box_comp_add_eq_box_smul (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using antitone_dist_box_smul (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def toBoundedStep (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def rampSum (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem indicator_step_mono {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem abs_sum_le_card_mul_of_nonneg {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem isDecreasingProfile_mono : Monotone (toBoundedStep s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => indicator_step_mono ρ hab

theorem abs_stepSum_le (a : ℝ) : |toBoundedStep s ρ a| ≤ s.card * ρ :=
  abs_sum_le_card_mul_of_nonneg s ρ fun g => by split_ifs <;> simp

theorem admissible_stepSum : MonotoneWithLinearGrowth (toBoundedStep s ρ) := MonotoneWithLinearGrowth.of_abs_le (isDecreasingProfile_mono s ρ) (abs_stepSum_le s ρ)

theorem stepSum_add_le {g a : ℝ} (hg : g ∈ s) (h : a < g) : toBoundedStep s ρ a + ρ ≤ toBoundedStep s ρ g := by
  unfold toBoundedStep
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => indicator_step_mono ρ (g := g') h.le]

private theorem ramp_increment_le {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem abs_rampSum_le (n : ℕ) (a : ℝ) : |rampSum s ρ n a| ≤ s.card * ρ :=
  abs_sum_le_card_mul_of_nonneg s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem admissible_rampSum (n : ℕ) : MonotoneWithLinearGrowth (rampSum s ρ n) :=
  MonotoneWithLinearGrowth.of_abs_le (fun a b hab => by unfold rampSum; gcongr) (abs_rampSum_le s ρ n)

theorem linear_sub_rampSum_monotone (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - rampSum s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => ramp_increment_le ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [rampSum]
  push_cast
  linarith

theorem tendsto_rampSum (a : ℝ) : Tendsto (fun n => rampSum s ρ n a) atTop (𝓝 (toBoundedStep s ρ a)) := by
  unfold rampSum toBoundedStep
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem tendsto_comp_rampSum (V : Filtration2 L) :
    Tendsto (fun n => comp _ (admissible_rampSum s ρ n) V) atTop (𝓝 (comp _ (admissible_stepSum s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (rampSum s ρ n a - toBoundedStep s ρ a) ^ 2 ∂V.extendedGroupLaw) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.extendedGroupLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((admissible_rampSum s ρ n).mono.measurable.sub (isDecreasingProfile_mono s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (abs_rampSum_le s ρ n a) (abs_stepSum_le s ρ a))) 2
    · simpa using ((tendsto_rampSum s ρ a).sub_const (toBoundedStep s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← dist_comp_sq _ _ (admissible_rampSum s ρ n) (admissible_stepSum s ρ) V, Real.sqrt_sq dist_nonneg]

theorem iInf_dist_le_dist_comp_stepSum (V x y : Filtration2 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (admissible_stepSum s ρ) V) (y ⊞₂ comp _ (admissible_stepSum s ρ) V) := by
  have hc (z : Filtration2 L) := (continuous_box.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (tendsto_comp_rampSum s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (dist_box_smul_le (admissible_rampSum s ρ n) (linear_sub_rampSum_monotone s ρ n) V x y)

theorem step_le_comp_step {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (V : Filtration2 L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [step_comp]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem comp_step_le_step {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (V : Filtration2 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [step_comp]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem step_comparable {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (V : Filtration2 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((step_le_comp_step hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (comp_step_le_step hφ V fun b hbg => hb b hbg.le)

theorem box_step_comparable {x Z : Filtration2 L} {A α β : ℝ} (hx : SupportedIn x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (hStepGap : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := inf_step_le_box_step_add x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [box_step_eq_iSup_int]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem step_comparable_box_stepSum {x : Filtration2 L} {A : ℝ≥0} (hx : SupportedIn x A) (V : Filtration2 L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (admissible_stepSum s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (admissible_stepSum s (2 * A)) V).step t ≤ V.step g := by
  refine box_step_comparable (α := toBoundedStep s (2 * A) g - 2 * A) hx
    (step_le_comp_step (admissible_stepSum s (2 * A)) V g)
    (fun a ha => comp_step_le_step (admissible_stepSum s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := stepSum_add_le s (2 * A) hg hb
  push_cast at this
  linarith
end Filtration2

end AuxiliaryTheory
