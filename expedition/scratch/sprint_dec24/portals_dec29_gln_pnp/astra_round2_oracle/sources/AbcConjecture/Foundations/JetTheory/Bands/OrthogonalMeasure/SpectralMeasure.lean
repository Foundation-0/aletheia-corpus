module

public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.Resolutions
public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.Integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure
open HCone Hadamard Member IntervalCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

def step (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem adm_step {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : Adm n (step p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .of_bound (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold step
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : Member a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, Adm n φ → Compat (J.I φ) X
  unstable₂ : (J.I fun _ => 1).Unstable
  lower : ∀ t ≤ p * lo, MemberLe (t.toNNReal • X) (J.I (step p t))
  upper : ∀ t, lo ≤ t → MemberLe (J.I (step p t)) ((p * t).toNNReal • X)

theorem Res.exists_spec [IsAlgClosed K] (hM : M.mass = 1) {X P₀ : Member a} {lo : ℝ} {D : Set ℝ}
    (R₀ : Res X P₀ lo D) (hD : Dense D) (hP : P₀.Unstable) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.exists_univ hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => ipL (R.E t) (R.E t), fun s t h => R.sq_mono trivial trivial h, hR⟩
  have hG : ∀ t, G t = ipL (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = ipL P₀ P₀ := fun t h => memberInner_congr (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (ipL P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, hJ, hJc⟩ := exists_integral (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.orth s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (memberInner_self_nonneg _)]
  have a₁ : Adm G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, Adm G.measure ((Iic t).indicator 1) := fun t => a₁.indicator measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine eqv_trans (J.eqv (aI (p * lo)) a₁ ?_) (eqv_trans (hJ _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (step p t)) := fun t => by
    have h₂ := J.isSum a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (adm_step (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [step, hx, NNReal.coe_sub hp])
    have h₃ := J.eqv_smul ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact sum_unique (R.sum t trivial) (isSum_congr h₂ h₁ (eqv_trans h₃ (eqv_smul (hJ t) _)) (eqv_refl _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => hJc X (fun t => R.base t trivial) _ hφ
           unstable₂ := hP.congr hM (eqv_symm h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (eqv_refl _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (eqv_refl _) }⟩

end AbcFoundations.JetTheory.OrthogonalMeasure
