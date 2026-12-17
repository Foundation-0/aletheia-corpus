/- Reading edition
Builds measurable piecewise mixtures of bounded profiles, records pointwise formulas, and
proves uniform coordinate bounds for profiles lying between c and p·c, including a limit
statement for near-endpoint sets.
-/

module

public import P.PrimeCoordinates.O.OppositePairsAndDefectBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PrimeWeights
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

section PrimePowerSteps
variable {p : ℕ}
open Classical in
theorem piecewise_measurable_bdd {A : Set ℝ} (hA : MeasurableSet A) (γ δ : GaloisWeightFamily (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2; obtain ⟨C', hC'⟩ := δ.2.2
  refine ⟨Measurable.piecewise hA γ.2.1 δ.2.1, max C C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]; exact (hC ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; exact (hC' ⟨μ, hμ, rfl⟩).trans (le_max_right _ _)

def mixRows {A : Set ℝ} (hA : MeasurableSet A) (γ δ : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) :=
  ⟨_, piecewise_measurable_bdd hA γ δ⟩

theorem logWindowWeight_mem_Icc {A : Set ℝ} (hA : MeasurableSet A) (γ δ : GaloisWeightFamily (p := p)) {μ} (h : μ ∈ A) :
    (mixRows hA γ δ).1 μ = γ.1 μ :=
  ite_eq_left h

theorem mixRows_of_not_mem {A : Set ℝ} (hA : MeasurableSet A) (γ δ : GaloisWeightFamily (p := p)) {μ} (h : μ ∉ A) :
    (mixRows hA γ δ).1 μ = δ.1 μ :=
  ite_eq_right h

theorem smul_apply3 (t : ℝ≥0) (γ : GaloisWeightFamily (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem sub_apply2 (γ δ : GaloisWeightFamily (p := p)) (μ) : (γ.weightTruncatedSub δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem finite_bddAbove (γ : GaloisWeightFamily (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  ⟨_, fun μ hμ => Set.Nonempty.some_mem γ.2.2 ⟨μ, hμ, rfl⟩⟩

theorem measurable_coe_real (γ : GaloisWeightFamily (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

private theorem measurableSet_near_endpoints (otherProfile c : GaloisWeightFamily (p := p)) (ε : ℝ) :
    MeasurableSet {μ | (otherProfile.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ otherProfile.1 μ + ε} :=
  (measurableSet_le (measurable_coe_real otherProfile) ((measurable_coe_real c).add_const ε)).union
    (measurableSet_le ((measurable_coe_real c).const_mul _) ((measurable_coe_real otherProfile).add_const ε))

end PrimePowerSteps

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} (B : ProfileRealization X)

theorem ae_mem_Ico : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.ae_mem_interval

theorem integrable_mul_comp (γ δ : GaloisWeightFamily (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m :=
  B.integrable_mul_comp γ δ

theorem sum_certificate_of_pointwise_add {otherProfile ψ₁ ψ : GaloisWeightFamily (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = otherProfile.1 μ + ψ₁.1 μ) :
    IsCompatibleSum (B.weight3 otherProfile) (B.weight3 ψ₁) (B.weight3 ψ) :=
  B.realize_add_on_interval h

theorem dist_le_sqrt_of_rel_le {ψ ψ' : GaloisWeightFamily (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.weight3 ψ).f 0) ((B.weight3 ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  have hle : ∫ μ, ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ∂B.m ≤ ∫ μ, A.indicator (fun _ => ε ^ 2) μ ∂B.m := by
    refine integral_mono_ae (((B.profile_mem_lp_two ψ).sub (B.profile_mem_lp_two ψ')).integrable_sq)
      ((integrable_const _).indicator hA) (B.ae_mem_interval.mono fun μ hμ => ?_)
    show ((ψ.1 μ : ℝ) - ψ'.1 μ) ^ 2 ≤ A.indicator (fun _ => ε ^ 2) μ
    by_cases hμA : μ ∈ A
    · rw [indicator_of_mem hμA]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2)
    · rw [indicator_of_notMem hμA, h' μ hμ hμA, sub_self]; norm_num
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, ← (B.dist_sq_eq_integral_shiftOverlap ψ ψ').1] at hle
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem norm_sq_mix_rows {A : Set ℝ} (hA : MeasurableSet A) (c : GaloisWeightFamily (p := p)) :
    norm2 ((B.weight3 (mixRows hA (c.smul p) c)).f 0) ^ 2 + p * norm2 ((B.weight3 c).f 0) ^ 2 =
      (p + 1) * pairing4 (B.weight3 (mixRows hA (c.smul p) c)) (B.weight3 c) := by
  have e : ∀ γ : GaloisWeightFamily (p := p), norm2 ((B.weight3 γ).f 0) ^ 2 = ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂B.m :=
    fun γ => (inner_self _).symm.trans (B.inner_eq_integral_mul γ γ)
  set u := mixRows hA (c.smul p) c
  rw [e, e, B.inner_eq_integral_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (B.integrable_mul_comp u u) ((B.integrable_mul_comp c c).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ A
  · simp only [u, logWindowWeight_mem_Icc hA _ _ hμ, smul_apply3]; push_cast; ring
  · simp only [u, mixRows_of_not_mem hA _ _ hμ]; ring

def profileDefect (z : OnePoint (ZMod p) → M.F) (c : GaloisWeightFamily (p := p)) : ℝ :=
  ((p + 1) * ∑ s, norm2 (z s) ^ 2 - projectiveStarNorm z ^ 2) / 2 - p * norm2 ((B.weight3 c).f 0) ^ 2
def IsRoundedProfile (c : GaloisWeightFamily (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.mass2 = 1) {z : OnePoint (ZMod p) → M.F} (hz : AdmissibleFamily B z)
  {c : GaloisWeightFamily (p := p)} (hc : IsRoundedProfile c)
include hM hz hc

theorem uniform_bound_mixRows {A : Set ℝ} (hA : MeasurableSet A) :
    UniformCoordinateBounds B z c (mixRows hA (c.smul p) c) (profileDefect B z c) := by
  have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne'
  have hu : (B.weight3 (mixRows hA (c.smul p) c)).IsExtremal := B.is_extremal_of_geometric_values hM _ fun μ hμ => by
    by_cases hμA : μ ∈ A
    · rw [logWindowWeight_mem_Icc hA _ _ hμA, smul_apply3]
      rcases hc μ hμ with h | ⟨n, hn⟩
      · simp [h]
      · exact .inr ⟨n + 1, by push_cast [hn]; rw [zpow_add_one₀ hp]; ring⟩
    · rw [mixRows_of_not_mem hA _ _ hμA]; exact hc μ hμ
  intro σ
  simp only [defect2, profileDefect]
  linarith [hz.starNorm_sq_le hM σ hu, norm_sq_mix_rows B hA c]

theorem exists_uniform_bound_scaled : ∃ D : ℝ, ∀ (n : ℕ) (ψ : GaloisWeightFamily (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      UniformCoordinateBounds B z c ψ ((n + 1) * profileDefect B z c + D) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  obtain ⟨R, hR⟩ := finite_bddAbove c
  refine ⟨distBound2 B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have hAbsDiffLePR : ∀ μ ∈ Ico (1 : ℝ) p,
        |(ψ.1 μ : ℝ) - (mixRows MeasurableSet.empty (c.smul p) c).1 μ| ≤ p * R := fun μ hμ => by
      have h := hψ μ hμ
      simp only [Nat.cast_zero, zero_add, one_mul] at h
      have h2 : ψ.1 μ ≤ p * R := h.2.trans (mul_le_mul_of_nonneg_left (hR μ hμ) (by positivity))
      rw [mixRows_of_not_mem _ _ _ (notMem_empty μ)]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast h2) (by positivity)
        (by exact_mod_cast h.1.trans h2)
    have hd := dist_le_sqrt_of_rel_le B MeasurableSet.univ (by positivity) hAbsDiffLePR
      fun μ _ h => absurd (mem_univ μ) h
    have hb := (uniform_bound_mixRows hM hz hc MeasurableSet.empty).of_dist_le3 hd
    exact fun σ => (hb σ).trans (le_of_eq (by push_cast; ring))
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    set u := mixRows hA (c.smul p) c
    have key : ∀ μ ∈ Ico (1 : ℝ) p, u.1 μ ≤ ψ.1 μ ∧ ((n : ℝ≥0) + 1) * c.1 μ ≤ ψ.1 μ - u.1 μ ∧
        ψ.1 μ - u.1 μ ≤ ((n : ℝ≥0) + 1) * (p * c.1 μ) := fun μ hμ => by
      have ha : 0 ≤ (c.1 μ : ℝ) := (c.1 μ).2
      have h1 : ((n : ℝ) + 1 + 1) * c.1 μ ≤ ψ.1 μ := by exact_mod_cast (hψ μ hμ).1
      have h2 : (ψ.1 μ : ℝ) ≤ ((n : ℝ) + 1 + 1) * (p * c.1 μ) := by exact_mod_cast (hψ μ hμ).2
      have hUCases : ((u.1 μ : ℝ) = p * c.1 μ ∧ ((n : ℝ) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ) ∨
          ((u.1 μ : ℝ) = c.1 μ ∧ (ψ.1 μ : ℝ) < ((n : ℝ) + 1) * c.1 μ + p * c.1 μ) := by
        by_cases hμA : μ ∈ {μ | ((n : ℝ≥0) + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
        · exact .inl ⟨by simp [u, logWindowWeight_mem_Icc hA _ _ hμA, smul_apply3], by exact_mod_cast hμA⟩
        · exact .inr ⟨by simp [u, mixRows_of_not_mem hA _ _ hμA], by exact_mod_cast not_le.1 hμA⟩
      have h4 := mul_nonneg (sub_nonneg.2 hp1) ha
      have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
      have hNMulNonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h4
      rcases hUCases with ⟨hu, hx⟩ | ⟨hu, hx⟩ <;>
      · have hULePsi : u.1 μ ≤ ψ.1 μ := by rw [← NNReal.coe_le_coe, hu]; nlinarith
        refine ⟨hULePsi, ?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, NNReal.coe_sub hULePsi] <;> push_cast <;>
          rw [hu] <;> nlinarith
    have hB := (uniform_bound_mixRows hM hz hc hA).add (ih (ψ.weightTruncatedSub u) fun μ hμ => (key μ hμ).2)
      (sum_certificate_of_pointwise_add B fun μ hμ => (add_tsub_cancel_of_le (key μ hμ).1).symm)
    exact fun σ => (hB σ).trans (le_of_eq (by push_cast; ring))

theorem uniform_bound_of_between {ψ : GaloisWeightFamily (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    UniformCoordinateBounds B z c ψ (profileDefect B z c) := by
  obtain ⟨D, hD⟩ := exists_uniform_bound_scaled hM hz hc
  intro σ
  have key : ∀ n : ℕ, defect2 z c σ ψ ≤ profileDefect B z c + D * (1 / ((n : ℝ) + 1)) := fun n => by
    have h' := hD n (ψ.smul ((n : ℝ≥0) + 1)) (fun μ hμ =>
      ⟨mul_le_mul_of_nonneg_left (hψ μ hμ).1 (by positivity),
        mul_le_mul_of_nonneg_left (hψ μ hμ).2 (by positivity)⟩) σ
    rw [defect_smul] at h'; push_cast at h'
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D).const_add (profileDefect B z c)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

omit [IsAlgClosed K] hM hz hc in
theorem tendsto_sqrt_measure_near_boundary {otherProfile : GaloisWeightFamily (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < otherProfile.1 μ ∧ otherProfile.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (otherProfile.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ otherProfile.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  set S := fun ε : ℝ => {μ | (otherProfile.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ otherProfile.1 μ + ε}
  have h₁ : Tendsto (B.m ∘ S) (𝓝[>] 0) (𝓝 (B.m (⋂ r > 0, S r))) := by
    refine tendsto_measure_biInter_gt (fun r _ => (measurableSet_near_endpoints otherProfile c r).nullMeasurableSet)
      (fun i j _ hij μ hμ => ?_) ⟨1, one_pos, measure_ne_top _ _⟩
    exact Or.imp (fun h => by linarith) (fun h => by linarith) hμ
  have h₂ : B.m (⋂ r > 0, S r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro μ hμ ⟨hlo, hhi⟩
    have l1 : (c.1 μ : ℝ) < otherProfile.1 μ := by exact_mod_cast hlo
    have hLiftLtPC : (otherProfile.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hhi
    have m1 := min_le_left ((otherProfile.1 μ : ℝ) - c.1 μ) (p * c.1 μ - otherProfile.1 μ)
    have hMinLeRight := min_le_right ((otherProfile.1 μ : ℝ) - c.1 μ) (p * c.1 μ - otherProfile.1 μ)
    rcases mem_iInter₂.1 hμ _ (half_pos (lt_min (sub_pos.2 l1) (sub_pos.2 hLiftLtPC))) with h | h <;>
      linarith
  rw [h₂] at h₁
  have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h₃; exact h₃

theorem uniform_bound_of_strict_between {otherProfile : GaloisWeightFamily (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ otherProfile.1 μ ∧ otherProfile.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < otherProfile.1 μ ∧ otherProfile.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : GaloisWeightFamily (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - otherProfile.1 μ| ≤ ε) →
      UniformCoordinateBounds B z c ψ (profileDefect B z c + η * ε) := by
  have hlim := (tendsto_sqrt_measure_near_boundary h).const_mul (distBound2 B z c)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε hlt hε ψ hψ
  have hε0 : 0 < ε := hε
  have hm := measurableSet_near_endpoints otherProfile c ε
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ (mixRows hm otherProfile ψ).1 μ ∧ (mixRows hm otherProfile ψ).1 μ ≤ p * c.1 μ) ∧
      |(ψ.1 μ : ℝ) - (mixRows hm otherProfile ψ).1 μ| ≤ ε := fun μ hμ => by
    by_cases hμA : (otherProfile.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ otherProfile.1 μ + ε
    · rw [logWindowWeight_mem_Icc hm _ _ hμA]; exact ⟨h₀ μ hμ, hψ μ hμ⟩
    · rw [mixRows_of_not_mem hm _ _ hμA, sub_self, abs_zero]
      simp only [not_or, not_le] at hμA
      have := abs_le.1 (hψ μ hμ)
      refine ⟨⟨?_, ?_⟩, hε0.le⟩ <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  have hd := dist_le_sqrt_of_rel_le B hm hε0.le (fun μ hμ => (key μ hμ).2)
    fun μ _ hμA => (mixRows_of_not_mem hm _ _ hμA).symm
  have hb := (uniform_bound_of_between hM hz hc fun μ hμ => (key μ hμ).1).of_dist_le3 hd
  exact fun σ => (hb σ).trans (by linarith [mul_le_mul_of_nonneg_left hlt.le hε0.le])

end AuxiliaryTheory.PrimeCoordinates.PrimeWeights
