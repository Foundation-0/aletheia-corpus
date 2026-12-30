module

public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.FunctionalBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Squeeze
open HCone Hadamard Member

section Mix
variable {p : ℕ}
open Classical in
theorem measurable_bddAbove_profile_mix {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedBorelProfile (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  refine ⟨γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ A
  · exact .inl ⟨μ, hμ, (piecewise_eq_of_mem _ _ _ h).symm⟩
  · exact .inr ⟨μ, hμ, (piecewise_eq_of_notMem _ _ _ h).symm⟩
def mix {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := ⟨_, measurable_bddAbove_profile_mix hA γ δ⟩
theorem mix_mem {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedBorelProfile (p := p)) {μ} (h : μ ∈ A) :
    (mix hA γ δ).1 μ = γ.1 μ := by classical exact piecewise_eq_of_mem _ _ _ h
theorem mix_notMem {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedBorelProfile (p := p)) {μ} (h : μ ∉ A) :
    (mix hA γ δ).1 μ = δ.1 μ := by classical exact piecewise_eq_of_notMem _ _ _ h
theorem smul_apply (t : ℝ≥0) (γ : BoundedBorelProfile (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl
theorem tsub_apply (γ δ : BoundedBorelProfile (p := p)) (μ) : (γ.tsub δ).1 μ = γ.1 μ - δ.1 μ := rfl
theorem exists_bound (γ : BoundedBorelProfile (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  let ⟨R, hR⟩ := γ.2.2; ⟨R, fun μ hμ => hR ⟨μ, hμ, rfl⟩⟩
theorem meas (γ : BoundedBorelProfile (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
end Mix

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X : Member a} (B : BandSystem X)
theorem ae_Ico : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := B.supp
theorem integrable_mul (γ δ : BoundedBorelProfile (p := p)) : Integrable (fun μ => (γ.1 μ * δ.1 μ : ℝ)) B.m := by
  have := B.fin
  obtain ⟨R, hR⟩ := exists_bound γ
  obtain ⟨R', hR'⟩ := exists_bound δ
  refine Integrable.of_bound ((meas γ).mul (meas δ)).aestronglyMeasurable (R * R') ?_
  filter_upwards [ae_Ico B] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hR μ hμ) (hR' μ hμ)
theorem isSum_of_Ico {ψ₀ ψ₁ ψ : BoundedBorelProfile (p := p)} (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = ψ₀.1 μ + ψ₁.1 μ) :
    IsSum (B.prof ψ₀) (B.prof ψ₁) (B.prof ψ) := by
  have h₁ := B.add ψ₀ ψ₁ (ψ₀.add ψ₁) fun _ => rfl
  have h₂ : Eqv (B.prof ψ) (B.prof (ψ₀.add ψ₁)) := B.eqv_of_ae ((ae_Ico B).mono h)
  exact ⟨h₁.1, h₂.1.trans h₁.2.1, h₂.2.trans h₁.2.2⟩
theorem dist_le_of_near {ψ ψ' : BoundedBorelProfile (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε) (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.prof ψ).f 0) ((B.prof ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := B.fin
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [(B.dist_sq ψ ψ').1, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ hA]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((integrable_const _).indicator hA) ?_
  filter_upwards [ae_Ico B] with μ hμ
  by_cases hμA : μ ∈ A
  · rw [indicator_of_mem hμA]
    exact sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  · simp [indicator_of_notMem hμA, h' μ hμ hμA]

theorem nrm_mix_sq {A : Set ℝ} (hA : MeasurableSet A) (c : BoundedBorelProfile (p := p)) :
    nrm ((B.prof (mix hA (c.smul p) c)).f 0) ^ 2 + p * nrm ((B.prof c).f 0) ^ 2 =
      (p + 1) * ipL (B.prof (mix hA (c.smul p) c)) (B.prof c) := by
  rw [← coneInner_self, ← coneInner_self]
  change ipL _ _ + p * ipL _ _ = _
  rw [B.ip_eq, B.ip_eq, B.ip_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (integrable_mul B _ _) ((integrable_mul B _ _).const_mul _)]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  by_cases h : μ ∈ A
  · simp only [mix_mem hA _ _ h, smul_apply]; push_cast; ring
  · simp only [mix_notMem hA _ _ h]; ring

def cap (z : OnePoint (ZMod p) → M.F) (c : BoundedBorelProfile (p := p)) : ℝ :=
  ((p + 1) * ∑ s, nrm (z s) ^ 2 - sR z ^ 2) / 2 - p * nrm ((B.prof c).f 0) ^ 2
def HasPowerMultipleValues (c : BoundedBorelProfile (p := p)) : Prop := ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.mass = 1) {z : OnePoint (ZMod p) → M.F} (hz : Labels B z) {c : BoundedBorelProfile (p := p)}
  (hc : HasPowerMultipleValues c)
include hM hz hc
theorem bound_mix {A : Set ℝ} (hA : MeasurableSet A) : Bound B z c (mix hA (c.smul p) c) (cap B z c) := fun σ => by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (B.prof (mix hA (c.smul p) c)).Unstable := B.unstable_of_zpow hM _ fun μ hμ => by
    by_cases h : μ ∈ A
    · rw [mix_mem hA _ _ h, smul_apply]
      rcases hc μ hμ with h0 | ⟨n, hn⟩
      · exact .inl (by rw [h0, mul_zero])
      · exact .inr ⟨n + 1, by rw [NNReal.coe_mul, hn, zpow_add_one₀ hp, NNReal.coe_natCast]; ring⟩
    · rw [mix_notMem hA _ _ h]; exact hc μ hμ
  have h₁ := hz.sR_sq_le hM σ hu
  have h₂ := nrm_mix_sq B hA c
  rw [CenteredProfileFunctional, cap]
  linarith

theorem bound_steps : ∃ D : ℝ, ∀ (n : ℕ) (ψ : BoundedBorelProfile (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      Bound B z c ψ ((n + 1) * cap B z c + D) := by
  obtain ⟨R, hR⟩ := exists_bound c
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  refine ⟨lip B z c * (p * R * √(B.m.real univ)), fun n => ?_⟩
  induction n with
  | zero =>
    intro ψ hψ
    have h := (bound_mix hM hz hc MeasurableSet.empty).of_dist (ψ := ψ)
      (dist_le_of_near B MeasurableSet.univ (ε := p * R) (by positivity) (fun μ hμ => ?_) fun _ _ h => (h trivial).elim)
    · simpa using h
    · have h₁ : (c.1 μ : ℝ) ≤ ψ.1 μ := by simpa using (hψ μ hμ).1
      have h₂ : ψ.1 μ ≤ p * R := le_trans (by simpa using (hψ μ hμ).2) (mul_le_mul_right (hR μ hμ) _)
      have h₃ : (ψ.1 μ : ℝ) ≤ p * R := by exact_mod_cast h₂
      rw [mix_notMem _ _ _ (notMem_empty μ), abs_of_nonneg (by linarith)]
      linarith [(c.1 μ).2]
  | succ n ih =>
    intro ψ hψ
    have hA : MeasurableSet {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ} :=
      measurableSet_le ((c.2.1.const_mul _).add (c.2.1.const_mul _)) ψ.2.1
    have key : ∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ + (mix hA (c.smul p) c).1 μ ≤ ψ.1 μ ∧
        ψ.1 μ ≤ (n + 1) * (p * c.1 μ) + (mix hA (c.smul p) c).1 μ := fun μ hμ => by
      obtain ⟨h₁, h₂⟩ := hψ μ hμ
      push_cast at h₁ h₂
      by_cases h : μ ∈ {μ | (n + 1) * c.1 μ + p * c.1 μ ≤ ψ.1 μ}
      · rw [mix_mem hA _ _ h, smul_apply]
        exact ⟨h, h₂.trans_eq (by ring)⟩
      · rw [mix_notMem hA _ _ h]
        refine ⟨le_trans (le_of_eq (by ring)) h₁, (not_le.1 h).le.trans ?_⟩
        calc (n + 1) * c.1 μ + p * c.1 μ = n * (1 * c.1 μ) + (p * c.1 μ + c.1 μ) := by ring
          _ ≤ n * (p * c.1 μ) + (p * c.1 μ + c.1 μ) := by gcongr
          _ = _ := by ring
    have h := (ih (ψ.tsub (mix hA (c.smul p) c)) fun μ hμ =>
      ⟨le_tsub_of_add_le_right (key μ hμ).1, tsub_le_iff_right.2 (key μ hμ).2⟩).add (bound_mix hM hz hc hA)
      (isSum_of_Ico B (ψ := ψ) fun μ hμ => (tsub_add_cancel_of_le (le_add_self.trans (key μ hμ).1)).symm)
    convert h using 1
    push_cast
    ring

theorem bound_box {ψ : BoundedBorelProfile (p := p)} (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    Bound B z c ψ (cap B z c) := fun σ => by
  obtain ⟨D, hD⟩ := bound_steps hM hz hc
  have h : ∀ n : ℕ, CenteredProfileFunctional z c σ ψ ≤ cap B z c + D * (1 / (n + 1)) := fun n => by
    have h₁ := hD n (ψ.smul (n + 1)) (fun μ hμ => ⟨by rw [smul_apply]; gcongr; exact (hψ μ hμ).1,
      by rw [smul_apply]; gcongr; exact (hψ μ hμ).2⟩) σ
    rw [profileFunctional_smul] at h₁
    push_cast at h₁
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_le_iff_le_add', mul_one_div, le_div_iff₀ hn]
    linarith
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul D).const_add (cap B z c)
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim h

omit [IsAlgClosed K] hM hz hc in
theorem tendsto_near {ψ₀ : BoundedBorelProfile (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < ψ₀.1 μ ∧ ψ₀.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (ψ₀.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ ψ₀.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := B.fin
  have lim := tendsto_measure_biInter_gt (μ := B.m) (a := (0 : ℝ))
    (s := fun ε => {μ | (ψ₀.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ ψ₀.1 μ + ε})
    (fun ε _ => ((measurableSet_le (meas ψ₀) ((meas c).add_const _)).union
      (measurableSet_le ((meas c).const_mul _) ((meas ψ₀).add_const _))).nullMeasurableSet)
    (fun i j _ hij μ hμ => hμ.imp (fun h => by linarith) fun h => by linarith) ⟨1, one_pos, measure_ne_top _ _⟩
  have null : B.m (⋂ ε > (0 : ℝ), {μ | (ψ₀.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ ψ₀.1 μ + ε}) = 0 := by
    refine measure_mono_null (fun μ hμ => ?_) (ae_iff.1 h)
    intro hμ'
    have h₁ : (c.1 μ : ℝ) < ψ₀.1 μ := hμ'.1
    have h₂ : (ψ₀.1 μ : ℝ) < p * c.1 μ := by exact_mod_cast hμ'.2
    have h₃ := mem_iInter₂.1 hμ (min ((ψ₀.1 μ : ℝ) - c.1 μ) (p * c.1 μ - ψ₀.1 μ) / 2)
      (half_pos (lt_min (by linarith) (by linarith)))
    rcases h₃ with h₃ | h₃
    · linarith [min_le_left ((ψ₀.1 μ : ℝ) - c.1 μ) (p * c.1 μ - ψ₀.1 μ)]
    · linarith [min_le_right ((ψ₀.1 μ : ℝ) - c.1 μ) (p * c.1 μ - ψ₀.1 μ)]
  rw [null] at lim
  simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).sqrt

theorem bound_near {ψ₀ : BoundedBorelProfile (p := p)} (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ₀.1 μ ∧ ψ₀.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < ψ₀.1 μ ∧ ψ₀.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : BoundedBorelProfile (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ₀.1 μ| ≤ ε) → Bound B z c ψ (cap B z c + η * ε) := by
  have lim := (tendsto_near h).const_mul (lip B z c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, self_mem_nhdsWithin] with ε hε hε₀ ψ hψ σ
  have hlo : MeasurableSet {μ | ψ.1 μ ≤ c.1 μ} := measurableSet_le ψ.2.1 c.2.1
  have hhi : MeasurableSet {μ | p * c.1 μ ≤ ψ.1 μ} := measurableSet_le (c.2.1.const_mul _) ψ.2.1
  have hA : MeasurableSet {μ | (ψ₀.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ ψ₀.1 μ + ε} :=
    (measurableSet_le (meas ψ₀) ((meas c).add_const _)).union
      (measurableSet_le ((meas c).const_mul _) ((meas ψ₀).add_const _))
  set χ := mix hhi (c.smul p) (mix hlo c ψ) with hχ
  have key : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ ≤ χ.1 μ ∧ χ.1 μ ≤ p * c.1 μ) ∧ |(ψ.1 μ : ℝ) - χ.1 μ| ≤ ε ∧
      (μ ∉ {μ | (ψ₀.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ ψ₀.1 μ + ε} → ψ.1 μ = χ.1 μ) := fun μ hμ => by
    obtain ⟨h₁, h₂⟩ := h₀ μ hμ
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hψ μ hμ)
    have h₁' : (c.1 μ : ℝ) ≤ ψ₀.1 μ := h₁
    have h₂' : (ψ₀.1 μ : ℝ) ≤ p * c.1 μ := by exact_mod_cast h₂
    by_cases hh : μ ∈ {μ | p * c.1 μ ≤ ψ.1 μ}
    · have hh' : (p * c.1 μ : ℝ) ≤ ψ.1 μ := by exact_mod_cast hh
      rw [hχ, mix_mem hhi _ _ hh, smul_apply]
      refine ⟨⟨h₁.trans h₂, le_rfl⟩, ?_, fun hn => (hn (.inr (by linarith))).elim⟩
      push_cast
      exact abs_le.2 ⟨by linarith [mem_Ioi.1 hε₀], by linarith⟩
    · rw [hχ, mix_notMem hhi _ _ hh]
      by_cases hl : μ ∈ {μ | ψ.1 μ ≤ c.1 μ}
      · have hl' : (ψ.1 μ : ℝ) ≤ c.1 μ := hl
        rw [mix_mem hlo _ _ hl]
        exact ⟨⟨le_rfl, h₁.trans h₂⟩, abs_le.2 ⟨by linarith, by linarith [mem_Ioi.1 hε₀]⟩,
          fun hn => (hn (.inl (by linarith))).elim⟩
      · rw [mix_notMem hlo _ _ hl]
        exact ⟨⟨(not_le.1 hl).le, (not_le.1 hh).le⟩, by simpa using (mem_Ioi.1 hε₀).le, fun _ => rfl⟩
  have h₁ := (bound_box hM hz hc fun μ hμ => (key μ hμ).1).of_dist
    (dist_le_of_near B hA (mem_Ioi.1 hε₀).le (fun μ hμ => (key μ hμ).2.1) fun μ hμ => (key μ hμ).2.2) σ
  linarith [mul_le_mul_of_nonneg_right hε (mem_Ioi.1 hε₀).le]

end AbcFoundations.JetTheory.Squeeze
