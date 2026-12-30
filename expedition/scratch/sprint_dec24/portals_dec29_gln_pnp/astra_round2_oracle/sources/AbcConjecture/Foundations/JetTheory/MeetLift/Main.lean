module

public import AbcConjecture.Foundations.JetTheory.MeetLift.LowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeetLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ}

theorem digitProfile_of_window {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ win η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    levelDigitProfile η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - windowIndicator η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ win η l <;> simp [windowIndicator, h, hγ]
  have on : γ * windowIndicator η l = γ := funext fun μ => by
    by_cases h : μ ∈ win η l <;> simp [windowIndicator, h, hγ]
  rw [levelDigitProfile, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem min_levelDigitProfile {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ win η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ levelDigitProfile η l j ϱ γ = levelDigitProfile η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, digitProfile_of_window hγ, digitProfile_of_window fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ win η l <;> split_ifs <;> simp [windowIndicator, h, le]
omit [Fact p.Prime] in
theorem integrable_profile₃ {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedBorelProfile p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem int_gap (h : Par p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • psi η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logMeasure₂ p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.int_psi (ρ := ρ) hρ)
  rw [← integral_indicator (s := win η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.l2])
  by_cases hμ : μ ∈ win η l
  · simp only [windowIndicator, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * psi η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : psi η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.psi_le μ).2.1 e))
    simp [windowIndicator, hμ, this]

variable [W.IsDense] {D : Digits W} {G : UniformVariablePoint W j} {O : InvMember D η l G} (h : Par p η l)
  (hG : Good D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : UniformVariablePoint W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem dist_lift (hx' : O.Lift ϱ β' x') {L} (hL : Unif L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂logMeasure₂ p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, IsBoundedBorelProfile p γ → IsBoundedBorelProfile p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (logMeasure₂ p) :=
    fun hγ hγ' => O.law h hG ▸ integrable_profile₃ O.Z.m_supp (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, hx.inner_lift_eq h hG hx hL, hx'.inner_lift_eq h hG hx' hL, hx.inner_lift_eq h hG hx' hL,
    integral_sub ((int hx.prof hx.prof).fun_add (int hx'.prof hx'.prof)) ((int hx.prof hx'.prof).const_mul 2),
    integral_add (int hx.prof hx.prof) (int hx'.prof hx'.prof), integral_const_mul]
  ring

theorem lift_meet (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ win η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (meet W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.p7
  have hδ : IsBoundedBorelProfile p ((fun _ => c) ⊓ β) := (IsBoundedBorelProfile.const c).min hx.prof.1
  have hL : Unif (fE (eA 0 : AA p j)) := uniform_of_reduceVecModP_ne_zero (reduceVecModP_eA_ne 0)
  have eqv := meet_eqv hx.isNormalPoint₂.eqv c
  set Q := meet W c x (fE (eA 0)) with hQ
  set ξ' := c • O.G' (eA 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ'
  have orth : ip (O.G' (eA 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.keptAll_G h hG (reduceVecModP_eA_ne 0)).orthogonal_and_keeps_profiles hδ).1 _ (by simp)
  have nrm' : nrm ξ' ^ 2 =
      c * c * (j * wd η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [nrm_box_sq, coneInner_smul_left, orth, nrm_smul, mul_pow, nrm_G' h hG, ← coneInner_self, O.Z.inner_lineBand_lineBand hδ hδ (by simp)]
    ring
  have up := upper D c (isBoundedBorelProfile_levelDigitProfile hx.prof) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [digitProfile_of_window supp]
      by_cases hμ : μ ∈ win η l <;> split_ifs <;> simp [windowIndicator, hμ, hβ]) hx.isNormalPoint₂.eqv hx.near unifSeq_basis
  rw [min_levelDigitProfile supp le, ← hQ, ← dg, ← coneInner_self (dg ..), inner_digitPoint₂ h hδ hδ hL, ← O.law h hG, ← nrm'] at up
  have lim := (unifSeq_basis (p := p) (j := j)).tendsto_meet hx.isNormalPoint₂.eqv c
  have mem : ∀ i, uPt c x (fE (eA 0)) (fE (eA (i + 1))) ∈ FrameConeClosure G 1 := fun i =>
    subset_closure ⟨_, inFrameCone_uPt h hG hx i.succ_ne_zero hc le⟩
  have cone := cone_frameConeClosure h hG (1 : FinitaryGLZModPow p j)
  have barU := fun N => (bar_spec _ N).2.2.2 _ (cone.1.cconv cone.2) fun i _ => mem i
  have QU : Q ∈ FrameConeClosure G 1 := cone.2.mem_of_tendsto lim (.of_forall barU)
  have low : nrm ξ' ^ 2 ≤ ip (O.gr Q) ξ' := by
    have lim' : Tendsto (fun N => O.gr (bar (fun i => uPt c x (fE (eA 0)) (fE (eA (i + 1)))) N)) atTop
        (𝓝 (O.gr Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (gr_frameConeClosure h hG O.T (barU N) QU).1.symm)
    refine ge_of_tendsto' ((continuous_coneInner.tendsto (O.gr Q, ξ')).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, InvMember.gr, gr_bar h hG O.T mem]
    refine le_trans ?_ ((bar_spec _ N).1 ξ')
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      nrm'.trans_le (lower h hG hx i.succ_ne_zero le)
  have nrmQ : nrm (O.gr Q) = nrm Q := (Fil.inner_le_mapVal _ _ _ Q 0).2
  have gr : O.gr Q = ξ' := eq_of_norm_le_of_norm_sq_le_inner
    ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [nrmQ]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have near₀ : Near (ResidueFiltrationSum W (j + 1) (fE (eA 0))) Q (dg D η l j c ((fun _ => c) ⊓ β) (fE (eA 0))) := by
    rw [← nrmQ, gr, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have near : ∀ L, Unif L → Near (ResidueFiltrationSum W (j + 1) L) (meet W c x L) (dg D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := exists_conj hL hL'
    rw [← eqv_Xi _ g _ hL, ← eqv g _ hL, dg, ← (isNormalPoint_digitSum (isBoundedBorelProfile_levelDigitProfile hδ)).eqv g _ hL, Near, g_dRay]
    exact near₀
  have lG := O.lift_G h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, meet_le hx.isNormalPoint₂.eqv c, fun L hL' => ?_, gr, near⟩
  · simpa using ((near L hL').dig hL' hp (isBoundedBorelProfile_levelDigitProfile hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_conj hL hL'
    rw [← eqv g _ hL, ← lG.isNormalPoint₂.eqv g _ hL, inner_smul_invariant]
    refine (gr_frameConeClosure h hG O.T QU (subset_closure ⟨_, lG.inU h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← InvMember.gr, gr, coneInner_comm]
    exact (inner_smul_self_box (O.G' (eA 0)) _ c).trans (by rw [orth, nrm_G' h hG, add_zero])

end AbcFoundations.JetTheory.MeetLift
