module

public import AbcConjecture.Foundations.JetTheory.LiftCurves.Curve
public import AbcConjecture.Foundations.JetTheory.LiftCurves.Profiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LiftCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

abbrev ConvexInterpolant (G : UniformVariablePoint W j) (G' : UniformVariablePoint W (j + 1)) (α : ℝ≥0) : UniformVariablePoint W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem profile_a (h : Par p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (wd η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (onLine k γ μ : ℝ) = (k * α * lo η l - μ) * windowIndicator η l μ ∧ (offLine γ μ : ℝ) = μ * windowIndicator η l μ := by
  have lo0 := lo_pos h
  by_cases hw : μ ∈ win η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [windowIndicator_of_mem hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk lo0.le
      have := hw.2.trans_eq (hi_eq h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := lines_of_le (lo0.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right lo0.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, windowIndicator_of_mem hw, NNReal.coe_one]
      ring
    · rw [b, windowIndicator_of_mem hw, NNReal.coe_one, mul_one]
  · have e₀ : γ μ = 0 := by simpa [windowIndicator_of_notMem hw] using e μ
    simp [e₀, lines_of_zero (k := k) e₀, windowIndicator_of_notMem hw]

private theorem ratio_le (h : Par p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowIndicator η l μ| ≤ η / k * windowIndicator η l μ := by
  by_cases hw : μ ∈ win η l
  · have lo0 := lo_pos h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (hi_eq h)).le.trans (by gcongr; exact h.wd_le.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [windowIndicator_of_mem hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) lo0.le) hk.le)]
    gcongr
    rw [div_le_iff₀ lo0]
    linarith
  · simp [windowIndicator_of_notMem hw]

private def psi' (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (psi η l μ : ℝ)}.indicator (psi η l)
private theorem isBoundedBorelProfile_psi' (k : ℕ) : IsBoundedBorelProfile p (psi' η l k) := (isBoundedBorelProfile_psi η l).indicator (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (isBoundedBorelProfile_psi (p := p) η l).1).const_mul _))
private theorem profile_b (h : Par p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (psi' η l k μ = 0 ∨ 2 * μ ≤ k * (psi' η l k μ : ℝ) ∧ (psi' η l k μ : ℝ) ≤ μ) ∧
      |(k * psi η l μ : ℝ) - k * psi' η l k μ| ≤ 2 * hi η l * windowIndicator η l μ ∧
      |(onLine k (psi' η l k) μ : ℝ) - k * psi' η l k μ| ≤ hi η l * windowIndicator η l μ ∧
      |(offLine (psi' η l k) μ : ℝ) - 0| ≤ hi η l * windowIndicator η l μ := by
  have μ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hi0 : 0 ≤ hi η l := mul_nonneg (by linarith [h.l2]) (by linarith [h.η0])
  obtain ⟨small, supp⟩ := h.psi_le μ
  by_cases big : 2 * μ ≤ k * (psi η l μ : ℝ)
  · have e : psi' η l k μ = psi η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (psi η l μ : ℝ)}) big _
    have hw : μ ∈ win η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at big; simp at big; linarith)
    obtain ⟨a, b⟩ := lines_of_le (γ := psi' η l k) μ0 (e ▸ big)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.l2, h.η0, h.η4]
    rw [a, b, e, windowIndicator_of_mem hw]
    refine ⟨.inr ⟨big, small.trans (low.trans hw.1.le)⟩, by simpa using hi0, ?_, ?_⟩ <;>
      simpa [abs_of_pos μ0] using hw.2.le
  · have e : psi' η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (psi η l μ : ℝ)}) big _
    obtain ⟨a, b⟩ := lines_of_zero (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg hi0 (NNReal.coe_nonneg _),
      by simpa using mul_nonneg hi0 (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ win η l
    · rw [windowIndicator_of_mem hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 big]
    · simp [windowIndicator_of_notMem hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G)
include h hG
theorem lift_interpolation {G' : UniformVariablePoint W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) (ConvexInterpolant G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.lift_G h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem chi_eq {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    chi O γ g C s = O.Z.F (onLine C.card γ) (dl g s) ⊞₂ O.Z.F (offLine γ) (dl g (other s)) :=
  O.Z.curve_small_weight (indep_fr g) hγ C e (ne_other s)

theorem six_a {G' : UniformVariablePoint W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : FinitaryGLZModPow p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (wd η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := framePairLabel (fun E => c • ConvexInterpolant G G' α E) (fun E => c • G.up (j + 1) E) g
    nrm (hR p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi η l - lo η l) +
      (hi η l ^ 2 - lo η l ^ 2) ∧
    dist (hR p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • hR p C x s) (framePairLabel (ConvexInterpolant G G' (α - (C.card : ℝ≥0)⁻¹)) (ConvexInterpolant G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * wd η) / C.card := by
  intro c x
  have lo0 := lo_pos h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ lo0.le
  have hq : O.Lift c (c • α • windowIndicator η l) fun E => c • ConvexInterpolant G G' α E := by
    simpa using (lift_interpolation h hG hG' hα).smul h hG c
  set γ := c • α • windowIndicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have prof := profile_a h hα hk eγ
  have curve := chi_eq (O := O) hq.prof g C (fun μ _ => (prof μ).1) s
  have law := O.law h hG
  have d₀ := dl_frame_ne_zero g s
  have d₁ := dl_frame_ne_zero g (other s)
  have ind := indep_line (indep_fr g) s
  have on := isBoundedBorelProfile_onLine hq.prof C.card
  have off := isBoundedBorelProfile_offLine hq.prof
  have noff := nrm_F_affine O.Z law h d₁ off 0 1 fun μ _ => by rw [(prof μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [nrm_curve h hG hq, nrm_label h hG hq, curve, nrm_box_sq, O.Z.inner_F_F_eq_zero_of_linearIndependent on off ind, noff,
      nrm_F_affine O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(prof μ).2.1]; ring,
      nrm_F_affine O.Z law h d₀ hq.prof (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [dist_curve h hG hq, curve, ← box_zero (O.Z.F (_ • γ) _), ← F_zero O.Z d₁,
      dist_plane O.Z ind on off (hq.prof.smul _) isBoundedBorelProfile_zero, F_zero O.Z d₁, ← nrm, noff,
      dist_F_affine O.Z law h d₀ on (hq.prof.smul _) 0 (-1) fun μ _ => by simp [(prof μ).2.1, eγ]; ring]
    ring
  have ka : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (wd η), h.wd_le.1, h.η0]) hk
  have k2 : (2 : ℝ) ≤ C.card := ka.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have k0 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' k0]
    linarith
  have kc : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos k0 lo0).ne'
  have l₀ := lift_interpolation h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := lift_interpolation h hG hG' (inv.trans hα)
  obtain ⟨mem, gr⟩ := gr_curve h hG hq g C s
  obtain ⟨mem', gr'⟩ := label_pair_inU_and_image h hG l₀ l₁ g s
  have T := two O h hG g
  rw [← (gr_frameConeClosure h hG O.T ((cone_frameConeClosure h hG g).1.smul _ _ mem) (InFrameCone₂.mem_frameConeClosure_of_inFrameCone mem')).1, O.T.gr_smul, ← InvMember.gr, ← InvMember.gr,
    gr, gr', smul_box _ (chi O γ g C s), smul_smul, inv_mul_cancel₀ kc, curve, smul_box, ← O.Z.F_smul on _ d₀,
    ← O.Z.F_smul off _ d₁,
    T.dist_box (T.both_box (kept_F O h hG g (on.smul _) d₀) (kept_F O h hG g (off.smul _) d₁))
      (T.both_box (kept_F O h hG g l₀.prof d₀) (kept_F O h hG g l₁.prof d₁))]
  have η0 : 0 ≤ η / C.card := div_nonneg h.η0.le k0.le
  have b₀ := dist_F_le O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.prof η0 fun μ _ => by
    refine (ratio_le h k0 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (prof μ).2.1]
    field_simp
    ring
  have b₁ := dist_F_le O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.prof η0 fun μ _ => by
    refine (ratio_le h k0 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (prof μ).2.2]
    ring
  have w0 : 0 ≤ wd η := by linarith [h.wd_le.1, h.η0]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.η0.le (Real.sqrt_nonneg _)) k0.le)).1 ?_
  rw [dist_plane O.Z ind (on.smul _) (off.smul _) l₀.prof l₁.prof]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt w0, Real.sq_sqrt (by linarith)]
  ring

theorem six_b {q : UniformVariablePoint W (j + 1)} (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := framePairLabel q (fun E => WindowUpperEndNNReal η l • G.up (j + 1) E) g
    dist (hR p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(wd η) := by
  intro Φ
  have law := O.law h hG
  have ψ' := isBoundedBorelProfile_psi' (p := p) (η := η) (l := l) C.card
  have hi0 : 0 ≤ hi η l := mul_nonneg (by linarith [h.l2]) (by linarith [h.η0])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • psi η l) (dl g v))
      (O.Z.F ((C.card : ℝ≥0) • psi' η l C.card) (dl g v)) ≤ 2 * hi η l * √(wd η) := fun v => dist_F_le O.Z law h (dl_frame_ne_zero g v) (hq.prof.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (profile_b h C.card hμ).2.1
  have curves : dist (chi O (psi η l) g C s) (chi O (psi' η l C.card) g C s) ≤ 2 * hi η l * √(wd η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (rationalNodeFiber_lipschitz _ s).trans (by rw [Finset.sum_empty]; positivity)
    have k0 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (rationalNodeFiber_lipschitz C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * hi η l * √(wd η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.F_smul hq.prof _ (dl_frame_ne_zero g v), O.Z.F_smul ψ' _ (dl_frame_ne_zero g v), HCone.dist_smul] at this
      rwa [le_div_iff₀' k0]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ k0.ne']
  have han : dist (chi O (psi' η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • psi' η l C.card) (dl g s)) ≤
      hi η l * √(wd η) + hi η l * √(wd η) := by
    rw [chi_eq ψ' g C fun μ hμ => (profile_b h C.card hμ).1, ← box_zero (O.Z.F (_ • _) _),
      ← F_zero O.Z (dl_frame_ne_zero g (other s))]
    exact (dist_box _ _ _ _).trans (add_le_add
      (dist_F_le O.Z law h (dl_frame_ne_zero g s) (isBoundedBorelProfile_onLine ψ' _) (ψ'.smul _) hi0 fun μ hμ => by
        simpa using (profile_b h C.card hμ).2.2.1)
      (dist_F_le O.Z law h (dl_frame_ne_zero g _) (isBoundedBorelProfile_offLine ψ') isBoundedBorelProfile_zero hi0 fun μ hμ =>
        (profile_b h C.card hμ).2.2.2))
  have six : 6 * hi η l ≤ 7 * l := by rw [hi]; nlinarith [h.l2, h.η4]
  rw [dist_curve h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three curves han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right six (Real.sqrt_nonneg (wd η))]

end AbcFoundations.JetTheory.LiftCurves
