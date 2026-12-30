import PCurvature.VectorBundles.ApproximateSections.SmoothSection
namespace PCurvatureTheory
open Filter Real Metric Topology
variable {P : Finset ℂ} {e : ℕ}

theorem Near.comparable (P : Finset ℂ) : ∃ c > 0, ∀ z ∉ P, ‖(punctures P).eval z‖ * pole P z ≤ c * fubini z ^ (P.card + 1) ∧
    fubini z ^ (P.card + 1) ≤ c * (‖(punctures P).eval z‖ * pole P z) := by
  refine ⟨3 * ∏ s ∈ P, (2 + ‖s‖), by positivity, fun z hz => ?_⟩
  have h₁ : 1 ≤ fubini z := le_sqrt_of_sq_le (by simp)
  have h₂ : ‖z‖ ≤ fubini z := le_sqrt_of_sq_le (by simp)
  have h₃ : fubini z ≤ 1 + ‖z‖ := sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩
  simp only [norm_punctures_mul_pole hz, pow_succ', ← Finset.prod_const, mul_mul_mul_comm (3 : ℝ) (∏ s ∈ P, _), ← Finset.prod_mul_distrib, far]
  constructor <;> gcongr ?_ * ∏ s ∈ P, ?_ with s
  · linarith
  · nlinarith [norm_sub_le z s, norm_nonneg s]
  · linarith
  · nlinarith [norm_le_insert' z s, norm_nonneg s, norm_nonneg (z - s)]

theorem Near.correct (P : Finset ℂ) (he : 0 < e) : ∃ c > (0 : ℝ), ∀ K : Set ℂ, IsCompact K → Disjoint K P → ∃ C : ℕ,
    ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V]
      (M : Cochain P G) (n k : ℕ), IsRep e M → NormLE V M (2 ^ n) → 0 < n → C * n ≤ k →
    ∀ (f : Chart P → ℂ → V) (δ : ℝ), IsSmooth M f → 0 ≤ δ → AtMost (fun i => dbar (f i)) (K.indicator (δ * pole P · ^ k)) →
    ∃ u, IsSection M u ∧ AtMost (u - f) (c ^ k * δ * pole P · ^ k) := by
  obtain ⟨c, hc, comp⟩ := comparable P
  refine ⟨2 * c * c, by positivity, fun K hK hP => (IsSmooth.correct he hK hP).imp fun C H G V _ _ _ _ _ _ M n k hM bound hn le f δ hf hδ small => ?_⟩
  let q (z) := (punctures P).eval z ^ k
  have hq : Differentiable ℂ q := (punctures P).differentiable.pow k
  have ne {z} (h : z ∉ P) : q z ≠ 0 := pow_ne_zero _ (mt eval_punctures_eq_zero.1 h)
  obtain ⟨u, hu, near, -⟩ := H G V M n ((P.card + 1) * k) hM bound hn (by grind) (fun i z => q z • f i z) (δ * c ^ k)
    ⟨fun i j z hi hj => by simp only [hf.glued hi hj, smul_comm (M i j)], fun i => (hq.contDiff.restrict_scalars ℝ).contDiffOn.smul (hf.smooth i)⟩
    (by positivity) (fun i z hz => by
      beta_reduce
      grw [dbar_holo_smul (hq z) (((hf.smooth i).contDiffAt (Chart.mem_nhds hz)).differentiableAt (by simp)), norm_smul, small i z hz]
      by_cases h : z ∈ K
      · simp only [Set.indicator_of_mem h, q, norm_pow]
        have := pole_pos P z
        grw [mul_left_comm, ← mul_pow, (comp z (Chart.notMem hz)).1, mul_pow, pow_mul, mul_assoc]
      · simp [h]) ⊤ (by simp) (by simp) (by simp)
  refine ⟨_, hu.smul (h := fun z => (q z)⁻¹) fun z h => (hq z).inv (ne h), fun i z hz => ?_⟩
  have h := Chart.notMem hz
  have : 0 ≤ fubini z := sqrt_nonneg _
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 (ne h))
  calc _ = ‖u i z - q z • f i z‖ := by simp only [← norm_smul, Pi.sub_apply, smul_sub, smul_inv_smul₀ (ne h)]
    _ ≤ 2 ^ (C * n) * (δ * c ^ k) * fubini z ^ ((P.card + 1) * k) := near i z hz
    _ ≤ 2 ^ k * (δ * c ^ k) * (c * (‖(punctures P).eval z‖ * pole P z)) ^ k := by
      rw [pow_mul (fubini z)]; gcongr; exacts [one_le_two, (comp z h).2]
    _ = _ := by simp only [q, norm_pow, mul_pow]; ring

theorem exists_section_near (he : 0 < e) (ν : ℕ) (L : ℝ) {K₀ : Set ℂ} (hK : IsCompact K₀) (hP : Disjoint K₀ P) :
    ∃ (K : Set ℂ) (L' : ℝ), IsCompact K ∧ Disjoint K P ∧
    ∀ (α : Type) [Fintype α] (i : α → Chart P) (U : α → Set ℂ), (∀ a, IsOpen (U a) ∧ U a ⊆ (i a).set) → K ⊆ ⋃ a, U a → ∃ δ > 0, ∀ᶠ N : ℕ in atTop,
    ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V]
      (M : Cochain P G), IsRep e M → NormLE V M (exp (δ * N)) → ∀ f : α → ℂ → V,
      (∀ a, DifferentiableOn ℂ (f a) (U a) ∧ ∀ z ∈ U a, ‖f a z‖ ≤ pole P z ^ (ν * N)) →
      (∀ a b, ∀ z ∈ U a ∩ U b, ‖f a z - M (i a) (i b) • f b z‖ ≤ exp (-L' * N)) →
    ∃ u, IsSection M u ∧ AtMost u (pole P · ^ ((ν + 3) * N)) ∧ ∀ a, ∀ z ∈ U a ∩ K₀, ‖u (i a) z - f a z‖ ≤ exp (-L * N) := by
  obtain ⟨c, hc, correct⟩ := Near.correct P he
  obtain ⟨Q, hQ⟩ := hK.bddAbove_image fun z h => (continuousAt_pole (Set.disjoint_left.1 hP h)).continuousWithinAt
  have : ∀ᶠ ε in 𝓝 0, c ^ (ν + 1) * (2 * ε) < 1 ∧ c ^ (ν + 1) * (2 * ε) * Q ^ (ν + 1) + ε < exp (-L) := by
    apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [exp_pos])
  obtain ⟨L', small, tiny⟩ := (tendsto_exp_neg_atTop_nhds_zero.eventually this).exists
  have cpt : IsCompact (K₀ ∪ closedBall 0 (exp L') ∩ {z | 1 ≤ ‖(punctures P).eval z‖ * exp L'}) :=
    hK.union ((isCompact_closedBall ..).inter_right (isClosed_le continuous_const (by fun_prop)))
  refine ⟨_, L', cpt, hP.union_left (Set.disjoint_right.2 fun z h => by simp [eval_punctures_eq_zero.2 h]), fun α _ i U hU cover => ?_⟩
  obtain ⟨K', D, hK', hP', smooth⟩ := Near.exists_smooth cpt hU cover
  obtain ⟨C, correct⟩ := correct K' hK' hP'
  refine ⟨log 2 / (2 * (C + 2)), by positivity, ?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop (n := C + 2) (by omega)).eventually
    ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop D))]
  intro N ⟨hn, hD⟩ G V _ _ _ _ _ _ M hM bound f hf near
  have lo := Nat.mul_div_le N (C + 2)
  have hi := Nat.lt_mul_div_succ N (show 0 < C + 2 by omega)
  generalize N / (C + 2) = n at *
  have hN : N ≠ 0 := by grind
  have bound : NormLE V M (2 ^ n) := bound.mono <| by
    grw [← le_log_iff_exp_le (by positivity), log_pow, show N ≤ 2 * (C + 2) * n by nlinarith]
    simp [field]
  simp only [mul_comm _ (N : ℝ), exp_nat_mul] at near ⊢
  obtain ⟨g, hg, size, err, close⟩ := smooth G V M _ _ _ f hM.1 bound (by positivity) (by positivity) (fun z => (pow_pos (pole_pos P z) _).le) hf near
  obtain ⟨u, hu, le⟩ := correct G V M n ((ν + 1) * N) hM bound hn (by grind) g ((2 * exp (-L')) ^ N) hg (by positivity) <| err.mono fun z hz => by
    refine Set.indicator_le_indicator ?_
    have := pole_pos P z
    rw [mul_pow, mul_assoc (2 ^ N)]
    gcongr ?_ * ?_
    · grw [hD, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by grind)
    split_ifs with h
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pole P z))
    have big : exp L' ≤ pole P z := le_of_not_ge fun le => h <| .inr
      ⟨by grw [mem_closedBall_zero_iff, norm_le_far, far_le_pole P, le], (one_le_punctures_mul_pole hz).trans (by gcongr)⟩
    rw [pow_mul, pow_mul, ← mul_pow]
    gcongr
    grw [exp_neg, le_inv_mul_iff₀ (exp_pos _), big, pow_succ']
  have le (j : Chart P) (z) (h : z ∈ j.set) : ‖u j z - g j z‖ ≤ (c ^ (ν + 1) * (2 * exp (-L')) * pole P z ^ (ν + 1)) ^ N :=
    (le j z h).trans_eq (by simp only [pow_mul, mul_pow])
  refine ⟨u, hu, fun j z hz => ?_, fun a z ⟨ha, hz⟩ => ?_⟩ <;> have := pole_pos P z
  · have two := two_le_pole P z
    beta_reduce
    grw [norm_le_insert' (u j z) (g j z), le j z hz, size j z hz]
    simp only [pow_mul]
    grw [pow_le_pow_right₀ one_le_two (show n ≤ N by grind), ← mul_pow, pow_add_pow_le (by positivity) (by positivity) hN, small]
    gcongr
    rw [pow_add, pow_add]
    have : 2 + pole P z ≤ pole P z ^ 3 := by nlinarith [mul_le_mul two two zero_le_two this.le]
    grw [← this]; linarith
  · grw [norm_sub_le_norm_sub_add_norm_sub _ (g (i a) z), le _ z ((hU a).2 ha), close a z ⟨ha, .inl hz⟩,
      pow_add_pow_le (by positivity) (by positivity) hN]
    gcongr
    grw [hQ ⟨z, hz, rfl⟩, tiny]

end PCurvatureTheory
