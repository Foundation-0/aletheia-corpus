import GaussianModel.Foundations.CodesAndCurves.Symmetry.MeanCrossingRule
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Group
import GaussianModel.Foundations.CodesAndCurves.Divisors.Defs
import GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Places Probe
variable {L : Lin} [World L] {Z : Flow} {A : Z → L.Sub Unit}

theorem symmetric (h : symmetries A = .univ) : Probe.Symmetric Neutral A := fun u n g z K k => by
  have e (K) (k : Neutral K) := mem_symmetries_iff.1 (h.ge (Set.mem_univ u)) _ ⟨n, g, z, K, k, rfl⟩
  simp only [mul_one] at e
  simp only [rk_inf_eq_dist, members, e K k]; simp only [← dist_bot, e ⊥ (Class.bot _)]

theorem exists_shape (c : Continuous A) (f : FiniteHeight A) (h : symmetries A = .univ) : ∃ (b : Shape Z) (C : ℝ), b.Fits C A := by
  obtain ⟨S, s, on⟩ := exists_on_of_continuous c
  obtain ⟨C, f⟩ := f
  choose τ _ gen using Set.eq_univ_iff_forall.1 h
  exact ⟨⟨S, s, rk (A 1), fun z => dist (A z) (A 1), tendsto_iff_dist_tendsto_zero.1 (c.tendsto 1)⟩, C, on,
    fun z => by simpa only [gen, one_mul] using (τ z).rk_eq (fieldOf_self A 1),
    fun z z' => by simpa only [gen, one_mul, div_mul_cancel] using (τ z').dist_eq (fieldOf_self A (z / z')) (fieldOf_self A 1),
    fun z => (f z).1, fun z => (f z).2⟩

theorem tendsto_sum_sq (ℓ) : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, (Real.log p / p) ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by positivity), fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp ℓ)
  filter_upwards [eventually_primesIn (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_log_prime).eventually_le_const d) ℓ] with P h
  refine lt_of_le_of_lt ?_ l
  grw [← sum_primesIn_le ℓ P, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => (sq _).trans_le <| mul_le_mul_of_nonneg_left
    (by simpa [Real.exp_neg, Real.exp_log (prime_pos p), div_eq_mul_inv] using h p m) (weight_pos p).le

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z}

theorem integral_window {ℓ P S} {f : PrimePlace L → ℝ} (s : MeasurableSet S) (i : Integrable f (window D ℓ P)) :
    ∫ x in S, f x ∂window D ℓ P = ∑ p ∈ primesIn ℓ P, Real.log p / p * ∫ v in Prod.mk p ⁻¹' S, order (D.div p) v * f (p, v) := by
  have e : window D ℓ P = ∑ p ∈ primesIn ℓ P, ENNReal.ofReal (Real.log p / p) • (placesOver D p).map (Prod.mk p) := by
    ext; simp [window_apply, (measurableEmbedding_prodMk_left _).map_apply, Set.preimage]
  have i := i.indicator s
  rw [e] at i
  rw [← integral_indicator s, e, integral_finsetSum_measure (integrable_finsetSum_measure.1 i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (weight_pos p).le, (measurableEmbedding_prodMk_left _).integral_map, integral_placesOver,
    ← integral_indicator (measurable_prodMk_left s)]
  simp only [Set.indicator_mul_right]; rfl

theorem exists_spread (c : θ.IsCode A) (f : FiniteHeight A) (sym : symmetries A = .univ) :
    ∃ b : Bounds Z, b.Fits b.height A ∧ (θ.Lipschitz A → b.Lipschitz) ∧ Nonempty (Spread b A Nat.Primes) := by
  have cont := c.1.continuous
  obtain ⟨b, C, f⟩ := exists_shape cont f sym
  obtain ⟨h, lip, H⟩ : ∃ h : ℝ → ℝ, (θ.Lipschitz A → ∃ C > 0, ∀ ε, h ε = ε / C) ∧
      ∀ ε > 0, 0 < h ε ∧ ∀ z, MeanLe D θ.length θ.given (crossing θ A (h ε) z) ε := by
    by_cases l : θ.Lipschitz A
    · obtain ⟨C, p, H⟩ := (lipschitz_iff cont).1 l
      exact ⟨(· / C), fun _ => ⟨C, p, fun _ => rfl⟩, fun ε e => ⟨div_pos e p, fun z => (H _ (div_pos e p) z).mono le_rfl (mul_div_cancel₀ _ p.ne').le⟩⟩
    · choose! h H using fun ε => meanLe_of_crosses (m := ε) c.crosses
      exact ⟨h, (absurd · l), H⟩
  obtain ⟨a, a0, heavy⟩ : ∃ a > 0, ∀ᶠ P in atTop, a ≤ (window D θ.length P).real θ.given := by
    obtain ⟨_, p, h⟩ := θ.heavy
    obtain ⟨a, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    exact ⟨a, by simpa using p, h.mono fun _ h => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (l.le.trans h)⟩
  obtain ⟨T, le, eq⟩ : ∃ T : ℝ → ℝ, (∀ P, a ≤ T P) ∧ ∀ᶠ P in atTop, T P = (window D θ.length P).real θ.given :=
    ⟨_, fun _ => le_max_left .., heavy.mono fun _ => max_eq_right⟩
  have T0 P := a0.trans_le (le P)
  have w P (p : Nat.Primes) := (div_pos (weight_pos p) (T0 P)).le
  let V P (p : Nat.Primes) := (Real.log p / p / T P) • D.div p
  have sum P (f : PrimePlace L → ℝ → ℝ) (i : Integrable (fun x => f x (depth D x / T P)) (window D θ.length P)) :
      ∑ p ∈ primesIn θ.length P, ∫ v in Prod.mk p ⁻¹' θ.given, order (V P p) v * f (p, v) (order (V P p) v) =
        (∫ x in θ.given, f x (depth D x / T P) ∂window D θ.length P) / T P := by
    rw [integral_window θ.measurableSet i, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_div_right_comm, ← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_ae ((order_smul (D.div_nonneg p) (w P p)).mono fun v e => by
      simp only [V, e, depth, mul_div_right_comm, mul_assoc]))
  refine ⟨⟨b, C, _, Z.isCompact_setOf_pos_mem_Icc (-θ.length) 0, fun ε => h (ε * a) * a, fun e => mul_pos (H _ (mul_pos e a0)).1 a0⟩, f, fun l => ?_,
    ⟨primesIn θ.length, V, fun _ p => Prod.mk p ⁻¹' θ.given, fun P p v => (θ.cls (p, v))⁻¹ * Z.real P, fun P p => smul_nonneg (w P p) (D.div_nonneg p),
    fun _ _ _ _ n => smul_inf_smul (w ..) (w ..) (D.div_inf n), fun _ _ => measurable_prodMk_left θ.measurableSet,
    fun _ _ => (θ.measurable.comp measurable_prodMk_left).inv.mul_const _, fun v m => ?_, ⟨θ.length, fun P P' l => ?_⟩, ?_, ?_, fun ε e z η l => ?_⟩⟩
  · obtain ⟨C, p, e⟩ := lip l
    exact ⟨C / a / a, by positivity, fun ε => by simp only [e]; field_simp⟩
  · obtain ⟨_, _⟩ := mem_primesIn.1 m
    simp [θ.pos_cls]; constructor <;> linarith
  · exact Finset.disjoint_left.2 fun p m m' => (mem_primesIn.1 m).2.not_ge (le_trans l (mem_primesIn.1 m').1)
  · refine squeeze_zero (fun _ => by positivity) (fun P => ?_) (by simpa only [zero_div] using (tendsto_sum_sq θ.length).div_const (a ^ 2))
    simp only [V, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one, div_pow _ (T P), ← Finset.sum_div]
    gcongr; exact le P
  · filter_upwards [eq] with P e
    simpa [← e, (T0 P).ne'] using sum P 1 (integrable_const (1 : ℝ))
  · obtain ⟨p, H⟩ := H _ (mul_pos e a0)
    filter_upwards [(H z).integral_le crossing_nonneg (mul_lt_mul_of_pos_right l a0)] with P k
    have := sum P fun x t => locDist x.2 (h (ε * a) * a * Z.exp z * t) (A z) (A (z * (θ.cls x)⁻¹))
    simp only [show ∀ t, h (ε * a) * a * Z.exp z * (t / T P) = h (ε * a) * (a / T P) * Z.exp z * t from fun _ => by ring] at this
    simp only [Z.real_neg, ← mul_assoc z, mul_inv_cancel_right]
    rw [this (integrable_crossing cont _), div_le_iff₀ (T0 P)]
    refine le_trans (integral_mono (integrable_crossing cont _) (integrable_crossing cont _) fun x => thickDist_mono x _ _ ?_)
      (k.trans (mul_le_mul_of_nonneg_left (le P) (e.trans l).le))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.le (div_le_one_of_le₀ (le P) (T0 P).le)) (Z.exp_pos z).le

theorem codesHaveTestExtension_holds [HasCuts] : CodesHaveTestExtension := by
  refine ⟨fun L _ _ _ => ?_⟩
  obtain ⟨L₁, _, ⟨cuts⟩⟩ := HasCuts.out L
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L₁
  have k := (Λ.keeps.conservative Λ.natural).comp cuts.conservative
  refine ⟨L', _, Λ.emb.comp cuts.φ, k, fun h => Λ.hasSwaps_neutral fun _ => cuts.hasSwaps h, fun θ A c f sym => ?_⟩
  obtain ⟨b, fits, lip, ⟨s⟩⟩ := exists_spread c f sym
  obtain ⟨W⟩ := HasCuts.windows cuts fits s
  have rich := W.rich (fits.map cuts.φ) ⟨Λ.toEquivariantLimit, Nat.hyperfilter_le_atTop⟩ fun _ => Λ.to_emb _
  exact ⟨b, rich, (symmetric sym).of_hull (Λ.emb.comp cuts.φ) rich k.hull, lip⟩

end GaussianFoundations.Integers.Symmetry
