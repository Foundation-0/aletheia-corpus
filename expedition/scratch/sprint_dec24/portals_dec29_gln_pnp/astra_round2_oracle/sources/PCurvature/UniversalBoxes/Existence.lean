import PCurvature.UniversalBoxes.Defs
import PCurvature.UniversalBoxes.LowerBound
import PCurvature.UniversalBoxes.UpperBound

namespace PCurvatureTheory
open Filter Real Metric

theorem Universal.exists_good {P : Finset ℂ} (h₀ : 0 ∉ P) {e : ℕ} (he : 0 < e) (ν w : ℕ) : ∃ C, ∀ L, ∃ U : Universal P, U.Good e ν w L C := by
  obtain ⟨Γ, _, s, word, hs⟩ := exists_initial P e
  obtain ⟨o, zero⟩ := Disc.exists_centre ν h₀
  have chart : o.chart = .at P 0 := congrArg _ zero
  have r₀ := half_pos o.pos
  have half : closedBall 0 (o.r / 2) ⊆ ball o.c o.r := zero ▸ closedBall_subset_ball (half_lt_self o.pos)
  have one : closedBall 0 (o.r / 2) ⊆ o.set 1 := o.set_one ▸ half.trans ball_subset_closedBall
  have mem : closedBall 0 (o.r / 2) ⊆ o.chart.set := fun z hz => o.subset (o.mono (l := 6) (one hz))
  obtain ⟨c, cauchy⟩ : ∃ c : ℝ, ∀ (x : ℝ) {N : ℕ} (n : Fin (w * N)), exp (x - c) ^ N / (o.r / 2) ^ (n : ℕ) ≤ exp (x * N) := by
    refine ⟨-log ((o.r / 2) ^ w), fun x N n => ?_⟩
    rw [sub_neg_eq_add, exp_add, exp_log (by positivity), mul_pow, ← exp_nat_mul, mul_comm _ x, ← pow_mul, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r₀.le (by linarith [o.le_one]) n.2.le) (exp_pos _).le
  refine ⟨log (pole P o.c ^ (ν + 3)) + c, fun L => ?_⟩
  obtain ⟨Z, ho, ε, ε₀, upper⟩ := hs.upper he o (L + c)
  obtain ⟨η, η₀, η₁, ηε, ηL⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε ∧ η ≤ exp (-L - c) := ⟨min 1 (min ε (exp (-L - c))), by positivity, by simp⟩
  obtain ⟨W, m, lower⟩ := hs.lower he Z η₀ η₁
  obtain ⟨B, A, box⟩ := exists_box_members s Z ⟨o, ho⟩ W η₀.le m
  refine ⟨⟨W, (word ·), B, A⟩, .of_forall fun N b hb g n => ?_, ?_, ?_⟩
  · obtain ⟨f, hf, eq⟩ := (box _ N b).1 hb
    refine eq g n ▸ (norm_coeff_le r₀ (fun z hz => ?_) n).trans (cauchy _ n)
    rw [add_sub_cancel_right, exp_log (pow_pos (pole_pos ..) _)]
    exact hf.le ⟨o, ho⟩ _ g.2 z (one hz)
  · obtain ⟨δ, δ₀, upper⟩ := upper W
    refine ⟨δ / 2, half_pos δ₀, fun ι _ _ => ?_⟩
    filter_upwards [upper, (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos δ₀))).eventually_ge_atTop (Fintype.card ι)]
      with N upper card M hM entries b hb k
    obtain ⟨f, hf, eq⟩ := (box _ N b).1 hb
    obtain ⟨u, hu, le, near⟩ := upper _ (ι → ℂ) M hM
      ((NormLE.of_entries entries (exp_pos _).le).mono (by grw [card, Function.comp_apply, ← exp_add, ← add_mul, add_halves]))
      f ⟨hf.zero, hf.le, fun a b g z hz => by grw [hf.near a b g z hz, ηε]⟩ (Pi.single k 1) (by simp [Pi.norm_single])
    refine ⟨_, ⟨u, hu, le.mono fun z _ => pow_le_pow_right₀ (one_le_pole P z) (by gcongr; norm_num), fun _ => rfl⟩, fun a n => ?_⟩
    have := (norm_taylor_sub_le r₀ ((hu.holo _).mono mem) _ _ _
      (fun z hz => (near z (half hz)).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)) n).trans (cauchy (-L) n)
    refine le_of_eq_of_le ?_ ((norm_le_pi_norm _ a).trans this)
    rw [norm_sub_rev, ← W.sum_coe_sort]
    have d : iteratedDeriv n (u o.chart · a) 0 = iteratedDeriv n (u o.chart) 0 a :=
      congr($((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).iteratedFDeriv_comp_left (i := n) (n := ⊤)
        (((hu.holo _).mono mem).analyticAt (closedBall_mem_nhds _ r₀)).contDiffAt le_top) fun _ => 1)
    simp [value, eq, series, ← chart, d, Matrix.sum_apply]
  · refine ⟨⋃ a : Z, a.1.set 6, isCompact_iUnion fun _ => isCompact_closedBall ..,
      Set.disjoint_iUnion_left.2 fun a => Set.disjoint_left.2 fun z hz => Chart.notMem (a.1.subset hz), fun G V κ _ _ _ _ _ _ v M hM => ?_⟩
    have := Module.Finite.of_basis v
    have := FiniteDimensional.complete ℂ V
    filter_upwards [lower G V κ v M hM] with N lower u hu le
    obtain ⟨f, hf, short, near⟩ := lower u hu fun a z hz => le _ z ⟨a.1.subset hz, Set.mem_iUnion.2 ⟨a, hz⟩⟩
    refine ⟨fun μ g n => (f μ ⟨o, ho⟩ g.1).coeff n, fun μ => (box _ N fun g n => (f μ ⟨o, ho⟩ g.1).coeff n).2 _ (hf μ) (short μ) fun _ _ => rfl, fun n => ?_⟩
    refine le_of_eq_of_le ?_ ((norm_taylor_sub_le r₀ ((hu.holo _).mono mem) (Finset.univ ×ˢ W) (fun k => f k.1 ⟨o, ho⟩ k.2)
      (fun k => holonomy M (word k.2) • v k.1) (fun z hz => ?_) n).trans (cauchy (-L) n))
    · simp only [Finset.sum_product, ← W.sum_coe_sort, chart]
    · grw [Finset.sum_product, ← ηL]
      exact near ⟨o, ho⟩ z (one hz)

end PCurvatureTheory
