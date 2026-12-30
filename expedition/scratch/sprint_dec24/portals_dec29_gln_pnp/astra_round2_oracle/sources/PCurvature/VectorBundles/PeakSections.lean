import PCurvature.VectorBundles.HolomorphicApproximation

noncomputable section
namespace PCurvatureTheory
open Filter Real Metric GaussianFoundations.Existence.Dbar

variable {P : Finset ℂ} {e : ℕ}

theorem exists_peak (h₀ : 0 ∉ P) (he : 0 < e) : ∃ C : ℕ, ∃ r > 0,
    ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V]
      (M : Cochain P G) (n : ℕ), IsRep e M → NormLE V M (2 ^ n) → 0 < n → ∀ v : V,
    ∃ f, IsSection M f ∧ AtMost f (‖v‖ * far · ^ (C * n)) ∧ ∀ z, ‖z‖ ≤ r → ‖f (.at P 0) z - v‖ ≤ ‖v‖ / 2 ^ n := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.1 (Chart.mem_nhds (Chart.mem_at h₀))
  have B := bump_cut 0 hr
  have B' : Bump _ (dbar (cut 0 r)) := bump_wirtinger_cutoff 0 hr
  obtain ⟨C₀, cor⟩ := IsSmooth.correct (P := P) he B'.2 (Set.disjoint_left.2 fun _ m => Chart.notMem (sub (B'.subset m).1))
  obtain ⟨D, hD⟩ := B'.1.continuous.bounded_above_of_compact_support B'.2
  have D₀ := (norm_nonneg _).trans (hD 0)
  obtain ⟨a, b, a₁, ab, ha, hb⟩ : ∃ a b, 1 ≤ a ∧ a < b ∧ (∀ z, ‖z‖ ≤ r / 4 → fubini z ≤ a) ∧ ∀ z, r / 2 ≤ ‖z‖ → b ≤ fubini z :=
    ⟨√(1 + (r / 4) ^ 2), √(1 + (r / 2) ^ 2), by simp [sq_nonneg], by gcongr; norm_num, fun z h => by grw [fubini, h], fun z h => by grw [fubini, h]⟩
  have b₀ : 0 < b := by linarith
  obtain ⟨C, small, le⟩ := ((Solve.eventually_small D₀ (C₀ + 2) (by positivity) ((div_lt_one b₀).2 ab) one_pos).and (eventually_gt_atTop C₀)).exists
  refine ⟨C + 1, r / 4, by positivity, fun G V _ _ _ _ _ _ M n hM bM hn v => ?_⟩
  let f (i : Chart P) z := cut 0 r z • M i (.at P 0) • v
  have sf : IsSmooth M f := by
    refine ⟨fun i j z a b => ?_, fun i => (B.1.smul contDiff_const).contDiffOn⟩
    by_cases m : z ∈ ball 0 r
    · simp only [f, smul_comm (M i j), ← hM.trans a b (sub m), mul_smul]
    · simp [f, B.eq_zero m]
  set δ := D * (2 ^ n * ‖v‖) / b ^ (C * n)
  obtain ⟨u, hu, near, -⟩ := cor G V M n (C * n) hM bM hn (by gcongr) f δ sf (by positivity) (fun i z _ => by
    simp only [f, dbar_smul B.diff (differentiableAt_const (M i _ • v)), dbar_const, smul_zero, zero_add]
    by_cases m : z ∈ tsupport (dbar (cut 0 r))
    · grw [Set.indicator_of_mem m, norm_smul, hD, bM _ _ v, ← hb z (by simpa using (B'.subset m).2), div_mul_cancel₀ _ (by positivity)]
    · simp [m, image_eq_zero_of_notMem_tsupport m]) ⊤ isClosed_univ (by simp) (by simp)
  have key : 2 ^ (C₀ * n) * δ * a ^ (C * n) ≤ ‖v‖ / 2 ^ n :=
    le_of_eq_of_le (by simp only [δ, div_pow]; field_simp; ring) (mul_le_of_le_one_left (by positivity) (small n _ hn le_rfl))
  refine ⟨u, hu, fun i z m => ?_, fun z h => ?_⟩ <;> have hz := fubini_pos z
  · have h₁ : 2 ^ (C₀ * n) * δ ≤ ‖v‖ :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a₁)).trans (key.trans (div_le_self (by positivity) (one_le_pow₀ one_le_two)))
    have h₂ : ‖cut 0 r z‖ ≤ 1 := by simp [cut, abs_of_nonneg model.nonneg, model.le_one]
    have h₃ : fubini z ≤ far z := by unfold far; linarith [fubini_le_one_add z]
    have two {k} (h : 0 < k) : 2 ≤ far z ^ k := (two_le_far z).trans (le_self_pow₀ (one_le_far z) h.ne')
    calc _ ≤ ‖f i z‖ + ‖(u - f) i z‖ := norm_le_insert' ..
      _ ≤ 1 * (far z ^ n * ‖v‖) + ‖v‖ * far z ^ (C * n) := by
        refine add_le_add ?_ ((near i z m).trans (by dsimp only; gcongr))
        grw [norm_smul, h₂, bM _ _ v, ← two_le_far]
      _ = ‖v‖ * (far z ^ (C * n) + far z ^ n) := by ring
      _ ≤ _ := by dsimp only; grw [add_le_mul (two (Nat.mul_pos (by omega) hn)) (two hn), ← pow_add, add_one_mul]
  · have m : z ∈ ball 0 (r / 2) := mem_ball_zero_iff.2 (by linarith)
    grw [← key, ← ha z h]
    simpa [f, cut_eq_one m, hM.refl] using near _ z (sub (mem_ball_zero_iff.2 (by linarith)))

end PCurvatureTheory
