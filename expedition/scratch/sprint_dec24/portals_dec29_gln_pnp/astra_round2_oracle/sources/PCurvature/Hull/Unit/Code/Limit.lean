import PCurvature.Hull.Unit.Code.Apart
import PCurvature.Hull.Unit.Code.Count
import GaussianModel.Foundations.Theta.ThetaCode

noncomputable section

namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations GaussianFoundations.Theta Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped BigOperators Nat

variable {K : Type} [Field K] [NumberField K] {L L' : Lin} [World L] [World L'] [Reductions L] {C ε : ℝ}

variable (K) in
def shift (n : ℕ) : Idele K := realIdele K (Real.log n !)

theorem inorm_shift (n) : inorm (shift K n) = (n ! : ℝ)⁻¹ := by simp [shift, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < n !)]

theorem tendsto_shift {x : ℕ → Idele K} {r} (t : Tendsto (fun n => inorm (x n)) atTop (𝓝 r)) : Tendsto (fun n => x n * shift K n) atTop (fine K) :=
  tendsto_fine.2 (by simpa [inorm_shift] using t.mul ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp factorial_tendsto_atTop))

theorem eventually_shift {P : Idele K → Prop} (h : ∀ᶠ x in fine K, P x) (x) : ∀ᶠ n in atTop, P (x * shift K n) :=
  (tendsto_shift (x := fun _ => x) tendsto_const_nhds).eventually h

theorem eventually_thin (C : ℝ) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, C / n ! ≤ ε :=
  factorial_tendsto_atTop.eventually ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const e)

variable {𝓜 : Responses K L} [Lines 𝓜] (T : Test 𝓜) (B : Bubbles 𝓜 C)

theorem Test.steady (e : 0 < ε) : ∃ V ∈ 𝓝 (1 : Ideles.Class K), ↑(U K T.N) ⊆ V ∧ ∀ x : Idele K, ∀ᶠ n in atTop, ∀ x' : Idele K, ↑(x' / x) ∈ V →
    ∀ D, meanDist D (T.val n ! (x' * shift K n)) (T.val n ! (x * shift K n)) ≤ ε := by
  obtain ⟨V, v, u, H⟩ := T.exists_near (half_pos e)
  refine ⟨V, v, u, fun x => ?_⟩
  filter_upwards [eventually_shift H x, eventually_thin 6 (half_pos e)] with n H l x' v D
  exact meanDist_le fun z k => by linarith [(H (x' * shift K n) (by rwa [mul_div_mul_right_eq_div]) z k).1 n !]

include B

theorem Test.exists_stages : ∃ X : ℕ → Ideles.Class K → L.Sub Unit,
    (∀ z, ∀ᶠ n in atTop, Bdl (X n z) ∧ ht (X n z) / 1 ≤ (C * radiusSize K + 2) * Real.exp (pos z)) ∧
    ∀ x x' : Idele K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ V,
      |dist (red V (X n x)) (red V (X n x')) - meanDist V (T.val n ! (x * shift K n)) (T.val n ! (x' * shift K n))| ≤ ε := by
  obtain ⟨r, fin, t⟩ := exists_nets K
  have low (n : ℕ) (x) : ∃ f : Adele K → L.Sub Unit, IsStep f ∧ (∀ z, Bdl (f z)) ∧ (inorm x ≤ 1 →
      (∀ z, dist (f z) (T.val n ! x z) ≤ C / n !) ∧ ∫ z, ht (f z) ∂law K ≤ (C * radiusSize K + 1) * ((n ! : ℝ)⁻¹ / inorm x)) := by
    by_cases l : inorm x ≤ 1
    · simpa [l] using T.exists_low B n.factorial_pos l
    · exact ⟨_, T.isTest.isStep.comp fun _ => ⊥, by simp [l]⟩
  choose f s b low using low
  choose A h d using fun n => have := (fin n).to_subtype
    exists_mix (fun x : Set.range (r n) => s n (x * shift K n)) (fun _ => b _ _) (ε := 1 / (n + 1)) (by positivity)
  have tiny := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have norm z : Tendsto (fun n => inorm (r n z)) atTop (𝓝 (Real.exp (-pos z))) := by
    simpa only [inorm_eq_exp] using! ((continuous_pos.tendsto z).comp (t z)).neg.rexp
  have le z := (tendsto_shift (norm z)).eventually (tendsto_inorm.eventually_le_const one_pos)
  refine ⟨fun n z => A n ⟨_, z, rfl⟩, fun z => ?_, fun x x' ε e => ?_⟩
  · filter_upwards [le z, ((((norm z).inv₀ (Real.exp_ne_zero _)).const_mul (C * radiusSize K + 1)).add tiny).eventually_le_const
      (u := (C * radiusSize K + 2) * Real.exp (pos z)) (by simp [Real.exp_neg, Real.exp_pos])] with n l u
    refine ⟨(h ..).1, le_trans ?_ u⟩
    grw [(h ..).2, (low n _ l).2, map_mul, inorm_shift]; apply le_of_eq; field
  have near (x : Idele K) : ∀ᶠ n in atTop, ∀ V, meanDist V (f n (r n x * shift K n)) (T.val n ! (x * shift K n)) ≤ 2 * (ε / 5) := by
    obtain ⟨V, v, -, F⟩ := T.steady (ε := ε / 5) (by positivity)
    filter_upwards [le x, F x, (tendsto_div_nhds_one_iff.2 (t x)).eventually_mem v, eventually_thin C (by positivity : 0 < ε / 5)] with n l F v k D
    grw [meanDist_triangle (s ..) (T.isStep_val n ! (r n x * shift K n)) (T.isStep_val ..), meanDist_le fun z _ => (low n _ l).1 z,
      F (r n x) v, k, two_mul]
  filter_upwards [near x, near x', tiny.eventually_le_const (by positivity : 0 < ε / 5)] with n a a' l V
  refine ((abs_sub_le _ _ _).trans (add_le_add (d ..) (abs_meanDist_sub (s ..) (s ..) (T.isStep_val ..) (T.isStep_val ..)))).trans ?_
  linarith [a V, a' V]

theorem exists_isTheta [PrimeFacts K] [MarksSeparate 𝓜] {u : Ideles.Class K} (u0 : pos u = 0) (ne : u ≠ 1) {𝒰}
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') (D : PrimeDivisors L' (Spot K)) (term : ∀ n p, Λ.term n (D.div p) = 𝓜.div p) :
    ∃ N A, IsTheta D N A ∧ A u ≠ A 1 := by
  induction u using QuotientGroup.induction_on with | H u
  obtain ⟨T, a, a0, g, g0, M, large, apart⟩ := exists_apart B (u := u) (by simp [inorm_eq_exp, u0]) ne
  obtain ⟨C', cong⟩ := T.congruent B
  obtain ⟨X, h, d⟩ := T.exists_stages B
  choose A lim using fun z => Λ.exists_lim (.of_ht_le (Λ.le_atTop (h z)))
  replace h z := (lim z).ht_le (Λ.le_atTop (h z))
  have mean {x x' : Idele K} (V : ℕ → L.Div) {r} (t : Tendsto (fun n => dist (red (V n) (X n x)) (red (V n) (X n x'))) 𝒰 (𝓝 r)) :
      Tendsto (fun n => meanDist (V n) (T.val n ! (x * shift K n)) (T.val n ! (x' * shift K n))) 𝒰 (𝓝 r) :=
    t.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => Λ.le_atTop ((d x x' ε e).mono fun n h => by simpa using! h (V n)))
  have mean₀ (x x' : Idele K) := mean (x := x) (x' := x') (r := dist (A x) (A x')) (fun _ => 0) (by simpa using (lim x).tendsto_dist (lim x'))
  have unif (ε) (e : 0 < ε) : ∃ V ∈ 𝓝 1, ↑(U K T.N) ⊆ V ∧ ∀ v ∈ V, ∀ z, dist (A (z * v)) (A z) ≤ ε := by
    obtain ⟨V, n, s, F⟩ := T.steady e
    refine ⟨V, n, s, QuotientGroup.forall_mk.2 fun v m => QuotientGroup.forall_mk.2 fun x => le_of_tendsto (mean₀ (x * v) x) ?_⟩
    exact Λ.le_atTop ((F x).mono fun n h => h _ (by rwa [mul_div_cancel_left]) 0)
  refine ⟨T.N, A, ⟨T.isTest.ne_zero, fun v m z => eq_of_forall_dist_le fun ε e => ?_, fun ε e => ?_, fun z => (h z).1, ⟨_, fun z => (h z).2⟩,
    C', fun h h0 => ?_⟩, dist_pos.1 (a0.trans_le (ge_of_tendsto (mean₀ u 1) (Λ.le_atTop ?_)))⟩
  · obtain ⟨V, -, s, H⟩ := unif ε e; exact H v (s m) z
  · obtain ⟨V, n, -, H⟩ := unif ε e; exact mem_of_superset n H
  · obtain ⟨g, g0, l⟩ := Real.exists_nat_pos_inv_lt h0
    refine (cong g g0).mono fun p H => QuotientGroup.forall_mk.2 fun x j => ?_
    have lp := log_pnorm_pos p
    have x0 := inorm_pos x
    refine le_of_tendsto (mean (x := x * primeIdele p ^ j) (x' := x) (fun n => (h / n ! / inorm (x * shift K n) * Real.log (pnorm p)) • 𝓜.div (some p))
      (((lim _).tendsto_distAt (lim _) (by rw [map_smul, D.divisorDegree_div]; positivity)).congr fun n => ?_))
        (Λ.le_atTop (((eventually_shift (H j) x).and (eventually_ge_atTop g)).mono fun n H => ?_))
    · have := inorm_pos (x * shift K n)
      rw [← distAt_eq (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity)), map_smul, term]
      congr 2
      rw [map_mul, inorm_shift, inorm_eq_exp, Real.exp_neg]; field
    · rw [mul_right_comm x]; exact H.1 _ n.factorial_pos (Nat.dvd_factorial g0 H.2) h l.le
  · filter_upwards [eventually_shift apart 1, factorial_tendsto_atTop.eventually_mem large, eventually_ge_atTop g] with n H m l
    simpa using H _ m (Nat.dvd_factorial g0 l)

end PCurvatureTheory.Hull.Thin
