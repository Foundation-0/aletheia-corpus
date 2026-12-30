import PCurvature.Units.Fredholm.Defs
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section
namespace PCurvatureTheory.Diag.Fredholm
open Filter Topology IsUltrametricDist
variable {K I : Type*} [NormedField K] {A : I → I → K} {c : I → ℝ} {v u : I → K} {a b : ℝ}

theorem exists_bound (hc : Tendsto c cofinite (𝓝 0)) : ∃ a, 0 ≤ a ∧ ∀ i, c i ≤ a :=
  let ⟨a, h⟩ := hc.bddAbove_range_of_cofinite
  ⟨max a 0, le_max_right _ _, fun i => le_max_of_le_left (h ⟨i, rfl⟩)⟩

variable [IsUltrametricDist K]

theorem norm_act_le (hA : ∀ i j, ‖A i j‖ ≤ a) (hu : ∀ i, ‖u i‖ ≤ b) (i : I) : ‖act A u i‖ ≤ a * b :=
  have : Nonempty I := ⟨i⟩
  norm_tsum_le_of_forall_le fun j => norm_mul_le_of_le (hA i j) (hu j)

variable [CompleteSpace K]

theorem summable_of_le (hc : Tendsto c cofinite (𝓝 0)) (h : ∀ i, ‖v i‖ ≤ c i) : Summable v :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm h hc)

theorem summable_mul (hc : Tendsto c cofinite (𝓝 0)) (hv : ∀ i, ‖v i‖ ≤ c i) (hu : ∀ i, ‖u i‖ ≤ b) : Summable fun i => v i * u i :=
  summable_of_le (by simpa using hc.mul_const b) fun i => norm_mul_le_of_le (hv i) (hu i)

theorem tendsto_sum {F : Finset I → I → K} (hc : Tendsto c cofinite (𝓝 0)) (hF : ∀ S i, ‖F S i‖ ≤ c i)
    (h : ∀ i, Tendsto (F · i) atTop (𝓝 (v i))) : Tendsto (fun S => ∑ i ∈ S, F S i) atTop (𝓝 (∑' i, v i)) := by
  have hv (i) : ‖v i‖ ≤ c i := le_of_tendsto' (h i).norm (hF · i)
  suffices Tendsto (fun S => ∑ i ∈ S, (F S i - v i)) atTop (𝓝 0) by simpa using this.add (summable_of_le hc hv).hasSum
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  filter_upwards [(eventually_cofinite.1 (hc.eventually_le_const hε)).eventually_all.2
    fun i _ => (h i).eventually (Metric.closedBall_mem_nhds _ hε)] with S hS
  refine mem_closedBall_zero_iff.2 (norm_sum_le_of_forall_le_of_nonneg hε.le fun i _ => ?_)
  by_cases e : c i ≤ ε
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans ((max_le (hF S i) (by simpa using hv i)).trans e)
  · simpa [dist_eq_norm] using hS i e

variable (K I) in
abbrev Col := lp (fun _ : I => K) ⊤

def Col.mk (u : I → K) (hu : ∀ i, ‖u i‖ ≤ b) : Col K I := ⟨u, memℓp_infty ⟨b, Set.forall_mem_range.2 hu⟩⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem Col.le (u : Col K I) (i : I) : ‖u i‖ ≤ ‖u‖ := lp.norm_apply_le_norm (by simp) u i

theorem exists_dot (hv : Tendsto v cofinite (𝓝 0)) : ∃ Λ : Col K I →L[K] K, ∀ u, Λ u = ∑' i, v i * u i := by
  have hc := tendsto_zero_iff_norm_tendsto_zero.1 hv
  obtain ⟨a, a0, ha⟩ := exists_bound hc
  have s (u : Col K I) := summable_mul hc (fun _ => le_rfl) (Col.le u)
  exact ⟨LinearMap.mkContinuous ⟨⟨fun u => ∑' i, v i * u i, fun u w => by simpa [mul_add] using (s u).tsum_add (s w)⟩,
    fun x u => by simp [mul_left_comm _ x, tsum_mul_left]⟩ a
    fun u => norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun i => norm_mul_le_of_le (ha i) (Col.le u i), fun _ => rfl⟩

theorem exists_op (hc : Tendsto c cofinite (𝓝 0)) (hA : ∀ i j, ‖A i j‖ ≤ c j) :
    ∃ T : Col K I →ₗ[K] Col K I, ∀ u, ⇑(T u) = act A u := by
  obtain ⟨a, a0, ha⟩ := exists_bound hc
  choose Λ hΛ using fun i => exists_dot (squeeze_zero_norm (hA i) hc)
  have e (u : Col K I) (i) : act A u i = Λ i u := (hΛ i u).symm
  refine ⟨⟨⟨fun u => Col.mk _ (norm_act_le (fun i j => (hA i j).trans (ha j)) (Col.le u)), fun u w => ?_⟩, fun x u => ?_⟩, fun _ => rfl⟩ <;> ext i
  · show act A ⇑(u + w) i = act A u i + act A w i
    simp only [e, map_add]
  · show act A ⇑(x • u) i = x • act A u i
    simp only [e, map_smul]

theorem act_assoc {B : I → I → K} (hc : Tendsto c cofinite (𝓝 0)) (hA : ∀ i j, ‖A i j‖ ≤ c j) (hB : ∀ i j, ‖B i j‖ ≤ a)
    (h : ∀ i, Tendsto (B i) cofinite (𝓝 0)) (hu : ∀ i, ‖u i‖ ≤ b) : act (fun i j => ∑' k, A i k * B k j) u = act A (act B u) := by
  ext i
  have s (j) := summable_mul hc (hA i) (hB · j)
  have : Tendsto (fun z : I × I => A i z.1 * B z.1 z.2) cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 := eventually_cofinite.1 ((hc.mul_const a).eventually_lt_const (u := ε) (by simpa))
    have h2 (k) := eventually_cofinite.1 (((h k).const_mul (A i k)).norm.eventually_lt_const (u := ε) (by simpa))
    refine eventually_cofinite.2 ((h1.biUnion fun k _ => (h2 k).image (Prod.mk k)).subset fun z hz => ?_)
    rw [Set.mem_ofPred, dist_zero_right] at hz
    exact Set.mem_biUnion (x := z.1) (fun e => hz ((norm_mul_le_of_le (hA _ _) (hB _ _)).trans_lt e)) ⟨z.2, hz, rfl⟩
  simp only [act, ← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  exact Summable.tsum_comm (f := fun k j => A i k * B k j * u j) (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (this.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨b, fun z => hu z.2⟩)))

end PCurvatureTheory.Diag.Fredholm
