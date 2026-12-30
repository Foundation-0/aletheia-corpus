import PCurvature.VectorBundles.CauchyRiemannEquation.LocalSolution

noncomputable section
namespace PCurvatureTheory.Solve
open Set Metric Filter Topology
open scoped ContDiff

variable {P : Finset ℂ} {e : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {K : Set ℂ} {M : Cochain P (V →L[ℂ] V)}
  {f w : Chart P → ℂ → V} {i : Chart P} {z : ℂ}

theorem diff (hf : IsSmooth M f) (m : z ∈ i.set) : DifferentiableAt ℝ (f i) z :=
  ((hf.smooth i).contDiffAt (Chart.mem_nhds m)).differentiableAt (by simp)

theorem smooth_error (hw : IsSmooth M w) (hf : IsSmooth M f) : IsSmooth M fun i z => w i z - dbar (f i) z := by
  refine ⟨fun i j z a b => ?_, fun i => (hw.smooth i).sub (contDiffOn_dbar (hf.smooth i) i.isOpen)⟩
  have : f i =ᶠ[𝓝 z] fun t => M i j (f j t) := mem_of_superset (inter_mem (Chart.mem_nhds a) (Chart.mem_nhds b)) fun t m => hf.glued m.1 m.2
  simp [dbar_congr this, dbar_map _ (diff hf b), hw.glued a b]

theorem iterate [CompleteSpace V] {a b : ℂ → ℝ} {δ : ℝ} (hb : Continuous b) (ab : ∀ z, a z ≤ b z)
    (step : ∀ (w : Chart P → ℂ → V) δ, 0 ≤ δ → IsSmooth M w → AtMost w (δ * a ·) →
      ∃ h, IsSmooth M h ∧ AtMost h (δ / 2 * b ·) ∧ AtMost (fun i z => w i z - dbar (h i) z) (δ / 2 * a ·))
    (hδ : 0 ≤ δ) (hw : IsSmooth M w) (bw : AtMost w (δ * a ·)) :
    ∃ h, IsSmooth M h ∧ AtMost h (δ * b ·) ∧ ∀ i : Chart P, ∀ z ∈ i.set, dbar (h i) z = w i z := by
  choose! Q hQ using step
  let H (m : ℕ) : Chart P → ℂ → V := m.rec (fun _ _ => 0) fun m H i z => H i z + Q (fun i z => w i z - dbar (H i) z) (δ / 2 ^ m) i z
  have inv m : IsSmooth M (H m) ∧ AtMost (fun i z => w i z - dbar (H m i) z) (δ / 2 ^ m * a ·) := by
    induction m with
    | zero => exact ⟨⟨by simp [Glued, H], fun _ => contDiffOn_const⟩, by simpa [H] using bw⟩
    | succ m ih =>
      obtain ⟨s, -, l⟩ := hQ _ _ (by positivity) (smooth_error hw ih.1) ih.2
      refine ⟨⟨fun i j z a b => (congrArg₂ _ (ih.1.glued a b) (s.glued a b)).trans (smul_add ..).symm, fun i => (ih.1.smooth i).add (s.smooth i)⟩,
        fun i z k => ?_⟩
      simpa only [show dbar (H (m + 1) i) z = _ from dbar_add (diff ih.1 k) (diff s k), sub_sub, div_div, pow_succ] using l i z k
  have d {i : Chart P} {z} (k : z ∈ i.set) m : dist (H m i z) (H (m + 1) i z) ≤ δ * b z / 2 / 2 ^ m :=
    (dist_self_add_right ..).trans_le (((hQ _ _ (by positivity) (smooth_error hw (inv m).1) (inv m).2).2.1 i z k).trans_eq (by ring))
  choose! h t using fun (i : Chart P) z (k : z ∈ i.set) => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := (H · i z)) (d k))
  have (i : Chart P) (z) (k : z ∈ i.set) : ContDiffAt ℝ ∞ (h i) z ∧ dbar (h i) z = w i z := by
    have u {F : ℕ → ℂ → V} {f} (l : ∀ x ∈ i.set, ∀ m, dist (F m x) (f x) ≤ δ * b x / 2 ^ m) :
        TendstoUniformlyOn F f atTop (i.set ∩ {x | b x ≤ b z + 1}) := Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      ((tendsto_const_nhds (x := δ * (b z + 1)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_lt_const hε).mono
        fun m lt x ⟨k, (le : b x ≤ _)⟩ => lt_of_le_of_lt (by grw [dist_comm, l x k, le]) lt
    exact dbar_of_tendsto (inter_mem (Chart.mem_nhds k) (hb.continuousAt.eventually_le_const (lt_add_one _)))
      (fun m => ((inv m).1.smooth i).mono inter_subset_left) ((hw.smooth i).mono inter_subset_left)
      (u fun x k => dist_le_of_le_geometric_two_of_tendsto (d k) (t i x k))
      (u fun x k m => by grw [dist_eq_norm', mul_div_right_comm, ← ab]; exact (inv m).2 i x k)
  refine ⟨h, ⟨fun i j z a b => ?_, fun i z k => (this i z k).1.contDiffWithinAt⟩, fun i z k => ?_, fun i z k => (this i z k).2⟩
  · exact tendsto_nhds_unique ((t i z a).congr fun m => (inv m).1.glued a b) ((t j z b).const_smul _)
  · exact (dist_zero_left _).ge.trans (dist_le_of_le_geometric_two_of_tendsto₀ (d k) (t i z k))

theorem solve (he : 0 < e) (hK : IsCompact K) (hP : Disjoint K P) : ∃ C : ℕ, ∀ (B : Local P e) (k : ℕ) (w : Chart P → ℂ → B.V) (δ : ℝ),
    C * B.n ≤ k → 0 ≤ δ → IsSmooth B.M w → AtMost w (K.indicator (δ * fubini · ^ k)) →
    ∃ h, IsSmooth B.M h ∧ AtMost h (fun z => δ * (2 ^ (C * B.n) * fubini z ^ k)) ∧ ∀ i : Chart P, ∀ z ∈ i.set, dbar (h i) z = w i z := by
  obtain ⟨s, ψ, one, hψ⟩ := exists_patches P he
  set L := K ∪ ⋃ p ∈ s, tsupport (dbar p.χ)
  have hL : IsCompact L := hK.union (s.isCompact_biUnion fun p _ => p.bump.2)
  have LP : Disjoint L P := hP.union_left (disjoint_iUnion₂_left.2 fun p _ => disjoint_left.2 p.bump.subset)
  have pos : 0 < s.card := (Finset.nonempty_of_sum_ne_zero ((one 0).trans_ne one_ne_zero)).card_pos
  obtain ⟨C, hC⟩ := (s.eventually_all.2 fun p m => p.solve hL LP (fun _ k => .inr (mem_iUnion₂_of_mem m k)) (ε := (2 * s.card)⁻¹) (by positivity)).exists
  refine ⟨C, fun B k w δ le hδ hw bw => ?_⟩
  have nn z : 0 ≤ fubini z ^ k := (pow_pos (fubini_pos z) k).le
  refine iterate (a := L.indicator (fubini · ^ k)) (by unfold fubini; fun_prop)
    (fun z => (indicator_le_self' (fun z _ => nn z) z).trans (le_mul_of_one_le_left (nn z) (one_le_pow₀ one_le_two))) (fun w δ hδ hw bw => ?_) hδ hw
    (bw.mono fun z _ => (indicator_le_indicator_of_subset subset_union_left (fun z => mul_nonneg hδ (nn z)) z).trans_eq (indicator_const_mul ..))
  choose! h sh b₁ b₂ using fun p m => hC p m B k (fun i z => ψ p z • w i z) δ le hδ
    ⟨fun i j z a b => by simp [hw.glued a b], fun i => (hψ p m).1.contDiffOn.smul (hw.smooth i)⟩ fun i z a => by
      by_cases c : z ∈ p.core
      · grw [norm_smul, (hψ p m).2.1, one_mul, bw i z a, inter_comm, ← indicator_indicator, indicator_of_mem c, indicator_const_mul]
      · simp [c, (hψ p m).2.2 z c]
  refine ⟨fun i z => ∑ p ∈ s, h p i z, ⟨fun i j z a b => ?_, fun i => .sum fun p m => (sh p m).smooth i⟩, fun i z a => ?_, fun i z a => ?_⟩
  · exact (Finset.sum_congr rfl fun p m => (sh p m).glued a b).trans Finset.smul_sum.symm
  · exact (norm_sum_le_of_le s fun p m => b₁ p m i z a).trans_eq (by simp; field_simp)
  · dsimp only
    rw [dbar_sum fun p m => diff (sh p m) a, ← one_smul ℝ (w i z), ← one z, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact (norm_sum_le_of_le s fun p m => b₂ p m i z a).trans_eq (by simp [indicator_const_mul]; field_simp)

end PCurvatureTheory.Solve
