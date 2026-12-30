import PCurvature.Cusps.Main
import PCurvature.VectorBundles.HolomorphicApproximation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace PCurvatureTheory.Cusp
open Complex Filter Topology Finset
open scoped Real ContDiff
variable {P : Finset ℂ} {e : ℕ}

structure Partition (K : Set ℂ) (χ : Option P ⊕ Chart P → ℂ → ℝ) : Prop where
  nonneg (a z) : 0 ≤ χ a z
  sum {z} : z ∉ P → ∑ a, χ a z = 1
  smooth (a) {z} : z ∉ P → ContDiffAt ℝ ∞ (χ a) z
  chart {j : Chart P} {z} : χ (.inr j) z ≠ 0 → z ∈ j.set
  cusp {c z} : z ∉ P → z ∉ disc c (radius P) → χ (.inl c) =ᶠ[𝓝 z] 0
  const (a) {z} : z ∉ P → z ∉ K → ∀ᶠ w in 𝓝 z, χ a w = χ a z

theorem Partition.exists (P : Finset ℂ) : ∃ K : Set ℂ, IsCompact K ∧ Disjoint K P ∧ ∃ χ, Partition (P := P) K χ := by
  obtain ⟨r, hr, lt⟩ := exists_between (radius_pos P)
  obtain ⟨K, hK, sub, off⟩ := exists_compact_between (isCompact_core P hr) P.finite_toSet.isClosed.isOpen_compl (disjoint_core P r).subset_compl_right
  let U : Option P ⊕ Chart P → Set ℂ := Sum.elim (disc · r) (·.set ∩ interior K)
  have op : ∀ a, IsOpen (U a) := Sum.rec (isOpen_disc · r) (·.isOpen.inter isOpen_interior)
  choose φ supp smooth ran using fun a => (op a).exists_contDiff_support_eq (n := ⊤)
  have nonneg (a z) : 0 ≤ φ a z := (ran a ⟨z, rfl⟩).1
  have ne {a z} : φ a z ≠ 0 ↔ z ∈ U a := Set.ext_iff.1 (supp a) z
  have zero {a z} (h : z ∉ U a) : φ a z = 0 := not_not.1 (ne.not.2 h)
  have pos {z} (h : z ∉ P) : ∑ a, φ a z ≠ 0 := by
    obtain ⟨a, m⟩ : ∃ a, z ∈ U a := (mem_core_or h r).elim (fun m => ⟨.inr _, Chart.mem_at h, sub m⟩) fun ⟨c, m⟩ => ⟨.inl c, m⟩
    exact fun e => ne.2 m ((sum_eq_zero_iff_of_nonneg fun _ _ => nonneg ..).1 e a (mem_univ a))
  refine ⟨K, hK, Set.subset_compl_iff_disjoint_right.1 off, fun a z => φ a z / ∑ b, φ b z, fun a z => div_nonneg (nonneg ..) (sum_nonneg fun _ _ => nonneg ..),
    fun h => by rw [← sum_div, div_self (pos h)], fun a z h => (smooth a).contDiffAt.div (.sum fun b _ => (smooth b).contDiffAt) (pos h),
    fun h => (ne.1 (div_ne_zero_iff.1 h).1).1, fun {c z} h o => ?_, fun a z h o => ?_⟩
  · suffices ∀ᶠ w in 𝓝 z, w ∉ disc c r from this.mono fun w n => by simp only [zero (a := .inl c) n, zero_div, Pi.zero_apply]
    obtain _ | s := c
    · rw [mem_disc_none (radius_pos P), not_lt] at o
      simpa [mem_disc_none hr] using (continuous_norm.tendsto z).eventually_le_const (o.trans_lt (inv_strictAnti₀ hr lt))
    · have : r < ‖z - s‖ := lt.trans_le (not_lt.1 fun l => o (mem_disc_some.2 ⟨fun e => h (e ▸ s.2), l⟩))
      exact (((continuous_sub_right (s : ℂ)).norm.tendsto z).eventually_const_le this).mono fun w l m => m.2.not_ge l
  · obtain ⟨c, m⟩ := (mem_core_or h r).resolve_left fun m => o (interior_subset (sub m))
    suffices ∀ᶠ w in 𝓝 z, φ a w / ∑ b, φ b w = if a = .inl c then 1 else 0 from this.mono fun w e => e.trans this.self_of_nhds.symm
    filter_upwards [(isOpen_disc c r).mem_nhds m, hK.isClosed.isOpen_compl.mem_nhds o] with w m o
    have : ∀ b ≠ .inl c, φ b w = 0 := by
      rintro (d | j) n
      exacts [zero fun l => n (congrArg _ (eq_of_disc (disc_mono lt.le l) (disc_mono lt.le m))), zero fun l => o (interior_subset l.2)]
    rw [Fintype.sum_eq_single _ this]
    split_ifs with e
    exacts [by rw [e, div_self ((ne (a := .inl c)).2 m)], by rw [this a e, zero_div]]

section
variable {G V : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction G V] {M : Cochain P G}

abbrev averages (M : Cochain P G) (v : V) (C : ℕ) : Set V := convexHull ℝ ((holonomy M · • v) '' {γ | Linked γ ∧ γ.length ≤ C})

theorem norm_le_of_averages {Λ : ℝ} (h : NormLE V M Λ) (one : 1 ≤ Λ) {v x : V} {C : ℕ} (m : x ∈ averages M v C) : ‖x‖ ≤ Λ ^ C * ‖v‖ := by
  refine mem_closedBall_zero_iff.1 (convexHull_min ?_ (convex_closedBall 0 _) m)
  rintro _ ⟨γ, l, rfl⟩
  exact mem_closedBall_zero_iff.2 (norm_holonomy_smul_le h one l.2 v)

theorem exists_flat [SMulCommClass G ℝ V] (he : 0 < e) (hM : IsRep e M) (v : V) (c : Option P) : ∃ s : Chart P → ℂ → V, ∀ {i : Chart P} {z},
    z ∈ disc c (radius P) → z ∈ i.set → (∀ᶠ w in 𝓝 z, s i w = s i z) ∧ s i z ∈ averages M v (5 + 4 * e) ∧ ∀ j : Chart P, z ∈ j.set → s i z = M i j • s j z := by
  have h := hM.toIsCocycle
  let x := ∑ b ∈ range e, (e : ℝ)⁻¹ • mono M c ^ b • v
  have fixed : mono M c • x = x := by
    have := (sum_range_succ' (fun b => (e : ℝ)⁻¹ • mono M c ^ b • v) e).symm.trans (sum_range_succ ..)
    rw [mono_pow hM, pow_zero, add_left_inj] at this
    simpa only [x, smul_sum, smul_comm (mono M c) (e : ℝ)⁻¹, pow_succ', mul_smul] using this
  refine ⟨fun i z => frame M c i (log (coord c z)) • x, fun {i z} hz hi => ?_⟩
  have hu := log_mem_half hz
  rw [← cover_log hz.1] at hi
  refine ⟨?_, ?_, fun j hj => by rw [← mul_smul, ← frame_glued h hu hi (by rwa [cover_log hz.1])]⟩
  · obtain ⟨l, -, lim, eq⟩ := exists_log hz.1
    filter_upwards [eq, lim.eventually (eventually_frame h hu hi)] with w a b
    rw [← b, a]
    exact apply_log_exp (f := (frame M c i · • x)) (fun u => by simp only [frame_add h, mul_smul, fixed]) _
  simp only [x, smul_sum, smul_comm (frame ..) (e : ℝ)⁻¹, ← mul_smul]
  refine (convex_convexHull ..).sum_mem (fun _ _ => by positivity) (by simp [he.ne']) fun b m => subset_convexHull _ _ ?_
  have (b : ℕ) : ∃ γ, Linked γ ∧ γ.length ≤ 5 + 4 * b ∧ holonomy M γ = frame M c i (log (coord c z)) * mono M c ^ b := by
    induction b with
    | zero => exact ⟨_, linked_word hu hi, length_word_log, by simp [frame]⟩
    | succ b ih =>
      obtain ⟨γ, l, n, e⟩ := ih
      exact ⟨_, l.append (linked_winding c 4), by simp; omega, by rw [holonomy_append, e, pow_succ, mul_assoc, mono]⟩
  obtain ⟨γ, l, n, eq⟩ := this b
  exact ⟨γ, ⟨l, by have := mem_range.1 m; omega⟩, congrArg (· • v) eq⟩

end

theorem exists_smooth (P : Finset ℂ) (he : 0 < e) : ∃ K : Set ℂ, IsCompact K ∧ Disjoint K P ∧ ∃ C : ℕ,
    ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] (M : Cochain P G),
    IsRep e M → ∀ v : V, ∃ f, IsSmooth M f ∧ (∀ i : Chart P, ∀ z ∈ i.set, z ∉ K → ∀ᶠ w in 𝓝 z, f i w = f i z) ∧
      (∀ i : Chart P, ∀ z ∈ i.set, f i z ∈ convexHull ℝ ((holonomy M · • v) '' {γ | Linked γ ∧ γ.length ≤ C})) ∧
      ∀ n : ℕ, NormLE V M (2 ^ n) → 0 < n →
        AtMost f (fun _ => 2 ^ (C * n) * ‖v‖) ∧ AtMost (fun i => dbar (f i)) (K.indicator fun _ => 2 ^ (C * n) * ‖v‖) := by
  obtain ⟨K, hK, off, χ, hχ⟩ := Partition.exists P
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ z ∈ K, ∑ a, ‖fderiv ℝ (χ a) z‖ ≤ 2 ^ B := by
    obtain ⟨x, h⟩ := hK.bddAbove_image (f := fun z => ∑ a, ‖fderiv ℝ (χ a) z‖) <| continuousOn_finsetSum _ fun a _ z m =>
      ((hχ.smooth a (Set.disjoint_left.1 off m)).fderiv_right (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
    exact (pow_unbounded_of_one_lt x one_lt_two).imp fun B l z m => (h ⟨z, m, rfl⟩).trans l.le
  refine ⟨K, hK, off, 1 + (B + (5 + 4 * e)), fun G V _ _ _ _ _ M hM v => ?_⟩
  have : SMulCommClass G ℝ V := ⟨fun g r v => smul_comm g (r : ℂ) v⟩
  choose t ht using exists_flat he hM v
  let s : Option P ⊕ Chart P → Chart P → ℂ → V := Sum.elim t fun j i _ => M i j • v
  let f (i z) := ∑ a, χ a z • s a i z
  have good {a} {i : Chart P} {z} (hi : z ∈ i.set) (ne : χ a z ≠ 0) :
      s a i z ∈ averages M v (5 + 4 * e) ∧ ∀ j : Chart P, z ∈ j.set → s a i z = M i j • s a j z := by
    obtain c | k := a
    · exact (ht c (by_contra fun o => ne (hχ.cusp (Chart.notMem hi) o).self_of_nhds) hi).2
    · exact ⟨subset_convexHull _ _ ⟨[(i, k)], ⟨Linked.nil.cons ⟨z, hi, hχ.chart ne⟩, by simp; omega⟩, by simp [s]⟩,
        fun j hj => by simp [s, ← mul_smul, hM.trans hi hj (hχ.chart ne)]⟩
  have near {i : Chart P} {z} (hi : z ∈ i.set) (a) : χ a =ᶠ[𝓝 z] 0 ∨ (∀ᶠ w in 𝓝 z, s a i w = s a i z) ∧ s a i z ∈ averages M v (5 + 4 * e) := by
    refine or_iff_not_imp_left.2 fun ne => ?_
    have const : ∀ᶠ w in 𝓝 z, s a i w = s a i z := by
      obtain c | k := a
      exacts [(ht c (by_contra fun o => ne (hχ.cusp (Chart.notMem hi) o)) hi).1, .of_forall fun _ => rfl]
    obtain ⟨w, ne, eq, m⟩ := ((not_eventually.1 ne).and_eventually (const.and (Chart.mem_nhds hi))).exists
    exact ⟨const, eq ▸ (good m ne).1⟩
  have eq {i : Chart P} {z} (hi : z ∈ i.set) : f i =ᶠ[𝓝 z] fun w => ∑ a, χ a w • s a i z := by
    refine (eventually_all.2 fun a => ?_).mono fun w (h : ∀ a, χ a w • s a i w = χ a w • s a i z) => sum_congr rfl fun a _ => h a
    obtain h | ⟨h, -⟩ := near hi a <;> exact h.mono fun w e => by simp [e]
  have const (i : Chart P) (z) (hi : z ∈ i.set) (o : z ∉ K) : f i =ᶠ[𝓝 z] fun _ => f i z :=
    (eq hi).trans <| (eventually_all.2 fun a => hχ.const a (Chart.notMem hi) o).mono fun w h => by simp only [h, f]
  have mem (i : Chart P) (z) (hi : z ∈ i.set) : f i z ∈ averages M v (1 + (B + (5 + 4 * e))) := by
    refine convexHull_mono (Set.image_mono fun γ (h : Linked γ ∧ γ.length ≤ 5 + 4 * e) => And.intro h.1 (by omega)) ?_
    simpa only [finsum_eq_sum_of_fintype] using! (convex_convexHull ℝ _).finsum_mem (hχ.nonneg · z)
      (by rw [finsum_eq_sum_of_fintype, hχ.sum (Chart.notMem hi)]) fun a ne => (good hi ne).1
  refine ⟨f, ⟨fun i j z hi hj => ?_, fun i z hi => ?_⟩, const, mem, fun n le hn => ?_⟩
  · rw [smul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases o : χ a z = 0
    exacts [by simp [o], by rw [(good hi o).2 j hj, smul_comm (M i j)]]
  · exact ((ContDiffAt.sum fun a _ => (hχ.smooth a (Chart.notMem hi)).smul_const _).congr_of_eventuallyEq (eq hi)).contDiffWithinAt
  rw [pow_mul']
  have two : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two hn.ne'
  generalize (2 : ℝ) ^ n = Λ at *
  have one := one_le_two.trans two
  refine ⟨fun i z hi => norm_le_of_averages le one (mem i z hi), fun i z hi => ?_⟩
  by_cases! o : z ∉ K
  · simp [o, dbar, (const i z hi o).fderiv_eq]
  have bound : ‖fderiv ℝ (f i) z‖ ≤ Λ ^ B * (Λ ^ (5 + 4 * e) * ‖v‖) := by
    rw [(eq hi).fderiv_eq, (HasFDerivAt.fun_sum fun a _ => ((hχ.smooth a (Chart.notMem hi)).differentiableAt (by simp)).hasFDerivAt.smul_const (s a i z)).fderiv]
    grw [← (hB z o).trans (pow_le_pow_left₀ two_pos.le two B), sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    obtain h | ⟨-, h⟩ := near hi a
    exacts [by simp [h.fderiv_eq], by grw [norm_le_of_averages le one h]]
  rw [Set.indicator_of_mem o]
  calc _ ≤ ‖fderiv ℝ (f i) z‖ + ‖fderiv ℝ (f i) z‖ :=
      norm_add_le_of_le (by simpa using (fderiv ℝ (f i) z).le_opNorm 1) (by simpa [norm_smul] using (fderiv ℝ (f i) z).le_opNorm I)
    _ ≤ Λ * (Λ ^ B * (Λ ^ (5 + 4 * e) * ‖v‖)) := by rw [← two_mul]; gcongr
    _ = _ := by ring

end PCurvatureTheory.Cusp
