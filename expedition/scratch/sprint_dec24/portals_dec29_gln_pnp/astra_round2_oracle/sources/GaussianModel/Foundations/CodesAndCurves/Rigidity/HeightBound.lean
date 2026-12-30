import GaussianModel.Foundations.CodesAndCurves.Rigidity.ImageSlopes

noncomputable section
namespace GaussianFoundations.Rigid
open Rules Filter Topology Set Metric GaussianFoundations.Flow
variable {L K : Lin} [World L] [World K] {Z : Flow} {C : Square L Z} {φ : PartialRankEmbedding C.Alg K} {F : Factor C} {B : L.Sub Unit} {α χ ψ : Z → ℝ} {u : Z}
  {c t w δ η : ℝ}

structure Tame (φ : PartialRankEmbedding C.Alg K) (F : Factor C) (c : ℝ) : Prop extends IsImage C.Const φ where
  pos : 0 < c
  high {ψ h w} : C.Bump ψ → 0 < h → c * h ≤ w → w ≤ F.width → ∀ u, High ⊥ (φ (F.K (h • Z.shift u ψ) ⊓ F.T w)) (-(c * h * Z.exp u))

theorem eventually_mul_le (c : ℝ) (p : 0 < w) : ∀ᶠ h in 𝓝[>] 0, c * h ≤ w :=
  (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).eventually_le_const p).filter_mono nhdsWithin_le_nhds

theorem smul_sup_profile (p : 0 < t) : t • (χ ⊔ ψ) = t • χ ⊔ t • ψ := funext fun _ => mul_max_of_nonneg _ _ p.le

theorem eventually_thin (o : IsOpenProfile α) (p : 0 < δ) (n : ∀ σ, α σ ≠ 0 → dist σ u ≤ δ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Thin δ u (h • α) := by
  obtain ⟨M, b⟩ := o.bdd
  filter_upwards [eventually_mul_le M p, self_mem_nhdsWithin] with h l (q : 0 < h)
  exact ⟨o.profile.smul q.le, fun σ => by have := b ⟨σ, rfl⟩; change h * _ ≤ _; nlinarith, fun e => n _ (right_ne_zero_of_mul e)⟩

theorem exhaust {p : (Z → ℝ) → Prop} (o : IsOpenProfile ψ) (hδ : 0 < δ) (hη : 0 < η) (zero : p 0)
    (more : ∀ χ α, ∀ u ∈ tsupport ψ, C.Elementary χ → C.Elementary α → χ ⊓ α = 0 → (∀ σ, α σ ≠ 0 → dist σ u ≤ δ) → p χ → p (χ ⊔ α)) :
    ∃ χ, C.Elementary χ ∧ p χ ∧ χ ≤ ψ ∧ mass ψ - η ≤ mass χ := by
  obtain ⟨s, m, cover⟩ := o.compact.elim_nhds_subcover (ball · δ) fun u _ => ball_mem_nhds u hδ
  suffices k : ∀ θ ψ', IsProfile θ → IsOpenProfile ψ' → θ ≤ ψ' → (∀ σ, θ σ ≠ 0 → ∃ u ∈ s, σ ∈ ball u δ) →
      ∃ χ, C.Elementary χ ∧ p χ ∧ χ ≤ ψ' ∧ mass θ - η ≤ mass χ from k ψ ψ o.profile o le_rfl fun σ n => by simpa using cover (subset_tsupport _ n)
  clear cover o
  induction s using Finset.cons_induction generalizing η with
  | empty => exact fun θ _ _ o _ z => ⟨0, .zero, zero, o.nonneg, by simp [show θ = 0 by simpa [funext_iff] using z, hη.le]⟩
  | cons u s _ ih =>
    intro θ ψ q o l z
    have cut {V} (v : IsOpen V) : IsOpenProfile (V.indicator ψ) := by
      obtain ⟨M, b⟩ := o.bdd
      have n := o.nonneg
      refine ⟨indicator_nonneg fun σ _ => n σ, ?_, ⟨M, forall_mem_range.2 fun σ => (indicator_le_self' (fun σ _ => n σ) σ).trans (b ⟨σ, rfl⟩)⟩,
        o.compact.mono (by simp)⟩
      convert o.lsc.inf (v.lowerSemicontinuous_indicator ((n 1).trans (b ⟨1, rfl⟩))) using 2 with σ
      by_cases e : σ ∈ V
      exacts [by simpa [e] using b ⟨σ, rfl⟩, by simpa [e] using n σ]
    have o₁ := cut (isOpen_ball (x := u) (ε := δ))
    obtain ⟨β, w, big, -⟩ := o₁.exists_within (half_pos hη)
    obtain ⟨α, e, w₁, w₂⟩ := C.exists_elementary w o₁
    have sub : tsupport α ⊆ ball u δ := fun σ h => mem_of_indicator_ne_zero ((e.isOpen.nonneg σ).trans_lt (w₂.lt σ h)).ne'
    have q₁ := q.indicator (measurableSet_ball (x := u) (ε := δ)); have q₂ := q.indicator (measurableSet_ball (x := u) (ε := δ)).compl
    obtain ⟨χ, e', pχ, le, big'⟩ := ih (half_pos hη) (fun v h => m v (by simp [h])) _ _ q₂ (cut (isClosed_tsupport α).isOpen_compl)
      ((indicator_mono l).trans (indicator_le_indicator_of_subset (compl_subset_compl.2 sub) o.nonneg)) fun σ n => by
        obtain ⟨n, n'⟩ := indicator_apply_ne_zero.1 n
        simpa only [Finset.mem_cons, exists_eq_or_imp, (mem_compl_iff ..).1 n, false_or] using z σ n'
    have self {V : Set Z} : V.indicator ψ ≤ ψ := indicator_le_self' fun σ _ => o.nonneg σ
    have d : χ ⊓ α = 0 := le_antisymm (fun σ => by
      by_cases h : σ ∈ tsupport α
      exacts [inf_le_of_left_le (by simpa [h] using le σ), inf_le_of_right_le (image_eq_zero_of_notMem_tsupport h).le])
      (le_inf e'.isOpen.nonneg e.isOpen.nonneg)
    refine ⟨χ ⊔ α, e'.sup e, more χ α u (m u (by simp)) e' e d (fun σ n => le_of_lt (sub (subset_tsupport _ n))) pχ,
      sup_le (le.trans self) ((w₂.le o₁).trans self), ?_⟩
    have h₁ := mass_sup_add_inf e'.isOpen.profile w₂.profile; have h₂ := mass_add q₁ q₂
    rw [d, mass_zero] at h₁; rw [indicator_self_add_compl] at h₂
    linarith [mass_mono w.profile w₂.profile (w₁.le e.isOpen), mass_mono q₁ o₁.profile (indicator_mono l)]

theorem layer_le (p : SmoothingHypothesisPrice K) {S' S N A : K.Sub Unit} (q : IsSubbundlePair S' S) (n : Bdl N) (i' : Indep S' A) (i : Indep S A) (b t : ℝ) :
    t * (rk (N ⊓ S) - rk (N ⊓ S')) ≤ ht (S' ⊔ N) - ht (S ⊔ N) + h1 S' S 0 + (rk S - rk S') * hp b A t + |b| * exc (N ⊓ S) (S' ⊔ A) := by
  have l := q.3
  have x : IsSubbundlePair S' (S' ⊔ N ⊓ S) := ⟨q.1, Bdl.sup q.1 (Bdl.inf n q.2), le_sup_left⟩
  have main := (le_h0 x x.2 x.3 le_rfl _).trans (p q i' i x.3 (by order) b 0 t)
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left] at main
  have h₁ := ht_sup_add_inf (Bdl.sup q.1 n) q.2; have h₂ := rk_sup_add_inf S' (N ⊓ S)
  rw [sup_inf_assoc_of_le _ l, show S' ⊔ N ⊔ S = S ⊔ N by order] at h₁
  rw [show S' ⊓ (N ⊓ S) = N ⊓ S' by order] at h₂
  linear_combination main + h₁ - t * h₂ + h0_sub_h1 S' S 0

namespace Tame
variable (T : Tame φ F c)
include T

theorem elementary (e : C.Elementary χ) : ∃ M, ∀ w > 0, w ≤ F.width → ∀ᶠ h : ℝ in 𝓝[>] 0,
    Bdl (φ (F.K (h • χ) ⊓ F.T w)) ∧ ht (φ (F.K (h • χ) ⊓ F.T w)) ≤ M * w * h := by
  induction e with
  | zero =>
    refine ⟨0, fun w _ _ => ?_⟩
    have n := T.neutral (F.const_T w); simp [n.1, n.2]
  | @bump ψ s u k _ _ _ p =>
    refine ⟨c * s * Z.exp u / F.width, fun w hw l => ?_⟩
    filter_upwards [eventually_mul_le (c * s) hw, self_mem_nhdsWithin] with h le (q : 0 < h)
    have H := T.high k (mul_pos q p) (by linarith) l u
    have r : rk (φ (F.K ((h * s) • Z.shift u ψ) ⊓ F.T w)) ≤ w / F.width := by
      have := F.width_pos
      rw [φ.rk_eq (by member), le_div_iff₀' this]; grw [inf_le_right, F.rk_T l, max_eq_left hw.le]
    have := T.pos; have := Z.exp_pos u; have e := H.ht_le
    rw [rk_bot, ht_bot] at e; rw [smul_smul]
    exact ⟨H.bundle_of_high, by linear_combination e + c * (h * s) * Z.exp u * r⟩
  | sup e e' ih ih' =>
    obtain ⟨M, k⟩ := ih; obtain ⟨M', k'⟩ := ih'
    refine ⟨M + M', fun w hw l => ?_⟩
    filter_upwards [k w hw l, k' w hw l, self_mem_nhdsWithin] with h k k' (q : 0 < h)
    rw [smul_sup_profile q, F.K_sup (e.isOpen.profile.smul q.le) (e'.isOpen.profile.smul q.le), inf_inf_distrib_right, φ.map_inf (by member) (by member)]
    exact ⟨Bdl.inf k.1 k'.1, by linarith [ht_inf_le k.1 k'.1]⟩

theorem h1_le (e : C.Elementary χ) (e' : C.Elementary ψ) (le : χ ≤ ψ) (hw : 0 < w) (l : w ≤ F.width) (hη : 0 < η) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    IsSubbundlePair (φ (F.K (h • ψ) ⊓ F.T w)) (φ (F.K (h • χ) ⊓ F.T w)) ∧ h1 (φ (F.K (h • ψ) ⊓ F.T w)) (φ (F.K (h • χ) ⊓ F.T w)) 0 ≤ η * h := by
  obtain ⟨M, k⟩ := T.elementary e; obtain ⟨M', k'⟩ := T.elementary e'
  obtain ⟨v, small, hv, vw⟩ := ((eventually_mul_le M hη).and (Ioc_mem_nhdsGT hw)).exists
  filter_upwards [k w hw l, k' w hw l, k v hv (vw.trans l), eventually_mul_le (mass ψ) hv, self_mem_nhdsWithin] with h k k' n m (q : 0 < h)
  have p := e.isOpen.profile.smul q.le; have p' := e'.isOpen.profile.smul q.le
  replace le := smul_le_smul_of_nonneg_left le q.le
  replace m : mass (h • ψ) ≤ v := by simpa [mul_comm] using m
  have m' := (mass_mono p p' le).trans m
  have sub := F.K_anti p p' le; have sub' := F.T_mono vw
  have s : IsSubbundlePair (φ (F.K (h • ψ) ⊓ F.T w)) (φ (F.K (h • χ) ⊓ F.T w)) := ⟨k'.1, k.1, φ.mono (by member) (by member) (by order)⟩
  refine ⟨s, (h1_le_of_sup (isSubbundlePair_bot n.1) s bot_le ?_ 0).trans ((h1_le_ht (isSubbundlePair_bot n.1) le_rfl).trans (n.2.trans (by gcongr)))⟩
  rw [← φ.map_sup (by member) (by member)]; congr 1
  refine F.eq_of_le (by order) ?_
  have r := congrArg (F.width * ·) (rk_sup_add_inf (F.K (h • χ) ⊓ F.T v) (F.K (h • ψ) ⊓ F.T w))
  rw [show F.K (h • χ) ⊓ F.T v ⊓ (F.K (h • ψ) ⊓ F.T w) = F.K (h • ψ) ⊓ F.T v by order] at r
  simp only [mul_add, F.rk_K_T, p, p', l, vw.trans l, max_eq_left, sub_nonneg, m, m', m.trans vw, m'.trans vw] at r ⊢; linarith

variable [C.Wide]

theorem exists_le_hp (P : SmoothingHypothesisPrice K) (e : C.Elementary ψ) (pos : 0 < mass ψ) : ∃ M ≥ 0, ∀ w > 0, 2 * w ≤ F.width → ∀ B, C.Alg B → On F.sitesᶜ B →
    High ⊥ B (-w) → ∀ b t, ∃ u ∈ tsupport ψ, t * rk B - M * w ≤ hp b (φ (C.tr u (B : L.Sub Unit))) t := by
  obtain ⟨M, hM⟩ := T.elementary e
  have W := F.width_pos
  refine ⟨2 * F.width * (2 * |M| + 3) / mass ψ + 1, by positivity, fun w hw l B a o H b t => by_contra fun n => ?_⟩
  push Not at n
  have hw' : 0 < 2 * w := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (2 * |M| + 3) * w / mass ψ := ⟨_, rfl⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (div_pos hw W) |b|
  obtain ⟨δ, hδ, val⟩ := F.values a o ε hε
  obtain ⟨χ, e', k, le, big⟩ := exhaust (C := C) (p := fun χ => ∀ η > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
    (m * mass χ - η) * h ≤ ht (φ (F.K (h • χ) ⊓ F.T (2 * w)) ⊔ φ (F.Γ B))) e.isOpen hδ (half_pos pos)
    (fun η hη => eventually_nhdsWithin_of_forall fun h (q : 0 < h) => le_trans (by simp; positivity)
      (ht_nonneg (Neutral.sup (T.neutral (by simpa using F.const_T _)) (T.neutral (F.const_Γ _))).1)) fun χ α u mem e e' d near ih η hη => by
    filter_upwards [ih _ (half_pos hη), T.h1_le e (e.sup e') le_sup_left hw' l (half_pos hη), eventually_thin e'.isOpen hδ near,
      eventually_mul_le (mass (χ ⊔ α)) hw, self_mem_nhdsWithin] with h ih ⟨s, one⟩ thin μ (q : 0 < h)
    have p := e.isOpen.profile.smul q.le; have p' := (e.sup e').isOpen.profile.smul q.le
    have add : mass (χ ⊔ α) = mass χ + mass α := by simpa [d] using mass_sup_add_inf e.isOpen.profile e'.isOpen.profile
    have μ' := mul_nonneg q.le (mass_nonneg e'.isOpen.profile)
    have a' := C.alg_tr u a; have o' := C.on_tr a o u
    have i χ : Indep (φ (F.K χ ⊓ F.T (2 * w))) (φ (C.tr u B)) := T.indep (by member) a' F.indep
    have main := layer_le P s (T.neutral (F.const_Γ B)).1 (i _) (i _) b t
    have x : exc (F.Γ B ⊓ (F.K (h • χ) ⊓ F.T (2 * w))) (F.K (h • (χ ⊔ α)) ⊓ F.T (2 * w) ⊔ C.tr u B) ≤ ε * (h * mass α) := by
      have v := val _ (by simpa using thin.shift u⁻¹)
      rw [← (C.tr u).exc_apply_apply (by member) (by member), (C.tr u).map_sup (by member) a, C.tr_const u (F.const_Γ B), F.tr_K (thin.shift _).profile,
        mass_shift, mass_smul, show Z.shift u (Z.shift u⁻¹ (h • α)) = h • α by ext; simp [shift]] at v
      rw [smul_sup_profile q, F.K_sup p thin.profile, inf_right_comm, inf_sup_indep F.indep F.indep]
      grw [excess_inf_le₂, excess_eq_zero₂.2 (le_sup_of_le_left inf_le_right), zero_add, ← v]; exact excess_mono₃ inf_le_left le_rfl
    have r χ (p : IsProfile χ) (μ : mass χ ≤ w) : rk (φ (F.K χ ⊓ F.T (2 * w))) = (2 * w - mass χ) / F.width ∧
        rk (φ (F.Γ B) ⊓ φ (F.K χ ⊓ F.T (2 * w))) = ((2 * w - mass χ) * rk B - ht B) / F.width := by
      rw [← φ.map_inf (by member) (by member), φ.rk_eq (by member), φ.rk_eq (by member), eq_div_iff W.ne', eq_div_iff W.ne', mul_comm _ F.width,
        mul_comm _ F.width, ← inf_assoc, F.rk_K_T p l, F.rk_Γ_K B p l, H.2.h0_eq H.1 (by linarith), ht_bot, rk_bot]
      exact ⟨max_eq_left (by linarith), by ring⟩
    rw [add] at μ
    have r₁ := r _ p (by rw [mass_smul]; linarith); have r₂ := r _ p' (by rw [mass_smul, add]; linarith)
    rw [r₁.1, r₁.2, r₂.1, r₂.2, ← φ.map_inf (X := F.Γ B) (by member) (by member), ← φ.map_sup (by member) a', φ.exc_apply_apply (by member) (by member)] at main
    grw [x] at main
    simp only [mass_smul, add] at main
    have n : m + w / F.width ≤ (t * rk B - hp b (φ (C.tr u B)) t) / F.width := by
      rw [le_div_iff₀ W, add_mul, div_mul_cancel₀ _ W.ne', hm]; linear_combination (n u mem).le
    linear_combination main + m * h * add + ih + one + mul_le_mul_of_nonneg_left (add_le_add n small.le) μ'
  obtain ⟨h, k, ⟨s, one⟩, ⟨-, top⟩, (q : 0 < h)⟩ := ((k w hw).and ((T.h1_le e' e le hw' l hw).and ((hM _ hw' l).and self_mem_nhdsWithin))).exists
  have h₁ := le_h1 s s.1 le_rfl s.3 0; have h₂ := ht_sup_neutral s.2 (T.neutral (F.const_Γ B))
  have h₃ : (2 * |M| + 3) * w ≤ m * mass χ := by
    rw [hm, div_mul_eq_mul_div, le_div_iff₀ pos]; linear_combination 2 * (2 * |M| + 3) * w * big
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) (mul_pos hw q).le, mul_pos hw q]

theorem exists_compact_height_image_le (P : SmoothingHypothesisPrice K) : ∃ U, IsCompact U ∧ ∃ M ≥ 0, ∀ᶠ w in 𝓝[>] 0, ∀ B : L.Sub Unit, C.Alg B → High ⊥ B (-w) →
    ∃ u ∈ U, Bdl (φ (C.tr u B)) ∧ ht (φ (C.tr u B)) ≤ M * w := by
  obtain ⟨ψ, k, p, cont, adj, pos, -⟩ := C.exists_bump one_pos
  have e := Square.Elementary.bump 1 k p cont adj one_pos
  obtain ⟨M, M0, main⟩ := T.exists_le_hp P e (by simpa using mass_pos p cont pos)
  refine ⟨_, e.isOpen.compact, M, M0, ?_⟩
  filter_upwards [eventually_mul_le 2 F.width_pos, self_mem_nhdsWithin] with w l hw B a H
  wlog o : On F.sitesᶜ B generalizing B
  · obtain ⟨g, o⟩ := exists_on_compl F.countable B
    obtain ⟨u, m, b, h⟩ := this _ (C.copious_alg.perm g a) (by simpa using H.perm g) o
    rw [C.tr_perm u g a, T.map_perm g (C.alg_tr u a)] at b h
    rw [subbundle_perm_iff] at b; exact ⟨u, m, b, ht_perm g b ▸ h⟩
  choose u m k using fun n : ℕ => main w hw l B a o H (2 * n) n
  let X (n : ℕ) := smoothing (2 * n) (φ (C.tr (u n) B)) n
  have b n : Bdl (X n) := subbundle_smoothing ..
  replace k n : ht (X n) + dist (φ (C.tr (u n) B)) (X n) * n ≤ M * w := by
    have := k n
    rw [hp_eq, abs_of_nonneg (by positivity)] at this
    rw [dist_comm, dist_eq_two_mul_excess, φ.rk_eq (C.alg_tr _ a), (C.tr _).rk_eq a]; linarith
  obtain ⟨z, mem, j, mono, lim⟩ := e.isOpen.compact.tendsto_subseq m
  refine ⟨z, mem, bdl_and_height_le_of_tendsto (Z := X ∘ j) ((((φ.continuous (C.alg_tr · a) (C.continuous_tr a)).tendsto z).comp lim).congr_dist ?_)
    tendsto_const_nhds (.of_forall fun n => ⟨b _, (le_add_of_nonneg_right (by positivity)).trans (k _)⟩)⟩
  refine (squeeze_zero' (f := fun n => dist (φ (C.tr (u n) B)) (X n)) (by simp) ((eventually_gt_atTop 0).mono fun n p => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (M * w))).comp mono.tendsto_atTop
  rw [le_div_iff₀ (by positivity)]; linarith [k n, ht_nonneg (b n)]

end Tame
end GaussianFoundations.Rigid
