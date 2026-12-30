import GaussianModel.Foundations.CodesAndCurves.Rigidity.HeightBound

noncomputable section
namespace GaussianFoundations.Rigid
open Rules Filter Topology Set GaussianFoundations.Flow
variable {L K : Lin} [World L] [World K] {Z : Flow} {C : Square L Z} [C.Wide] {φ : PartialRankEmbedding C.Alg K} {F : Factor C} {B : L.Sub Unit} {U : Set Z}
  {c t w δ η : ℝ}

theorem near_jets (a : C.Alg B) (o : On F.sitesᶜ B) (H : High ⊥ B (-w)) (l : w < F.width) (hη : 0 < η) : ∃ δ > 0, ∀ α, Thin δ 1 α →
    mass α = F.width * (1 - rk (F.K α)) ∧ dist (F.Γ B ⊔ F.K α) (B ⊔ F.K α) ≤ η * (1 - rk (F.K α)) := by
  have W := F.width_pos
  obtain ⟨δ, hδ, val⟩ := F.values a o (η / F.width / 2) (by positivity)
  obtain ⟨δ', hδ', μ⟩ := Thin.mass_le Z (lt_min W (sub_pos.2 l))
  refine ⟨min δ δ', by positivity, fun α thin => ?_⟩
  replace val := val α (thin.mono (min_le_left ..)); replace μ := le_min_iff.1 (μ 1 α (thin.mono (min_le_right ..)))
  have e : mass α = F.width * (1 - rk (F.K α)) := by rw [mul_sub, F.rk_K thin.profile, max_eq_left (by linarith)]; ring
  have r := F.rk_Γ_K B thin.profile le_rfl; have r' := F.rk_Γ B
  rw [H.2.h0_eq H.1 (by linarith)] at r r'; rw [F.T_width, inf_top_eq] at r
  have same : rk (F.Γ B ⊔ F.K α) = rk (B ⊔ F.K α) := mul_left_cancel₀ W.ne' <| by
    rw [(F.indep' (A := B) (B := F.K α)).rk_sup]; rw [rk_bot] at r r'
    linear_combination F.width * rk_sup_add_inf (F.Γ B) (F.K α) - r + r' + rk B * e
  refine ⟨e, ?_⟩
  rw [sup_comm] at val
  grw [dist_eq_two_mul_excess, same, excess_sup_le₂, val, excess_eq_zero₂.2 le_sup_right, e]; apply le_of_eq; field_simp; ring

def Light (φ : PartialRankEmbedding C.Alg K) (U : Set Z) (t : ℝ) : Prop :=
  ∀ᶠ w in 𝓝[>] 0, ∀ B : L.Sub Unit, C.Alg B → High ⊥ B (-w) → ∃ u ∈ U, Bdl (φ (C.tr u B)) ∧ ht (φ (C.tr u B)) ≤ t * w

namespace Tame
variable (T : Tame φ F c)
include T

theorem exists_thin (k : IsCompact U) (t0 : 0 ≤ t) (H : Light φ U t) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ α, Thin δ 1 α ∧ 0 < mass α ∧ ∃ u ∈ U, Bdl (φ (C.tr u (F.K α))) ∧ ht (φ (C.tr u (F.K α))) ≤ (t + η) * mass α := by
  obtain ⟨ψ, bump, p, cont, adj, pos, near⟩ := C.exists_bump hδ
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt hη (t + 1)
  obtain ⟨E, E0, hE⟩ := (k.bddAbove_image Z.continuous_exp.continuousOn).exists_ge 0
  have o := IsOpenProfile.of_continuous p cont; have W := F.width_pos; have c0 := T.pos
  replace pos := mass_pos p cont pos
  obtain ⟨r, (hr : 0 < r), H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 H
  obtain ⟨h, thin, wide, shallow, rare, (q : 0 < h)⟩ := ((eventually_thin o hδ near).and <| (eventually_mul_le c W).and <|
    (eventually_mul_le ((1 + θ) * mass ψ) hr).and <|
    (eventually_mul_le (c * E * (C.genus + mass ψ ^ 2)) (by positivity : 0 < F.width * (θ * mass ψ) ^ 2)).and self_mem_nhdsWithin).exists
  have ⟨b, up⟩ := F.ht_bump bump q W.le le_rfl 1
  simp only [F.T_width, inf_top_eq, show Z.shift 1 ψ = ψ by ext; simp [shift], Z.exp_one] at b up
  have s := isSubbundlePair_bot b; have a := C.alg_step C.Alg.bot (F.alg_K _) s (-((1 + θ) * mass ψ * h))
  obtain ⟨u, m, b', up'⟩ := H ⟨by positivity, shallow⟩ _ a (.step s _)
  have le := step_le s (-((1 + θ) * mass ψ * h))
  have h₁ := F.comass_mul_le (o.smul q.le) (bundle_step s _) le; have h₂ := ht_step_le_right s (-((1 + θ) * mass ψ * h))
  generalize step ⊥ (F.K (h • ψ)) _ = X at *
  rw [comass_smul, ← mass_adj, adj] at h₁
  have h₃ : F.width - h * mass ψ ≤ F.width * rk (F.K (h • ψ)) := by simp [F.rk_K thin.profile]
  have h₄ : F.width * (θ * mass ψ) * (rk (F.K (h • ψ)) - rk X) ≤ (C.genus + mass ψ ^ 2) * h :=
    le_of_mul_le_mul_left (by linear_combination F.width * (h₁ + h₂) + up + h * mass ψ * h₃) q
  have h₅ : c * Z.exp u * (rk (F.K (h • ψ)) - rk X) ≤ θ * mass ψ := by
    have := sub_nonneg.2 (rk_mono le)
    grw [hE _ ⟨u, m, rfl⟩]
    exact le_of_mul_le_mul_left (a := F.width * (θ * mass ψ)) (by linear_combination c * E * h₄ + rare) (by positivity)
  have high := T.high bump q wide le_rfl u
  rw [F.T_width, inf_top_eq, show h • Z.shift u ψ = Z.shift u (h • ψ) from rfl, ← F.tr_K thin.profile] at high
  have a' := C.alg_tr u a; have aK := C.alg_tr u (F.alg_K (h • ψ))
  have h₆ := slopesGe_zero.1 high.2 _ b' bot_le (φ.mono a' aK ((C.tr u).mono a (F.alg_K _) le))
  rw [φ.rk_eq a', φ.rk_eq aK, (C.tr u).rk_eq a, (C.tr u).rk_eq (F.alg_K _)] at h₆
  refine ⟨_, thin, by rw [mass_smul]; positivity, u, m, high.bundle_of_high, ?_⟩
  rw [mass_smul]; linear_combination h₆ + up' + h * h₅ + h * mass ψ * small.le

theorem exists_high (P : SmoothingHypothesisPrice K) (k : IsCompact U) (t0 : 0 ≤ t) (H : Light φ U t) :
    ∃ u ∈ U, ∀ w < F.width, ∀ B : L.Sub Unit, C.Alg B → High ⊥ B (-w) → High ⊥ (φ (C.tr u B)) (-(t * F.width)) := by
  have W := F.width_pos
  choose α thin pos u m b up using fun n : ℕ => T.exists_thin k t0 H (Nat.one_div_pos_of_nat (n := n)) (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨z, mem, j, mono, lim⟩ := k.tendsto_subseq m
  refine ⟨z, mem, fun w l B a H => ?_⟩
  wlog o : On F.sitesᶜ B generalizing B
  · obtain ⟨g, o⟩ := exists_on_compl F.countable B
    simpa [C.tr_perm z g a, T.map_perm g (C.alg_tr z a)] using (this _ (C.copious_alg.perm g a) (by simpa using H.perm g) o).perm g⁻¹
  refine high_of_jets P (by positivity) fun η hη => ?_
  obtain ⟨δ, hδ, near⟩ := near_jets a o H l (half_pos hη)
  obtain ⟨n, small, close⟩ := ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp mono.tendsto_atTop).eventually_le_const
    (lt_min hδ (div_pos hη W))).and (Metric.tendsto_nhds.1 (((C.continuous_tr a).tendsto z).comp lim) _ (half_pos hη))).exists
  simp only [Function.comp, le_min_iff] at small close
  generalize j n = n at *
  obtain ⟨e, near⟩ := near _ ((thin n).mono small.1)
  have aK := F.alg_K (α n); have oK := C.on_tr aK (F.on_K _) (u n)
  have i u' := On.indep_compl oK (C.on_tr a o u')
  refine ⟨φ (C.tr (u n) (F.K (α n))), _, T.indep (by member) (by member) (i z), b n, T.neutral (F.const_Γ B), ?_⟩
  rw [φ.rk_eq (by member), (C.tr _).rk_eq aK, ← φ.map_sup (by member) (by member), ← φ.map_sup (by member) (by member),
    φ.dist_eq (by member) (by member)]
  have r : 0 < 1 - rk (F.K (α n)) := pos_of_mul_pos_right (e ▸ pos n) W.le
  refine ⟨sub_pos.1 r, by grw [up, e, small.2]; apply le_of_eq; field_simp, ?_⟩
  rw [← (C.tr (u n)).dist_eq (by member) (by member), (C.tr _).map_sup (by member) aK, (C.tr _).map_sup a aK, C.tr_const _ (F.const_Γ B)] at near
  have d := dist_sup_pow (i (u n)).symm (i z).symm
  rw [Lin.Sub.pow_unit, (C.tr _).rk_eq aK] at d
  grw [dist_triangle _ (C.tr (u n) B ⊔ C.tr (u n) (F.K (α n))), near, d, close]; linarith

end Tame

theorem High.tr (H : High ⊥ B (-w)) (a : C.Alg B) (u : Z) : High ⊥ (C.tr u B) (-(Z.exp u * w)) := by
  obtain ⟨b, e⟩ := C.ht_tr a H.bundle_of_high u
  refine ⟨isSubbundlePair_bot b, (slopesGe_iff (isSubbundlePair_bot b)).2 ?_⟩
  have := h0_sub_h1 ⊥ (C.tr u B) (Z.exp u * w)
  rw [C.h0_tr a, e, (C.tr u).rk_eq a, H.2.h0_eq H.1 (by simp), ht_bot] at this
  rw [neg_neg]; linarith

theorem exists_ratio (P : SmoothingHypothesisPrice K) (H : ∀ w, ∃ F : Factor C, w ≤ F.width ∧ ∃ c, Tame φ F c) : ∃ d, Ratio φ d := by
  obtain ⟨F, -, c, T⟩ := H 0
  let S := {d | ∃ w > 0, Bounds φ w (d * w)}
  have S0 : ∀ d ∈ S, 0 ≤ d := fun d ⟨w, p, h⟩ => nonneg_of_mul_nonneg_left (h.nonneg p.le) p
  have mem {w t} (p : 0 < w) (h : Bounds φ w t) : t / w ∈ S := ⟨w, p, by rwa [div_mul_cancel₀ _ p.ne']⟩
  have ne : S.Nonempty := by
    obtain ⟨U, k, M, M0, h⟩ := T.exists_compact_height_image_le P
    obtain ⟨u, -, h⟩ := T.exists_high P k M0 h
    obtain ⟨w, p, l⟩ := exists_pos_mul_lt F.width_pos (Z.exp u⁻¹)
    exact ⟨_, mem (t := M * F.width) p fun B a b => by simpa only [C.tr_tr _ _ a, inv_mul_cancel, C.tr_one a] using h _ l _ (C.alg_tr _ a) (b.tr a u⁻¹)⟩
  refine ⟨sInf S, T.1, fun {w t} p => ⟨fun h => (le_div_iff₀ p).1 (csInf_le ⟨0, S0⟩ (mem p h)), fun l => .mono ?_ le_rfl l⟩⟩
  refine .of_tendsto (l := 𝓝[>] sInf S) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const w)
    (eventually_nhdsWithin_of_forall (s := Ioi _) fun d (l : sInf S < d) => ?_).frequently
  obtain ⟨d', m, l⟩ := exists_lt_of_csInf_lt ne l
  have light : Light φ {1} d := by
    obtain ⟨v, hv, h⟩ := m
    filter_upwards [Ioo_mem_nhdsGT hv, eventually_mul_le d (mul_pos (sub_pos.2 l) hv)] with ε ⟨p, lt⟩ small B a b
    have k := (h.shrink T.1 p lt).mono le_rfl (mul_le_mul_of_nonneg_right (b := d' * v / (v - ε)) (c := d)
      ((div_le_iff₀ (sub_pos.2 lt)).2 (by linarith)) p.le)
    have := (k a b).ht_le
    rw [rk_bot, ht_bot] at this
    exact ⟨1, rfl, by rw [C.tr_one a]; exact ⟨(k a b).bundle_of_high, by nlinarith [k.nonneg p.le, rk_le_one (φ B)]⟩⟩
  have lim : Tendsto (fun v : ℝ => (d + d * (1 + w) / v) * w) atTop (𝓝 (d * w)) := by
    simpa using (((tendsto_const_nhds (x := d * (1 + w))).div_atTop tendsto_id).const_add d).mul_const w
  refine .of_tendsto lim (frequently_atTop.2 fun v => ?_)
  obtain ⟨F, wide, c, T⟩ := H (|v| + 2 + w)
  obtain ⟨_, rfl, h⟩ := T.exists_high P isCompact_singleton ((S0 _ m).trans l.le) light
  have k : Bounds φ (F.width - 1) (d * F.width) := fun B a b => C.tr_one a ▸ h _ (by simp) B a b
  have q : 0 < F.width - 1 - w := by linarith [abs_nonneg v]
  exact ⟨F.width - 1 - w, by linarith [le_abs_self v], (k.shrink T.1 p (sub_pos.1 q)).mono le_rfl (le_of_eq (by field_simp; ring))⟩

end GaussianFoundations.Rigid
