import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FarTestBounds
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Pieces
import GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.Main
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist
import GaussianModel.FormsAsCovers.MainTheorem.Products.Main
import GaussianModel.FormsAsCovers.MainTheorem.Model.Gradings.Roofs
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.InscribedPolytopes

namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices
open FormsAsCovers.Summit.Near (meanAt)

theorem exists_polar_above {P : Type} [Divisors P] {d} [NeZero d] (X : Summit.Model P d) {p : (Summit.convex P).Convex → Prop} (h : ∀ᶠ H in polars P, p H) :
    ∃ H : (Summit.convex P).Convex, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) ∧ X.IsBig H.1 ∧ p H := by
  obtain ⟨L, c, h⟩ := exists_polar h
  obtain ⟨M, size⟩ := c.exists_size
  have more := Grand.Limit.IsConvex.const_mul (Divisors.majorant_mem (P := P)) (add_nonneg size.nonneg zero_le_one)
  have large : Summit.Diagonal.IsLarge fun q => L q + (M + 1) * majorant q := ⟨1, one_pos, fun q => by dsimp; linarith [neg_le_of_abs_le (size q)]⟩
  exact ⟨⟨_, c.add more⟩, ⟨1, one_pos, fun q => by dsimp; linarith [neg_le_of_abs_le (size q)]⟩, large.isBig (c.add more) le_rfl,
    h _ (Prime.Term.mem_deg c (more.congr fun _ => (add_sub_cancel_left ..).symm))⟩

variable (G : Given)

variable {G}

theorem Choices.Frame.Has.both {C : Choices G} {Q H} {F : C.Frame Q H} {p q} (h : F.Has (p + q)) : F.Has p ∧ F.Has q := by
  have key {a b c : C.Top → ℝ} (h : IsConvex (a - (b + c))) (x : IsConvex b) (y : IsConvex c) : IsConvex (a - b) ∧ IsConvex (a - c) :=
    ⟨(show a - (b + c) + c = a - b by abel) ▸ Divisors.add_mem h y, (show a - (b + c) + b = a - c by abel) ▸ Divisors.add_mem h x⟩
  have x L := key (h L).1 (p.isConvex L).1 (q.isConvex L).1
  have y L := key (h L).2 (p.isConvex L).2 (q.isConvex L).2
  exact ⟨fun L => ⟨(x L).1, (y L).1⟩, fun L => ⟨(x L).2, (y L).2⟩⟩

theorem exists_padding {C : Choices G} {J : Type} [Finite J] [Nonempty J] (p : J → _) : ∃ q, ∀ {Q H} (F : C.Frame Q H), F.Has q → ∀ j, F.Has (p j) := by
  suffices ∀ s : Finset J, ∃ q, ∀ {Q H} (F : C.Frame Q H), F.Has q → ∀ j ∈ s, F.Has (p j) by simpa using this Set.finite_univ.toFinset
  exact Finset.cons_induction ⟨p (Classical.arbitrary J), by simp⟩ fun j _ _ ⟨q, h⟩ => ⟨p j + q, fun F k => (Finset.forall_mem_cons ..).2 (k.both.imp_right (h F))⟩

set_option maxHeartbeats 800000 in
variable (G) in
theorem roofed : ∀ᶠ C in choices G, Transport.IsHardWithSpares C.top := eventually_choices.2 fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ =>
  .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => .of_forall fun _ => ((Transport.eventually_hasTorus _).filter_mono Counted.aligned_le).mono
    fun _ h above spare => (h.square above).line.line.line.line.line.line.isRoofed (spare.2.square above).line.line.line.line.line.line

set_option maxHeartbeats 1600000 in
variable (G) in
theorem tendsto_filtered : ∀ᶠ C : Choices G in choices G, C.IsTied → C.IsUncorrelated → ∃ Φ : ℝ → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ A : C.FilterPositions,
    Tendsto (fun L => filtered A.weights (fun j => meanAt (fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2) Φ (A.y₁ + j)) (2 * L)) (periodic C.S) (𝓝 0) := by
  obtain ⟨Θ, early, pieces⟩ := pieces G
  filter_upwards [grids G, inscribed G, roofed G, far G, pieces, Near.Top.exists_signals Θ early] with C _ inscribes roofed far pieces near tied null
  refine (near null).imp fun Φ ⟨cont, compact, one, near⟩ => ⟨cont, compact, one, fun A => Metric.tendsto_nhds.2 fun ε e => mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  obtain ⟨⟨𝓛, enough, near⟩, r, pos, far, pieces⟩ := And.intro (near A)
    ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually ((far (Θ C)).and (pieces tied inscribes A)))).exists
  obtain ⟨B, g, κ, _, w, t, B0, total, products⟩ := Products.exists_signal_le C.dim le_rfl (Near.Second.width C.dim) (Near.Second.bound C.dim)
  obtain ⟨⟨i, -⟩, s, near⟩ := And.intro (Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)) (near r pos g)
  obtain ⟨β, β0, small⟩ := exists_pos_mul_lt e (∑ _ : Fin 2 → signs, 2 * B * (1 + (∑ k, |Near.Second.weights C.dim k|) * s))
  obtain ⟨j, far, ⟨n₁, R₁, poly₁, mem₁, pieces⟩, near⟩ := (far.and ((pieces β β0).and near)).exists
  obtain ⟨r₁, near⟩ := near _ _ poly₁ mem₁
  choose first p₁ borne far using far (C.total.isConvex poly₁) A
  obtain ⟨q, pieces, q0, products⟩ := ((pieces first r₁).and_eventually ((eventually_gt_atTop 0).and (products r₁))).exists
  choose C₀ one products using fun M : ℕ => products M
  choose η products pieces using fun M : ℕ => ((products M).and (pieces M _ (one M))).exists
  choose j₂ near far n R poly mem pieces using fun M => (near.and ((eventually_all.2 far).and (pieces M))).exists
  choose Ψ eq p far using fun M a => far M a (C.total.isConvex (poly M)) _ (enough a)
  choose p₂ pieces using fun M a => pieces M a _ _ (eq M a)
  have : Nonempty signs := ⟨1, by simp⟩
  choose pad has using fun M => exists_padding fun a => p₁ a + (p M a + p₂ M a)
  obtain ⟨H, above, big, borne, all⟩ := exists_polar_above C.top <| (eventually_all.2 borne).and <| eventually_countable_forall.2 fun M =>
    (near M _ _ (poly M) (mem M) (Ψ M) (pad M) 𝒰 le).and (eventually_all.2 fun a => (far M a).and (pieces M a))
  choose b bounds using fun a => (borne a).exists_bound q0
  obtain ⟨M, large⟩ := Finite.exists_le b
  obtain ⟨F, vertices, same, lim, full, lifts, k, low, K, stages⟩ := (all M).1 big
  replace has (a) := (has M F (fun _ => by simp [same, show Grand.Limit.IsConvex (0 : C.Top → ℝ) from .of_unit (zero_mem _)]) a).both.imp_right (·.both)
  replace bounds (a ψ) : F.frame.Bounds (Products.Lat.grid q 1 0 1) (F.τ₁ (Ψ M a) ψ) M := by
    rw [Choices.Frame.τ₁, eq]; exact Fibres.bounds_mono (bounds a F rfl (has a).1 ψ) (mod_cast large a)
  replace far (a) := ((all M).2 a).1 F (has a).2.1
  replace pieces (a) := ((all M).2 a).2 above F (has a).2.2 vertices full (bounds a) (far a)
  obtain ⟨δ, bound, o⟩ := ((eventually_all.2 fun a => products M vertices full (Products.hasRoofs_of_sliceHasRoof roofed _) (pieces a) β0 (bounds a) (far a) (lifts (a 0)) k low K).and
    (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨x, sum, stages⟩ := stages δ o
  have key (a) : ∃ S, Tendsto (x a) F.frame.𝒰 (𝓝 S) ∧ |S| ≤ β * (2 * B) * (1 + (∑ k, |Near.Second.weights C.dim k|) * s) := by
    obtain ⟨E, cone, signal⟩ := stages a
    choose S one le using fun σ => bound a (E σ) (cone σ).1 (cone σ).2.1 (Ψ M a).plain
    have lim (i) := ((one true i).sub (one false i)).congr (signal _)
    have e : S true i - S false i = ∑ l, w l * S true l - ∑ l, w l * S false l := by
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_congr rfl fun l _ => congrArg (w l * ·) (tendsto_nhds_unique (lim l) (lim i)), ← Finset.sum_mul, total, one_mul]
    refine ⟨_, lim i, ?_⟩
    grw [e, abs_sub, le true, le false, (cone true).2.2, (cone false).2.2]; exact le_of_eq (by ring)
  choose S each bound using key
  have lt : dist (∑ a, S a - 0) 0 < ε := by
    grw [Real.dist_0_eq_abs, sub_zero, Finset.abs_sum_le_sum_abs, bound]; exact lt_of_eq_of_lt (by rw [mul_rotate, ← Finset.sum_mul (a := β)]) small
  exact lim.frequently (((((tendsto_finsetSum _ fun a _ => each a).sub sum).congr fun _ => sub_sub_cancel ..).dist tendsto_const_nhds).eventually_lt_const lt).frequently |> 𝒰.frequently_iff_eventually.1

theorem Universe.IsUncorrelated.not_persists {U : Universe G} (null : U.IsUncorrelated) : ¬Persists fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2 := by
  obtain ⟨S, h⟩ := exists_choices_le (Q := fun U => Prime.IsTied U.L G.n) (Q' := fun U => Prime.AreTied U.L G.n) U Prime.isUsual_isTied (Prime.isUsual_areTied U.abs)
    ((tendsto_filtered G).mono fun _ h a b => h ⟨a, b⟩)
  refine Fibres.not_persists_rational (S := S) (fun _ => sq_nonneg _) fun δ pos => ?_
  obtain ⟨C, rfl, rfl, small, h⟩ := h (δ / 4) (by positivity)
  obtain ⟨⟨Φ, cont, compact, one, lim⟩, w, recovers⟩ := And.intro (h null) (C.recurrence.exists_weights C.frob.isChebotarev)
  refine ⟨w, Φ, cont, compact, one, fun y near avoids =>
    ((tendsto_id.const_mul_atTop' two_pos).mono_left (y := periodic C.S) inf_le_left).frequently (eventually_all.2 fun i => ?_).frequently⟩
  exact (lim ⟨w, recovers, y 0, y i, ⟨_, _, rfl, rfl⟩, near, (List.forall_mem_map (f := fun i => (y i : ℝ)) (l := [0, i])).2 fun i _ 𝔭 m j => by linarith [avoids i 𝔭 m j]⟩).eventually_le_const (by simp)

end FormsAsCovers.Summit.Main
