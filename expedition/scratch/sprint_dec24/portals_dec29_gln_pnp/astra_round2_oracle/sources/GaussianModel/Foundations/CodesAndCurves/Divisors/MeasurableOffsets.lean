import GaussianModel.Foundations.CodesAndCurves.Divisors.VisibleOffsets

noncomputable section
namespace GaussianFoundations.Parts
open Filter Topology MeasureTheory Sheaf Places Probe Integers Set
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] {α : Type} {Z : Flow} {X Y : L.Sub Unit}

theorem mul_locDist_le (v : L.Place) {a a' : ℝ} (p : 0 ≤ a) (p' : 0 ≤ a') (x : Bdl X) (y : Bdl Y) :
    a * locDist v a X Y ≤ a' * locDist v a' X Y + 4 * |a - a'| := by
  have l := (le_abs_self _).trans ((abs_lenTo_sub_le (sheaf X ⊔ sheaf Y) v a a').trans (mul_le_of_le_one_left (abs_nonneg _) (rk_le_one _)))
  have r (X : L.Sub Unit) := mul_le_mul (neg_le_abs (a - a')) (rk_le_one X) (rk_nonneg X) (abs_nonneg _)
  rw [← mul_locRk v p x y, ← mul_locRk v p' x y] at l
  simp only [locDist_eq]; linarith [r X, r Y]

theorem _root_.GaussianFoundations.Probe.Cuts.lenDist_le (C : Cuts L L') {V : L.Div} {E} (p : 0 ≤ V) (e : Visible E) {t : ℝ} (q : 0 ≤ t) (x : Bdl X) (y : Bdl Y) :
    lenDist (t • C.cut V E) (C.φ X) (C.φ Y) ≤ t * ∫ v in E, order V v * locDist v (t * order V v) X Y := by
  have o v := mul_nonneg q (order_nonneg V v)
  by_cases z : ddeg (t • C.cut V E) = 0
  · rw [lenDist, z, zero_mul]; exact mul_nonneg q (integral_nonneg fun v => mul_nonneg (order_nonneg V v) (locDist_nonneg ..))
  have i := (integrable_order V).const_mul t
  have l : lenAt (t • C.cut V E) (.fst + .snd) ((C.φ X).prod (C.φ Y)) = ∫ v in E, lenTo (sheaf X ⊔ sheaf Y) v (t * order V v) := by
    rw [← C.cut_smul, ← Lax.map_prod, C.lenAt_cut _ (smul_div_nonneg q p) e (Bdl.prod x y), sheaf_prod x y, ← Lin.Sub.sup_eq_map,
      ← integral_indicator e.measurableSet]
    exact integral_congr_ae ((order_smul p q).mono fun v h => by by_cases m : v ∈ E <;> simp [m, h])
  have k v : t * (order V v * locDist v (t * order V v) X Y) = 2 * lenTo (sheaf X ⊔ sheaf Y) v (t * order V v) - (rk X + rk Y) * (t * order V v) := by
    rw [← mul_locRk v (o v) x y, locDist_eq]; ring
  rw [← integral_const_mul, funext k, integral_sub ((integrable_lenTo _ i).const_mul _).restrict (i.const_mul _).restrict]
  simp only [integral_const_mul]
  rw [← l, ← C.divisorDegree_cut p e, ← smul_eq_mul t, ← map_smul, lenDist, distAt, Emb.rk_eq, Emb.rk_eq]; apply le_of_eq; field_simp; ring

variable {b : Bounds Z} {A : Z → L.Sub Unit} (S : Spread b A α)

theorem mean_le (P G) {f g : α → L.Place → ℝ} (h : ∀ a, Test (f a)) (k : ∀ a, Test (g a)) {c d r : ℝ}
    (l : ∀ a ∈ S.s P, ∀ v, c * (order (S.V P a) v * f a v) ≤ d * (order (S.V P a) v * g a v) + r * order (S.V P a) v) :
    c * mean S P G f ≤ d * mean S P G g + r * mean S P G 1 := by
  simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib, ← integral_const_mul, Pi.one_apply, mul_one]
  refine Finset.sum_le_sum fun a m => ?_
  have i := (((k a).integrable (S.V P a)).const_mul d).restrict (s := G a)
  have j := ((integrable_order (S.V P a)).const_mul r).restrict (s := G a)
  exact (integral_mono (((h a).integrable _).const_mul c).restrict (i.add j) (l a m)).trans_eq (integral_add i j)

def miss (c : ℝ) (z : Z) (P : ℝ) (a : α) (σ : Z) (v : L.Place) : ℝ := locDist v (c * order (S.V P a) v) (A z) (A (z * σ * Z.real (-P)))

theorem miss_mem (c z P a σ v) : miss S c z P a σ v ∈ Icc 0 1 := ⟨locDist_nonneg .., (locDist_le_card ..).trans (by simp)⟩

def cost (P : ℝ) (G : α → Set L.Place) (σ : α → L.Place → Z) (c : ℝ) (z : Z) : ℝ := c * mean S P G fun a v => miss S c z P a (σ a v) v

variable (f : b.Fits b.height A)
include f

theorem cost_offset_perturbation_le {P} (G) {σ σ' : α → L.Place → Z} (m : ∀ a, Measurable (σ a)) (m' : ∀ a, Measurable (σ' a)) {c c' r : ℝ} (p : 0 ≤ c) (p' : 0 ≤ c') {z z'}
    (d : dist (A z) (A z') ≤ r) (e : ∀ a ∈ S.s P, ∀ v, dist (A (z' * σ a v)) (A (z' * σ' a v)) ≤ r) :
    cost S P G σ c z ≤ cost S P G σ' c' z' + (4 * |c - c'| + 3 * c' * r) * mean S P G 1 := by
  have test {σ : L.Place → Z} (m : Measurable σ) c z a : Test fun v => miss S c z P a (σ v) v :=
    ⟨measurable_locDist' (X := fun _ => A z) (Y := fun σ => A (z * σ * Z.real (-P))) continuous_const (f.continuous.comp (by fun_prop))
      measurable_id ((measurable_order _).const_mul c) m, fun _ => miss_mem ..⟩
  refine mean_le S P G (fun a => test (m a) ..) (fun a => test (m' a) ..) fun a s v => ?_
  have o := order_nonneg (S.V P a) v
  have i := mul_locDist_le v (mul_nonneg p o) (mul_nonneg p' o) (f.bdl z) (f.bdl (z * σ a v * Z.real (-P)))
  have j : miss S c' z P a (σ a v) v ≤ miss S c' z' P a (σ' a v) v + 3 * r := (locDist_le_add ..).trans <| add_le_add_right (by
    rw [f.dist_mul]; linarith [e a s v, f.dist_mul z z' (σ a v), dist_triangle (A (z * σ a v)) (A (z' * σ a v)) (A (z' * σ' a v))]) _
  rw [← sub_mul, abs_mul, abs_of_nonneg o] at i
  unfold miss at *; linarith [mul_le_mul_of_nonneg_left j (mul_nonneg p' o)]

theorem exists_nets (ne : b.offsets.Nonempty) : ∃ (t : ℝ → Finset Z) (ρ : ℝ → Z → Z), (∀ P, ↑(t P) ⊆ b.offsets ∧ Measurable (ρ P) ∧ ∀ σ, ρ P σ ∈ t P) ∧
    ∀ r > 0, ∀ᶠ P in atTop, ∀ σ ∈ b.offsets, ∀ z, dist (A (z * ρ P σ)) (A (z * σ)) ≤ r := by
  choose t s cover using fun P : ℝ => b.isCompact.elim_nhds_subcover (Metric.ball · (Real.exp (-P))) fun σ _ => Metric.ball_mem_nhds σ (Real.exp_pos _)
  simp only [subset_def, mem_iUnion, exists_prop, Metric.mem_ball'] at cover
  choose ρ m k l using fun P => exists_best (t := t P) (g := fun τ σ : Z => dist τ σ) (by fun_prop) ((cover P _ ne.some_mem).imp fun _ => And.left)
  refine ⟨t, ρ, fun P => ⟨s P, m P, k P⟩, fun r p => ?_⟩
  obtain ⟨δ, q, u⟩ := Metric.uniformContinuous_iff.1 f.uniformContinuous r p
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const q] with P e σ h z
  obtain ⟨τ, i, d⟩ := cover P σ h
  exact (u (by rw [dist_mul_left]; linarith [l P σ τ i])).le

theorem exists_visible : ∃ (t : ℝ → Finset Z) (G : ℝ → α → Set L.Place) (σ : ℝ → α → L.Place → Z), (∀ P, ↑(t P) ⊆ b.offsets) ∧
    (∀ P a, Choice (t P) (G P a, σ P a)) ∧ (∀ᶠ P in atTop, 0 < mean S P (G P) 1) ∧ ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ P in atTop,
      cost S P (G P) (σ P) (b.depth ε * Z.exp z / mean S P (G P) 1) z ≤ b.depth ε * Z.exp z * η := by
  obtain ⟨t, ρ, h, fine⟩ := exists_nets f <| by
    obtain ⟨P, e⟩ := S.mass.exists
    obtain ⟨a, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
    obtain ⟨v, -⟩ := exists_ne_zero_of_integral_ne_zero n
    exact ⟨_, S.mem v m⟩
  let u := TopologicalSpace.denseSeq Z
  have meas P a : Measurable fun v => ρ P (S.offset P a v) := (h P).2.1.comp (S.measurable P a)
  obtain ⟨q, k, lim⟩ := exists_choices S (g := fun j : Option (ℚ × ℕ) => j.elim 1 fun j => miss S |j.1| (u j.2))
    (Option.rec (fun _ _ _ => measurable_const) fun _ P a _ => visible_locDist (S.nonneg P a) (abs_nonneg _) _ _)
    (Option.rec (by simp) fun _ => miss_mem S _ _) (fun P => ⟨_, (h P).2.2 1⟩) meas fun P _ _ => (h P).2.2 _
  have mass : ∀ᶠ P in atTop, mean S P (S.given P) 1 = 1 := by simpa only [mean, Pi.one_apply, mul_one] using S.mass
  have one : Tendsto (fun P => mean S P (fun a => (q P a).1) 1) atTop (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.1 ((lim none).congr' (mass.mono fun P e => congrArg (_ - ·) e))
  have pos := one.eventually_const_lt one_pos
  refine ⟨t, _, _, fun P => (h P).1, k, pos, fun ε e z η l => ?_⟩
  have p := mul_pos (b.depth_pos e) (Z.exp_pos z)
  have cross := S.crosses ε e z
  generalize b.depth ε * Z.exp z = c at *
  obtain ⟨r, r0, small⟩ := exists_pos_mul_lt (mul_pos p (sub_pos.2 l)) (8 + 7 * c)
  obtain ⟨c', lo, hi⟩ := exists_rat_btwn (max_lt p (sub_lt_self c r0))
  rw [max_lt_iff] at lo
  obtain ⟨n, d : dist (A z) (A (u n)) < r⟩ := (TopologicalSpace.denseRange_denseSeq Z).exists_mem_open
    (isOpen_lt ((continuous_const (y := A z)).dist f.continuous) (continuous_const (y := r))) ⟨z, by simpa⟩
  have near : |c - c'| < r := by rw [abs_of_pos (sub_pos.2 hi)]; linarith
  have err := ((lim (some (c', n))).const_mul (c' : ℝ)).add
    ((((((tendsto_const_nhds (x := c)).div one one_ne_zero).sub_const (c' : ℝ)).abs.const_mul 4).add_const (3 * c' * r)).mul one)
  filter_upwards [err.eventually_le_const (u := 4 * r + 3 * c * r) (by simp; nlinarith), pos, mass, fine r r0, cross (ε + r) (by linarith)]
    with P err pos mass fine cross
  have i := cost_offset_perturbation_le S f (P := P) (fun a => (q P a).1) (fun a => (k P a).2.mono visible_le le_rfl) (fun a => (k P a).2.mono visible_le le_rfl)
    (div_pos p pos).le lo.1.le d.le (by simp [r0.le])
  have j := cost_offset_perturbation_le S f (S.given P) (meas P) (S.measurable P) lo.1.le p.le ((dist_comm ..).trans_le d.le) fun a m v => fine _ (S.mem v m) z
  have w : cost S P (S.given P) (S.offset P) c z ≤ c * (ε + r) := mul_le_mul_of_nonneg_left cross p.le
  rw [mass, abs_sub_comm] at j
  simp only [Option.elim, abs_of_pos lo.1, Pi.div_apply] at err
  unfold cost at *; linarith

theorem windows (S : Spread b A α) (C : Cuts L L') : Nonempty (Windows b fun z => C.φ (A z)) := by
  obtain ⟨t, G, σ, sub, k, pos, cross⟩ := exists_visible S f
  have e P a τ : Visible (G P a ∩ σ P a ⁻¹' {τ}) := (k P a).1.inter ((k P a).2 (measurableSet_singleton τ))
  have sum P a {g : Z → L.Place → ℝ} (i : ∀ τ, Integrable (g τ)) : ∑ τ ∈ t P, ∫ v in G P a ∩ σ P a ⁻¹' {τ}, g τ v = ∫ v in G P a, g (σ P a v) v := by
    classical
    have m τ := Visible.measurableSet ((k P a).2 (measurableSet_singleton τ))
    simp only [← setIntegral_indicator (m _)]
    rw [← integral_finsetSum _ fun τ _ => ((i τ).indicator (m τ)).restrict]; simp [indicator_apply, (k P a).3]
  let U P (x : α × Z) := |mean S P (G P) 1|⁻¹ • C.cut (S.V P x.1) (G P x.1 ∩ σ P x.1 ⁻¹' {x.2})
  have p P x : 0 ≤ U P x := smul_nonneg (by positivity) (C.nonneg _ (S.nonneg _ _))
  have d {P P' x y} (h : x.1 ≠ y.1 ∨ P = P' ∧ x ≠ y) : U P x ⊓ U P' y = 0 := smul_inf_smul (by positivity) (by positivity) <|
    C.cut_inf (S.nonneg _ _) (S.nonneg _ _) ((ne_or_eq x.1 y.1).imp (S.inf P P') fun e => disjoint_left.2 fun v a b => by
      obtain ⟨rfl, n⟩ := h.neg_resolve_left e
      exact n (Prod.ext e (a.2.symm.trans (e ▸ b.2))))
  have pair P : Pairwise fun x y => U P x ⊓ U P y = 0 := fun _ _ n => d (.inr ⟨rfl, n⟩)
  let J P (h : 0 < mean S P (G P) 1) : Window L' b.offsets := .finite (S.s P ×ˢ t P) (σ := Prod.snd) (p P) (pair P)
    (fun x m => sub P (Finset.mem_product.1 m).2) <| by
      simp only [U, map_smul, smul_eq_mul, ← Finset.mul_sum, abs_of_pos h, inv_mul_eq_one₀ h.ne']
      simp [Finset.sum_product, C.divisorDegree_cut (S.nonneg _ _) (e ..), sum P _ fun _ => integrable_order _, mean]
  obtain ⟨P₀, pos⟩ := eventually_atTop.1 pos
  obtain ⟨R, far⟩ := S.disjoint
  refine ⟨fun P => if h : P₀ ≤ P then J P (pos P h) else J P₀ (pos _ le_rfl), ⟨max R 0, (eventually_ge_atTop P₀).mono fun P l P' h => ?_⟩, fun ε q z η l => ?_⟩
  · rw [dite_eq_left l, dite_eq_left (by grind)]
    simp only [J, Window.finite_univ]
    rw [sum_inf_sum (p P) (p P') fun x m y n => d (.inl ((far P P' (by grind)).forall_ne_finset (Finset.mem_product.1 m).1 (Finset.mem_product.1 n).1)),
      map_zero]
  filter_upwards [cross ε q z η l, eventually_ge_atTop P₀] with P h l
  have c := (mul_pos (b.depth_pos q) (Z.exp_pos z)).le
  rw [dite_eq_left l]
  refine Window.finite_crosses _ _ _ _ _ c (le_trans ?_ h)
  rw [cost, mean.eq_1 S P (G P) fun a v => miss .., Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← sum P a (g := fun τ v => order _ v * miss S _ z P a τ v) fun τ => integrable_locDist _ _ (integrable_order _) ((measurable_order _).const_mul _),
    Finset.mul_sum]
  simp only [U, smul_smul, abs_of_pos (pos P l)]
  exact Finset.sum_le_sum fun τ _ => C.lenDist_le (S.nonneg P a) (e P a τ) (div_nonneg c (pos P l).le) (f.bdl _) (f.bdl _)

end GaussianFoundations.Parts
