import PCurvature.Hull.Boxes.Defs

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Real Nat

variable {F : Type} [Field F] [NumberField F] {α : Type} {l : Filter ℕ} {b t : ℝ} {n M : ℕ → ℕ}

theorem exists_line (hb : 0 < b) : ∃ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N / N : ℝ)) atTop (𝓝 b) ∧ ∀ K > 0, ∀ᶠ N in atTop, K ∣ M N := by
  let j N := Nat.findGreatest (fun j => j * j ! ≤ N) N
  have hj : Tendsto j atTop atTop := tendsto_atTop.2 fun K => by
    filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (K * K !)] with N h1 h2 using le_findGreatest h1 h2
  refine ⟨fun N => (j N)! * ⌈b * N / (j N)!⌉₊, ?_, fun K hK => (hj.eventually_ge_atTop K).mono fun N h => (dvd_factorial hK h).mul_right _⟩
  refine tendsto_const_nhds.squeeze' (h := fun N => b + (j N : ℝ)⁻¹)
    (by simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hj).inv_tendsto_atTop.const_add b) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [le_div_iff₀ (by positivity), cast_mul, ← div_le_iff₀' (by positivity)]
    exact le_ceil _
  · filter_upwards [eventually_gt_atTop 0, hj.eventually_gt_atTop 0] with N hN h0
    have h1 : j N * (j N)! ≤ N := findGreatest_spec (P := fun j => j * j ! ≤ N) N.zero_le (by simp)
    have h2 : ((j N)! : ℝ) ≤ (j N : ℝ)⁻¹ * N := (le_inv_mul_iff₀ (by positivity)).2 (mod_cast h1)
    rw [div_le_iff₀ (by positivity), cast_mul]
    grw [(ceil_lt_add_one (by positivity)).le]
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith

structure Runs (l : Filter ℕ) (b : ℝ) (n M : ℕ → ℕ) : Prop where
  pos : 0 < b
  top : Tendsto n l atTop
  scale : ∃ t > (0 : ℝ), Tendsto (fun N : ℕ => (n N / N : ℝ)) l (𝓝 t)
  ratio : Tendsto (fun N => (M N / n N : ℝ)) l (𝓝 b)
  dvd : ∀ K > 0, ∀ᶠ N in l, K ∣ M N

theorem exists_runs (hl : l ≤ atTop) (hb : 0 < b) (ht : 0 < t) : ∃ M, Runs l b (fun N => ⌊t * N⌋₊) M := by
  obtain ⟨M, h1, h2⟩ := exists_line hb
  have h := (tendsto_nat_floor_mul_atTop t ht).mono_left hl
  exact ⟨fun N => M ⌊t * N⌋₊, hb, h, ⟨t, ht, ((tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop).mono_left hl⟩,
    h1.comp h, fun K hK => h.eventually (h2 K hK)⟩

theorem exists_runs_one (hl : l ≤ atTop) (hb : 0 < b) : ∃ M, Runs l b (fun N => N) M := by simpa using exists_runs hl hb one_pos

theorem Runs.mul (h : Runs l b n M) {p : ℕ} (hp : 0 < p) : Runs l b (p * n ·) (p * M ·) := by
  obtain ⟨t, ht, h1⟩ := h.scale
  exact ⟨h.pos, h.top.const_mul_atTop' hp, ⟨p * t, by positivity, by simpa [mul_div_assoc] using h1.const_mul (p : ℝ)⟩,
    by simpa [mul_div_mul_left, hp.ne'] using h.ratio, fun K hK => (h.dvd K hK).mono fun _ h => h.mul_left _⟩

def Cut.limit (b : ℝ) : Cut → ℝ
  | share c => c
  | degree d => d / b
  | width w => w / b

theorem Runs.late (h : Runs l b n M) {k : ℕ → α → 𝓞 F} (hk : Slight l k) : Tendsto (fun N => ⟨n N, M N, k N⟩) l (late F α b) := by
  obtain ⟨t, ht, h1⟩ := h.scale
  refine tendsto_late.2 ⟨h.top, h.ratio, h.dvd, fun a ε hε => ?_⟩
  filter_upwards [hk a (ε * (t / 2)) (by positivity), h1.eventually_const_le (half_lt_self ht)] with N h2 h3
  grw [h2, mul_assoc, mul_le_of_le_div₀ (by positivity) (by positivity) h3]

theorem slight_const (hl : l ≤ atTop) (k : α → 𝓞 F) : Slight l fun _ => k := fun _ _ hε =>
  hl ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).eventually_ge_atTop _)

theorem Runs.fits (h : Runs l b n M) : Fits l (Cut.limit b) M fun N => Cut.eval (n N) (M N) := by
  obtain ⟨t, ht, h1⟩ := h.scale
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.top
  have h0 : ∀ᶠ N in l, (n N : ℝ) ≠ 0 := hn.eventually_ne_atTop 0
  have key {u : ℕ → ℝ} {d} (hu : Tendsto (fun N => u N / n N) l (𝓝 d)) : Tendsto (fun N => u N / M N) l (𝓝 (d / b)) :=
    (hu.div h.ratio h.pos.ne').congr' (h0.mono fun N h => div_div_div_cancel_right₀ h _ _)
  refine ⟨⟨b * t, mul_pos h.pos ht, (h.ratio.mul h1).congr' (h0.mono fun N h => div_mul_div_cancel₀ h)⟩, ?_⟩
  rintro (c | d | w)
  · exact (tendsto_nat_floor_mul_div_atTop c.2).comp ((h.ratio.pos_mul_atTop h.pos hn).congr' (h0.mono fun N h => div_mul_cancel₀ _ h))
  · exact key (by simpa [Cut.eval, add_div] using ((tendsto_nat_floor_mul_div_atTop d.2).comp hn).add hn.inv_tendsto_atTop)
  · exact key (tendsto_const_nhds.congr' (h0.mono fun N h => by simp [Cut.eval, h]))

theorem Runs.width (h : Runs l b n M) {w : ℕ} (hw : w < b) : ∀ᶠ N in l, w * n N ≤ M N :=
  (h.ratio.eventually_const_le hw).mono fun _ h => mod_cast mul_le_of_le_div₀ (by positivity) (by positivity) h

theorem exists_names {I J : Type} [Fintype I] [Fintype J] (A : I → J → F) : ∃ (num : I → J → 𝓞 F) (den : 𝓞 F),
    ∀ (τ : F ≃ₐ[ℚ] F) (N M), Stage.Names ⟨N, M, (τ • ·)⟩ num den fun i j => τ (A i j) := by
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) fun x : I × J => A x.1 x.2
  choose num h using h
  refine ⟨fun i j => num (i, j), d, fun τ N M => ⟨(smul_ne_zero_iff_ne τ).2 (nonZeroDivisors.coe_ne_zero d), fun i j => ?_⟩⟩
  exact (congrArg τ ((h (i, j)).trans (Algebra.smul_def _ _))).trans (map_mul τ _ _)

end PCurvatureTheory.Hull.Boxes
