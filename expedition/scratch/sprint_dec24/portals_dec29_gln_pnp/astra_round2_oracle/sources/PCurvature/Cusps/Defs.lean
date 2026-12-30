import PCurvature.DifferentialEquations.Charts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace PCurvatureTheory.Cusp
open Complex Filter Topology Metric Bornology
open scoped Real
variable {P : Finset ℂ} {c d : Option P} {z w u : ℂ} {r r' : ℝ}

def coord : Option P → ℂ → ℂ
  | none, z => z⁻¹
  | some s, z => z - s

def point : Option P → ℂ → ℂ
  | none, w => w⁻¹
  | some s, w => s + w

def cover (c : Option P) (u : ℂ) : ℂ := point c (exp u)

def filter : Option P → Filter ℂ
  | none => cobounded ℂ
  | some s => 𝓝[≠] (s : ℂ)

def disc (c : Option P) (r : ℝ) : Set ℂ := {z | coord c z ≠ 0 ∧ ‖coord c z‖ < r}

def core (P : Finset ℂ) (r : ℝ) : Set ℂ := {z | z ∉ P ∧ ∀ c : Option P, z ∉ disc c r}

theorem exists_radius (P : Finset ℂ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ s : P, 2 * (‖(s : ℂ)‖ + 1) < r⁻¹ ∧ ∀ t : P, s ≠ t → r < ‖(s - t : ℂ)‖ / 2 := by
  have lt {a : ℝ} (h : 0 < a) : ∀ᶠ r in 𝓝[>] 0, r < a := (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and <| (lt one_pos).and <| eventually_all.2 fun s : P =>
    (tendsto_inv_nhdsGT_zero.eventually_gt_atTop _).and <| eventually_all.2 fun t : P => eventually_imp_distrib_left.2 fun h : s ≠ t =>
      lt (a := ‖(s - t : ℂ)‖ / 2) (by simpa [sub_eq_zero] using h)).exists

def radius (P : Finset ℂ) : ℝ := (exists_radius P).choose

def half (P : Finset ℂ) : Set ℂ := {u | u.re < Real.log (radius P)}

theorem radius_pos (P : Finset ℂ) : 0 < radius P := (exists_radius P).choose_spec.1
theorem radius_lt_one (P : Finset ℂ) : radius P < 1 := (exists_radius P).choose_spec.2.1
theorem lt_inv_radius (s : P) : 2 * (‖(s : ℂ)‖ + 1) < (radius P)⁻¹ := ((exists_radius P).choose_spec.2.2 s).1
theorem radius_lt {s t : P} (h : s ≠ t) : radius P < ‖(s - t : ℂ)‖ / 2 := ((exists_radius P).choose_spec.2.2 s).2 t h

@[simp] theorem coord_point (c : Option P) (w) : coord c (point c w) = w := by cases c <;> simp [coord, point]
@[simp] theorem point_coord (c : Option P) (z) : point c (coord c z) = z := by cases c <;> simp [coord, point]
@[simp] theorem coord_cover (c : Option P) (u) : coord c (cover c u) = exp u := coord_point ..
theorem cover_none (u) : cover (none : Option P) u = exp (-u) := (exp_neg u).symm
theorem cover_some (s : P) (u) : cover (some s) u = s + exp u := rfl
@[simp] theorem cover_add (c : Option P) (u) : cover c (u + 2 * π * I) = cover c u := congrArg (point c) (exp_periodic u)
theorem cover_log (h : coord c z ≠ 0) : cover c (log (coord c z)) = z := by rw [cover, exp_log h, point_coord]

theorem differentiableAt_coord (h : coord c z ≠ 0) : DifferentiableAt ℂ (coord c) z := by
  cases c
  exacts [differentiableAt_inv (by simpa [coord] using h), differentiableAt_id.sub_const _]

theorem differentiableAt_point (c : Option P) (h : w ≠ 0) : DifferentiableAt ℂ (point c) w := by
  cases c
  exacts [differentiableAt_inv h, differentiableAt_id.const_add _]

@[fun_prop] theorem differentiable_cover (c : Option P) : Differentiable ℂ (cover c) :=
  fun u => (differentiableAt_point c (exp_ne_zero u)).comp u differentiableAt_exp

@[fun_prop] theorem continuous_cover (c : Option P) : Continuous (cover c) := (differentiable_cover c).continuous

theorem apply_log_exp {X : Type*} {f : ℂ → X} (h : f.Periodic (2 * π * I)) (u) : f (log (exp u)) = f u := by
  obtain ⟨n, e⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero u))
  rw [e, h.int_mul n]

theorem exists_log (h : coord c z ≠ 0) : ∃ l : ℂ → ℂ, DifferentiableAt ℂ l z ∧ Tendsto l (𝓝 z) (𝓝 (log (coord c z))) ∧ ∀ᶠ w in 𝓝 z, coord c w = exp (l w) := by
  have d := (((differentiableAt_coord h).div_const (coord c z)).clog (by simp [h])).add_const (log (coord c z))
  exact ⟨_, d, by simpa [h] using d.continuousAt.tendsto,
    ((differentiableAt_coord h).continuousAt.eventually_ne h).mono fun w n => by simp [exp_add, exp_log, h, n]⟩

theorem tendsto_coord (c : Option P) : Tendsto (coord c) (filter c) (𝓝[≠] 0) := by
  obtain _ | s := c
  · exact tendsto_inv₀_cobounded'
  · exact ((continuous_sub_right (s : ℂ)).tendsto' _ _ (sub_self _)).inf (by simp [sub_eq_zero])

theorem tendsto_point (c : Option P) : Tendsto (point c) (𝓝[≠] 0) (filter c) := by
  obtain _ | s := c
  · exact tendsto_inv₀_nhdsNE_zero
  · exact ((continuous_const_add (s : ℂ)).tendsto' _ _ (add_zero _)).inf (by simp)

theorem filter_eq_comap (c : Option P) : filter c = comap (coord c) (𝓝[≠] 0) :=
  (comap_eq_of_inverse (point c) (funext (point_coord c)) (tendsto_coord c) (tendsto_point c)).symm

theorem filter_eq_map (c : Option P) : filter c = map (point c) (𝓝[≠] 0) :=
  (map_eq_of_inverse (φ := point c) (coord c) (funext (point_coord c)) (tendsto_point c) (tendsto_coord c)).symm

instance (c : Option P) : (filter c).NeBot := (tendsto_point c).neBot

theorem basis (c : Option P) : (filter c).HasBasis (0 < ·) (disc c) := by
  rw [filter_eq_comap]
  exact ((nhdsWithin_hasBasis nhds_basis_ball _).comap _).congr (fun _ => .rfl) fun r _ => by ext; simp [disc, and_comm]

theorem disc_mem (c : Option P) (h : 0 < r) : disc c r ∈ filter c := (basis c).mem_of_mem h
theorem disc_mono (h : r ≤ r') : disc c r ⊆ disc c r' := fun _ m => ⟨m.1, m.2.trans_le h⟩

theorem isOpen_disc (c : Option P) (r) : IsOpen (disc c r) := isOpen_iff_mem_nhds.2 fun _ h =>
  have := (differentiableAt_coord h.1).continuousAt
  (this.eventually_ne h.1).and (this.norm.eventually_lt_const h.2)

theorem mem_disc_none (h : 0 < r) : z ∈ disc (none : Option P) r ↔ r⁻¹ < ‖z‖ := by
  obtain rfl | ne := eq_or_ne z 0
  · simp [disc, coord, h.le]
  · simp [disc, coord, ne, inv_lt_comm₀ h (norm_pos_iff.2 ne)]

theorem mem_disc_some {s : P} : z ∈ disc (some s) r ↔ z ≠ s ∧ ‖z - s‖ < r := by simp [disc, coord, sub_eq_zero]

theorem mem_core (h : 0 < r) : z ∈ core P r ↔ ‖z‖ ≤ r⁻¹ ∧ ∀ s : P, r ≤ ‖z - s‖ := by
  refine ⟨fun m => ⟨not_lt.1 ((mem_disc_none h).not.1 (m.2 _)), fun s => not_lt.1 fun l => m.2 (some s) (mem_disc_some.2 ⟨fun e => m.1 (e ▸ s.2), l⟩)⟩,
    fun m => ⟨fun e => h.not_ge (by simpa using m.2 ⟨z, e⟩), ?_⟩⟩
  rintro (_ | s) l
  exacts [((mem_disc_none h).1 l).not_ge m.1, l.2.not_ge (m.2 s)]

theorem isCompact_core (P : Finset ℂ) (h : 0 < r) : IsCompact (core P r) := by
  rw [show core P r = closedBall 0 r⁻¹ ∩ ⋂ s : P, (ball (s : ℂ) r)ᶜ by ext; simp [mem_core h, dist_eq_norm]]
  exact (isCompact_closedBall ..).inter_right (isClosed_iInter fun _ => isOpen_ball.isClosed_compl)

theorem disjoint_core (P : Finset ℂ) (r) : Disjoint (core P r) P := Set.disjoint_left.2 fun _ h => h.1

theorem mem_core_or (h : z ∉ P) (r) : z ∈ core P r ∨ ∃ c : Option P, z ∈ disc c r :=
  or_iff_not_imp_right.2 fun n => ⟨h, not_exists.1 n⟩

theorem exists_compact {p : ℂ → Prop} (h : ∀ c : Option P, ∀ᶠ z in filter c, p z) :
    ∃ K : Set ℂ, IsCompact K ∧ Disjoint K P ∧ ∀ z ∉ P, z ∉ K → p z := by
  have (c : Option P) : ∀ᶠ r in 𝓝 0, ∀ z ∈ disc c r, p z := by
    obtain ⟨r, hr, h⟩ := (basis c).eventually_iff.1 (h c)
    exact (eventually_le_nhds hr).mono fun _ l _ m => h (disc_mono l m)
  obtain ⟨r, hr, h⟩ := (eventually_all.2 this).exists_gt
  exact ⟨_, isCompact_core P hr, disjoint_core P r, fun z hz o => ((mem_core_or hz r).resolve_left o).elim (h · z)⟩

theorem radius_le (h : z ∈ disc c (radius P)) {s : P} (ne : c ≠ some s) : radius P ≤ ‖z - s‖ := by
  obtain _ | t := c
  · linarith [(mem_disc_none (radius_pos P)).1 h, lt_inv_radius s, radius_lt_one P, norm_sub_norm_le z s, norm_nonneg (s : ℂ)]
  · linarith [(mem_disc_some.1 h).2, radius_lt (s := t) (t := s) (by simpa using ne), norm_sub_le_norm_sub_add_norm_sub (t : ℂ) z s, norm_sub_rev z t]

theorem notMem_of_disc (h : z ∈ disc c (radius P)) : z ∉ P := fun m => by
  obtain rfl | ne := eq_or_ne c (some ⟨z, m⟩)
  exacts [h.1 (sub_self z), (radius_pos P).not_ge (by simpa using radius_le h ne)]

theorem eq_of_disc (h : z ∈ disc c (radius P)) (h' : z ∈ disc d (radius P)) : c = d := by
  by_contra ne
  obtain _ | s := d
  · obtain _ | s := c
    exacts [ne rfl, h.2.not_ge (radius_le h' (Ne.symm ne))]
  · exact h'.2.not_ge (radius_le h ne)

theorem isOpen_half (P : Finset ℂ) : IsOpen (half P) := isOpen_lt continuous_re continuous_const
theorem convex_half (P : Finset ℂ) : Convex ℝ (half P) := convex_halfSpace_re_lt _
@[simp] theorem add_mem_half : u + 2 * π * I ∈ half P ↔ u ∈ half P := by simp [half]
theorem re_neg (h : u ∈ half P) : u.re < 0 := lt_trans h (Real.log_neg (radius_pos P) (radius_lt_one P))

theorem cover_mem_disc : cover c u ∈ disc c (radius P) ↔ u ∈ half P := by
  simp [disc, half, norm_exp, Real.lt_log_iff_exp_lt (radius_pos P)]

theorem cover_notMem (c : Option P) (h : u ∈ half P) : cover c u ∉ P := notMem_of_disc (cover_mem_disc.2 h)
theorem log_mem_half (h : z ∈ disc c (radius P)) : log (coord c z) ∈ half P := (cover_mem_disc (c := c)).1 (by rwa [cover_log h.1])

theorem inv_coord_le_pole (c : Option P) (z) : ‖coord c z‖⁻¹ ≤ pole P z := by
  obtain _ | s := c
  · simpa [coord] using (norm_le_far z).trans (far_le_pole P z)
  · rw [pole, ← P.mul_prod_erase _ s.2, mul_left_comm]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) (one_le_pole (P.erase s) z))

theorem exists_pole_le (P : Finset ℂ) : ∃ C > 0, ∀ c : Option P, ∀ z ∈ disc c (radius P), pole P z ≤ C * ‖coord c z‖⁻¹ := by
  have hr := radius_pos P
  set A := 3 + (radius P)⁻¹
  have hi := inv_pos.2 hr
  refine ⟨A * A ^ P.card, by positivity, fun c z h => ?_⟩
  have one : 1 ≤ ‖coord c z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 h.1)).2 (h.2.trans (radius_lt_one P)).le
  let f (d : Option P) : ℝ := d.elim (far z) fun s => 1 + ‖z - s‖⁻¹
  calc _ = ∏ d, f d := by rw [Fintype.prod_option, pole, ← P.prod_coe_sort]; rfl
    _ ≤ ∏ d, A * if c = d then ‖coord c z‖⁻¹ else 1 := ?_
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq]; simp [pow_succ']
  refine Finset.prod_le_prod₀ (by rintro (_ | s) - <;> simp only [f, Option.elim, far] <;> positivity) ?_
  rintro (_ | s) - <;> simp only [f, A, Option.elim, far] <;> split_ifs with e
  · simp only [e, coord, norm_inv, inv_inv] at one ⊢
    nlinarith
  · obtain ⟨s, rfl⟩ := Option.ne_none_iff_exists'.1 e
    linarith [(mem_disc_some.1 h).2, lt_inv_radius s, radius_lt_one P, norm_sub_norm_le z s, norm_nonneg (s : ℂ)]
  · simp only [e, coord] at one ⊢
    nlinarith
  · linarith [inv_anti₀ hr (radius_le h e)]

end PCurvatureTheory.Cusp
