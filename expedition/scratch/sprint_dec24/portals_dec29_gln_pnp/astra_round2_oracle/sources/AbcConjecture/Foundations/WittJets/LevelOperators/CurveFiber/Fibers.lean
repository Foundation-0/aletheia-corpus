module

public import AbcConjecture.Foundations.WittJets.LevelOperators.CurveFiber.Sections
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.IntegerLabels
import AbcConjecture.Foundations.HarderNarasimhan.EnumeratedFibers.Nodes
import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace AbcFoundations.WittJets.CurveFiber
open HarderNarasimhan FiniteLengthSystem HCone AbcFoundations.JetTheory AbcFoundations.JetTheory.TripodContact

section Limits
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem le_step_of_tendsto {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, ValLat.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => ValLat.le_of_rel ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (ValLat.rel_triangle _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (Fil.rel_step_le (x n) x₀ a hr)

theorem tendsto_intPart {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (intPart R z) z) atTop (𝓝 0) := by
  refine (Fil.tendsto_dist_clip z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine Fil.ext (funext fun a => ?_)
  rw [(intLab_intPart R z).1 a, intPart_step, Fil.step_clip_eq_ite, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendsto_rank_one_sub_proj (G : IntGrading M) :
    Tendsto (fun R : ℕ => FiniteLengthSystem.rk (1 - G.pr (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendsto_rk_one_sub.comp lim).congr fun R => ?_
  refine congrArg (fun e => FiniteLengthSystem.rk (1 - e)) (G.ext_right fun i => ?_)
  rw [sum_π_mul, G.proj_mul_piece]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem rel_le_rk {u e : M.toPP.defEnd} {P B : M.Sub Unit} (h : ∀ v ∈ el P, e.1 v = v → u.1 v ∈ el B) :
    ValLat.rel (P.mapEnd u : M.Sub Unit) B ≤ FiniteLengthSystem.rk (1 - e) := by
  have le : (P ⊓ PP.Sub.comapEnd (1 - e) ⊥).mapEnd u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (PP.Sub.mem_bot.1 hx.2) ()
    exact elements_le_elements le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := rel_mapEnd_le u inf_le_left le
  rw [length_bot₂, length_eq_mapEnd_add_inf_ker (1 - e) P] at this
  linarith [length_mono₂ (mapEnd_le_im (1 - e) P), length_im_eq_rank (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}

@[simp] theorem labelsAtZeroOneInfty_zero (a b c : M.F) : labelsAtZeroOneInfty a b c ((0 : Kb p) : OnePoint (Kb p)) = a := by simp [labelsAtZeroOneInfty]
@[simp] theorem labelsAtZeroOneInfty_one (a b c : M.F) : labelsAtZeroOneInfty a b c ((1 : Kb p) : OnePoint (Kb p)) = b := by simp [labelsAtZeroOneInfty]
@[simp] theorem labelsAtZeroOneInfty_infty (a b c : M.F) : labelsAtZeroOneInfty a b c OnePoint.infty = c := by simp [labelsAtZeroOneInfty]

theorem mem_nodes3 {v : OnePoint (Kb p)} :
    v ∈ nodes3 p ↔ v = (0 : Kb p) ∨ v = (1 : Kb p) ∨ v = OnePoint.infty := by simp [nodes3]

theorem sum_nodes3 (f : OnePoint (Kb p) → ℝ) :
    ∑ v ∈ nodes3 p, f v = f (0 : Kb p) + f (1 : Kb p) + f OnePoint.infty := by
  classical
  rw [nodes3, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem curve_labelsAtZeroOneInfty_eq_data_fib (T : TripodIntegerLabels M) (t : Kb p) :
    hInf p (nodes3 p) (labelsAtZeroOneInfty T.x₀ T.x₁ T.x') t = T.data.hn.fib (t, 1) := by
  refine hInf_eq_fib p _ _ _ T.data ![(0 : Kb p), OnePoint.infty, (1 : Kb p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [mem_nodes3]
    tauto
  · fin_cases v <;> simp [Data.lin, TripodIntegerLabels.data, TripodIntegerLabels.nodes, pt]
  · fin_cases v <;> simp [TripodIntegerLabels.data]

theorem dist_hInf_le (a b c a' b' c' : M.F) (s : OnePoint (Kb p)) :
    dist (hInf p (nodes3 p) (labelsAtZeroOneInfty a b c) s) (hInf p (nodes3 p) (labelsAtZeroOneInfty a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [sum_nodes3] using hInf_lip p (nodes3 p) (labelsAtZeroOneInfty a b c) (labelsAtZeroOneInfty a' b' c') s

theorem hInf_step_le {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (Kb p)) (r : ℝ) :
    (hInf p (nodes3 p) (labelsAtZeroOneInfty a b c) s).step r ≤ (hInf p (nodes3 p) (labelsAtZeroOneInfty a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (Kb p) → ℝ := fun v => if v = (0 : Kb p) then α else if v = (1 : Kb p) then β else γ
  have sum : ∑ v ∈ nodes3 p, k v = α + β + γ := by simp [sum_nodes3, k]
  rw [← Fil.addConst_step, ← sum, ← hInf_addConst]
  refine hInf_mono p _ _ _ s (fun v hv => ?_) r
  rcases mem_nodes3.1 hv with rfl | rfl | rfl <;> simpa [k]

theorem fiber_smul_pow_frobenius (a b c : M.F) (e : ℕ) (t : Kb p) :
    hInf p (nodes3 p) (labelsAtZeroOneInfty ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • hInf p (nodes3 p) (labelsAtZeroOneInfty a b c) (t ^ p ^ e : Kb p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (rat p) = nodes3 p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, rat_zero, rat_one, rat_infty, nodes3]
  have h := hInf_smul p (labelsAtZeroOneInfty a b c) ((Lev.frob (Kb p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [root, Lev.root_up, nodes, EnumeratedFibers.up_coe] at h
  rw [← h]
  refine hInf_congr p _ _ _ _ fun v hv => ?_
  rcases mem_nodes3.1 hv with rfl | rfl | rfl <;> simp

variable (G : IntGrading M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_fib (t : Kb p) :
    Tendsto (fun R => (lab G b R).data.hn.fib (t, 1)) atTop (𝓝 (hInf p (nodes3 p) (labelsAtZeroOneInfty (lv G) b (lv' G)) t)) := by
  have lim := ((tendsto_intPart (z := lv G) fun a => by rw [level_step₂, level_step₂, Int.ceil_intCast]).add
    (tendsto_intPart int)).add (tendsto_intPart (z := lv' G) fun a => by rw [lv'_step, lv'_step, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← curve_labelsAtZeroOneInfty_eq_data_fib]
  exact dist_hInf_le ..

theorem fiber_eq_aut_smul (low : ∀ n, Lowers (fun l : ℤ => b.step l) n (G.fn (binomFn (Kb p) (-1) (-1) n))) {t : Kb p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toPP.defEndˣ} (hu : u.1 = G.fn fun H => t⁻¹ ^ H) :
    hInf p (nodes3 p) (labelsAtZeroOneInfty (lv G) b (lv' G)) t = autFiltration u b := by
  have int_le : ∀ l : ℤ, (b.step l).mapEnd u.1 ≤ (hInf p (nodes3 p) (labelsAtZeroOneInfty (lv G) b (lv' G)) t).step l := fun l => by
    refine le_step_of_tendsto (tendsto_fib G int t) (tendsto_rank_one_sub_proj G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact rel_le_rk fun v hb hv => hu ▸ fn_mem_fib G low hv hR hb h₀ h₁
  refine (Fil.eq_of_step_le_of_mean (fun a => ?_) (le_of_eq ?_)).symm
  · rw [autFiltration_step, int]
    exact (int_le _).trans (Fil.anti _ (Int.le_ceil a))
  · rw [hInf_mean, sum_nodes3, labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_one, labelsAtZeroOneInfty_infty, add_right_comm, mean_level_add_eq_zero, zero_add]
    rw [autFiltration, FiniteLengthSystem.mapFiltration₂, Fil.mean_mapVal]

end AbcFoundations.WittJets.CurveFiber
