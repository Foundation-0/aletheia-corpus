module

public import AbcConjecture.Foundations.JetTheory.FrameCones.Defs
import AbcConjecture.Foundations.JetTheory.FrameCones.Domination
import AbcConjecture.Foundations.JetTheory.FrameCones.Fiber

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard FrameCones
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

theorem unif_fr (g : FinitaryGLZModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Unif fun ω α => fE (fr g (i α)) ω := unif_frm ιE g i
theorem frBlk_is (g : FinitaryGLZModPow p j) (l : ℕ) : (frBlk ιE g l).GeneratesBlock (fE (fr g l)) := is_frm ιE g l
theorem uniform_of_reduceVecModP_ne_zero {a : AA p j} (h : reduceVecModP a ≠ 0) : Unif (fE a) :=
  (unif_pi_iff.1 (unif_forms ιE (fun _ : Unit => a) (linearIndependent_unique_iff.2 h))).1 ()

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
include h hG
theorem VB_eq_of_span_frame_eq (g g' : FinitaryGLZModPow p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (fr g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (fr g' '' s')) :
    FrameBlockSum G g s = FrameBlockSum G g' s' := V_frame (nice_of_good h hG) e
theorem eventually_act_Vd_eq (g : FinitaryGLZModPow p j) : ∀ᶠ d in atTop, (finitaryGLAction W j).fil g (StandardFrameSum G d) = StandardFrameSum G d ∧ StandardFrameSum G d = FrameBlockSum G g (Finset.range d) :=
  (FinitaryGLRing.eventually_in g).mono fun d hd => have range := V_range (ι := ιE) (nice_of_good h hG) hd
    ⟨(finitaryGLAction_fil g _).trans ((rho_V (nice_of_good h hG).isNormalPoint₂.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
private theorem inner_Vd_Theta_of_support_subset {d : ℕ} {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    ip (StandardFrameSum G d) (Theta W ιE g β) = (β.sum fun _ b => b) * (j * wd η) :=
  (congrArg (ip · _) (V_range (nice_of_good h hG) hg)).trans (inner_frame_V_Theta (nice_of_good h hG) hβ)
theorem eventually_inner_Vd_Theta (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, ip (StandardFrameSum G d) (Theta W ιE g β) = (β.sum fun _ b => b) * (j * wd η) :=
  (eventually_supp g β).mono fun _ hd => inner_Vd_Theta_of_support_subset h hG hd.1 hd.2
theorem inner_Vd_le_inner_Theta_of_prec {d : ℕ} {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : Prec d g β u) : ip (StandardFrameSum G d) u ≤ ip (StandardFrameSum G d) (Theta W ιE g β) :=
  (inner_frame_V_le_of_prec (nice_of_good h hG) hg hβ hu).trans_eq (inner_Vd_Theta_of_support_subset h hG hg hβ).symm
private theorem inner_Vd_Theta_sum {d : ℕ} {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    ip (StandardFrameSum G d) (Theta W ιE g (∑ v ∈ C, β v)) = ∑ v ∈ C, ip (StandardFrameSum G d) (Theta W ιE g (β v)) := by
  have kept : StandardFrameSum G d ∈ Kept W ιE g :=
    Set.mem_of_eq_of_mem (V_range (nice_of_good h hG) hg) (V_kept (nice_of_good h hG).isNormalPoint₂.eqv)
  rw [(level_theta_sum ιE g C β).ip_eq _ kept]
  exact Finset.sum_congr rfl fun v _ => ((level_theta ιE g (β v)).ip_eq _ kept).symm
theorem prec_box {d : ℕ} {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : Prec d g β u) (hu' : Prec d g β' u')
    (e : ip (StandardFrameSum G d) u = ip (StandardFrameSum G d) (Theta W ιE g β)) (e' : ip (StandardFrameSum G d) u' = ip (StandardFrameSum G d) (Theta W ιE g β')) :
    Prec d g (β + β') (u ⊞₂ u') ∧ ip (StandardFrameSum G d) (u ⊞₂ u') = ip (StandardFrameSum G d) (Theta W ιE g (β + β')) ∧
      ip (StandardFrameSum G d) (u ⊞₂ u') = ip (StandardFrameSum G d) u + ip (StandardFrameSum G d) u' := by
  have supp : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := inner_Vd_le_inner_Theta_of_prec h hG hg supp (FrameCones.prec_box hu hu')
  have lower := coneInner_box_superadditive (StandardFrameSum G d) u u'
  have add : ip (StandardFrameSum G d) (Theta W ιE g (β + β')) = ip (StandardFrameSum G d) u + ip (StandardFrameSum G d) u' := by
    rw [e, e', inner_Vd_Theta_of_support_subset h hG hg supp, inner_Vd_Theta_of_support_subset h hG hg hβ, inner_Vd_Theta_of_support_subset h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨FrameCones.prec_box hu hu', by linarith, by linarith⟩
theorem inFrameCone_theta (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) : InFrameCone G g β (Theta W ιE g β) :=
  (eventually_supp g β).mono fun _ hd => ⟨prec_theta hd.1 hd.2, rfl⟩
theorem inFrameCone_zero_of_offA (g : FinitaryGLZModPow p j) {y : W.M.F} (hy : LivesOffEvenAndOddNames p j y) : InFrameCone G g 0 y :=
  (FinitaryGLRing.eventually_in g).mono fun d hd => ⟨prec_zero_of_livesOffEvenAndOddNames hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := nice_of_good h hG
    rw [theta_zero, coneInner_zero_right]
    exact inner_eq_zero_of_inN_of_livesOn (disjoint_initialNames (fun l => off _) d).symm (frameSum_inInvariantPolarCone nice.isNormalPoint₂)
      ((V_range nice hd).symm ▸ V_livesOn nice.isNormalPoint₂.eqv hd) on⟩
theorem inFrameCone_single (g : FinitaryGLZModPow p j) (i : ℕ) {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : ShiftLe x fun E => ϱ • FZ W E)
    (hip : ∀ L, Unif L → ip (x L) (G.up (j + 1) L) = ϱ * (j * wd η)) :
    InFrameCone G g (Finsupp.single i ϱ) (x (fE (fr g i))) := by
  filter_upwards [eventually_supp g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨prec_pt hd.1 hi hx hle, ?_⟩
  have nice := nice_of_good h hG
  rw [inner_Vd_Theta_of_support_subset h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (unif_frm_one ιE g i), coneInner_comm (x _),
    ← inner_frame_V_of_fix nice.isNormalPoint₂ (Finset.mem_range.2 hi) (hx.fix (unif_frm_one ιE g i)), ← V_range nice hd.1]
  rfl
theorem InFrameCone.box {g : FinitaryGLZModPow p j} {β β'} {u u' : W.M.F} (hu : InFrameCone G g β u) (hu' : InFrameCone G g β' u') :
    InFrameCone G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_supp g β, eventually_supp g β'] with d a a' b b'
  exact (prec_box h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
theorem InFrameCone.smul {g : FinitaryGLZModPow p j} {β} {u : W.M.F} (hu : InFrameCone G g β u) (c : ℝ≥0) : InFrameCone G g ((c : ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨prec_smul hd.1 c, by rw [theta_smul, coneInner_smul_right, coneInner_smul_right, hd.2]⟩
theorem InFrameCone.bar_mem {g : FinitaryGLZModPow p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, InFrameCone G g β (u i)) (N : ℕ) : InFrameCone G g β (bar u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N + 1))).2 fun i _ => hu i, eventually_supp g β] with d a b
  have prec := prec_bar (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (inner_Vd_le_inner_Theta_of_prec h hG b.1 b.2 prec) ?_⟩
  have lower := (bar_spec u N).1 (StandardFrameSum G d)
  rw [Finset.sum_congr rfl fun i hi => (coneInner_comm _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (coneInner_comm _ _)
theorem InFrameCone.fib {g : FinitaryGLZModPow p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, InFrameCone G g (β v) (z v)) (s) :
    InFrameCone G g (∑ v ∈ C, β v) (hR p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, eventually_supp g (∑ v ∈ C, β v)] with d a b
  have prec := prec_fib (fun v hv => (a v hv).1) s
  refine ⟨prec, le_antisymm (inner_Vd_le_inner_Theta_of_prec h hG b.1 b.2 prec) ?_⟩
  rw [inner_Vd_Theta_sum h hG b.1, ← Finset.sum_congr rfl fun v hv => (a v hv).2]
  exact hR_pos _
theorem InFrameCone.move {g : FinitaryGLZModPow p j} {β} {u : W.M.F} (hu : InFrameCone G g β u) (g' : FinitaryGLZModPow p j) :
    InFrameCone G (g' * g) β (rho _ ιE g' • u) := by
  filter_upwards [hu, eventually_supp g β, FinitaryGLRing.eventually_in g', eventually_act_Vd_eq h hG g'] with d a b hg' fix
  refine ⟨prec_move b.1 b.2 hg' a.1, ?_⟩
  rw [← rho_theta, ← fix.1, finitaryGLAction_fil, inner_smul_invariant, inner_smul_invariant, a.2]
theorem InFrameCone.congr {g g' : FinitaryGLZModPow p j} {β β'} {u : W.M.F} (hu : InFrameCone G g β u) (e : Theta W ιE g β = Theta W ιE g' β') :
    InFrameCone G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((eventually_supp g β).and (eventually_supp g' β')).exists
  obtain ⟨τ, flip⟩ := exists_flip_theta W j d
  have e' : Theta W ιO g β = Theta W ιO g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [InFrameCone, Prec, e, e'] using hu
theorem theta_span (g g' : FinitaryGLZModPow p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (fr g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (fr g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : Theta W ιE g β = Theta W ιE g' β' := by
  have ones : ∀ {s : Finset ℕ} {β : ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0) →
      β = (ϱ : ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', theta_smul, theta_smul, theta_sum_single_one_eq_varFiltration, theta_sum_single_one_eq_varFiltration]
  refine congrArg _ (varFiltration_congr (fun _ _ same => funext fun i => funOf_form ?_ _ _ same)
    fun _ _ same => funext fun i => funOf_form ?_ _ _ same)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
theorem cone_frameConeClosure (g : FinitaryGLZModPow p j) : IsCone (FrameConeClosure G g) ∧ IsClosed (FrameConeClosure G g) :=
  ⟨IsCone.closure ⟨⟨0, theta_zero (W := W) ▸ inFrameCone_theta h hG g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul h hG c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T : GrTower (finitaryGLAction W j) (StandardFrameSum G))
theorem gr_frameConeClosure {g : FinitaryGLZModPow p j} {u u' : W.M.F} (hu : u ∈ FrameConeClosure G g) (hu' : u' ∈ FrameConeClosure G g) :
    dist (T.gr.fil u) (T.gr.fil u') = dist u u' ∧ T.gr.fil (u ⊞₂ u') = T.gr.fil u ⊞₂ T.gr.fil u' ∧
      ip (T.gr.fil u) (T.gr.fil u') = ip u u' := by
  have norm : ∀ x, nrm (T.gr.fil x) = nrm x := fun x => (Fil.inner_le_mapVal _ _ _ x x).2
  have lip : LipschitzWith 1 T.gr.fil := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have : ip x y ≤ ip (T.gr.fil x) (T.gr.fil y) := (Fil.inner_le_mapVal _ _ _ x y).1
      rw [dist_sq_eq, dist_sq_eq, norm, norm]
      linarith)
  have cont := lip.continuous
  have iso : dist (T.gr.fil u) (T.gr.fil u') = dist u u' := by
    have closed : IsClosed {q : W.M.F × W.M.F | dist (T.gr.fil q.1) (T.gr.fil q.2) = dist q.1 q.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closed.closure_subset_iff.2 ?_ (closure_prod_eq.ge (Set.mk_mem_prod hu hu'))
    rintro ⟨x, x'⟩ ⟨⟨β, hx⟩, β', hx'⟩
    refine (T.gr_iso ?_).1
    filter_upwards [hx, hx', eventually_supp g β, eventually_supp g β'] with d a a' b b'
    exact (prec_box h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, map_box lip T.gr_smul iso, by rw [ip, ip, norm, norm, iso]⟩
theorem gr_bar {g : FinitaryGLZModPow p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ FrameConeClosure G g) (N : ℕ) :
    T.gr.fil (bar u N) = bar (fun i => T.gr.fil (u i)) N :=
  map_bar_on ((cone_frameConeClosure h hG g).1.cconv isClosed_closure) (fun _ hx _ hy => (gr_frameConeClosure h hG T hx hy).1) hu N
theorem gr_curveFiber {g : FinitaryGLZModPow p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, InFrameCone G g (β v) (z v)) (s) :
    T.gr.fil (hR p C z s) = hR p C (fun v => T.gr.fil (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [InFrameCone.fib h hG C hz s, (eventually_all_finset C).2 hz, FinitaryGLRing.eventually_in g] with d a b hg
  rw [a.2, inner_Vd_Theta_sum h hG hg, Finset.sum_congr rfl fun v hv => (b v hv).2]

end AbcFoundations.JetTheory
