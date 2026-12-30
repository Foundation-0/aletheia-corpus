module

public import AbcConjecture.Foundations.JetTheory.LiftCone.Main
public import AbcConjecture.Foundations.JetTheory.LiftCurves.TwoGradings
public import AbcConjecture.Foundations.JetTheory.LiftCurves.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LiftCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

theorem boxSum_pair {X : Type} [MetricSpace X] [HCone X] [Hadamard X] (u : ℕ → X) :
    finsetBoxSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [finsetBoxSum, e, box_comm]
abbrev βP (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem βP_apply (ϱ : ℝ≥0) (i : ℕ) : βP ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev dl (g : FinitaryGLZModPow p j) (s : OnePoint (ZMod p)) : Vec p := planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) s
abbrev framePairLabel (q y : UniformVariablePoint W (j + 1)) (g : FinitaryGLZModPow p j) : OnePoint (ZMod p) → W.M.F := lab q y (fE (fr g 0)) (fE (fr g 1))
theorem dl_frame_ne_zero (g : FinitaryGLZModPow p j) (s) : dl g s ≠ 0 := line_ne_zero (indep_fr g) s
theorem InFrameCone₂.mem_frameConeClosure_of_inFrameCone {g : FinitaryGLZModPow p j} {β} {u : W.M.F} (hu : InFrameCone G g β u) : u ∈ FrameConeClosure G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G)
abbrev V' (g : FinitaryGLZModPow p j) : O.T.N.F := O.G' (fr g 0) ⊞₂ O.G' (fr g 1)
abbrev Kept (g : FinitaryGLZModPow p j) : O.T.N.F → Prop := Both (O.G' (fr g 0)) (O.Gop g 0) (O.G' (fr g 1)) (O.Gop g 1)
include h hG
theorem eqv_G : Eqv (G.up (j + 1)) := (hG.read_up h j.le_succ).1.eqv
theorem two (g : FinitaryGLZModPow p j) : Two (O.G' (fr g 0)) (O.Gop g 0) (O.G' (fr g 1)) (O.Gop g 1) :=
  ⟨(O.opp_G h hG g 0).1, (O.opp_G h hG g 1).1,
    ((O.opp_G h hG g 0).1.keeps_iff _).1 ((O.opp_G h hG g 0).2 _ (off_fr (eqv_G h hG) g)).1⟩
theorem kept_F (g : FinitaryGLZModPow p j) {γ} (hγ : IsBoundedBorelProfile p γ) {d : Vec p} (hd : d ≠ 0) : Kept O g (O.Z.F γ d) :=
  ⟨((O.opp_G h hG g 0).1.keeps_iff _).1 (O.keeps_G h hG hγ g 0 hd).1,
    ((O.opp_G h hG g 1).1.keeps_iff _).1 (O.keeps_G h hG hγ g 1 hd).1⟩
theorem kept_off {y : W.M.F} (hy : LivesOffEvenAndOddNames p j y) : Kept O 1 (O.gr y) :=
  ⟨((O.opp_G h hG 1 0).1.keeps_iff _).1 ((O.opp_G h hG 1 0).2 _ (OffA.off hy 0)).1,
    ((O.opp_G h hG 1 1).1.keeps_iff _).1 ((O.opp_G h hG 1 1).2 _ (OffA.off hy 1)).1⟩
theorem lift_smul_G (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_G h hG).smul h hG ϱ
private theorem V'_eq (g : FinitaryGLZModPow p j) : V' O g = O.gr (FrameBlockSum G g {0, 1}) := by
  rw [FrameBlockSum, boxSum_pair]
  exact (gr_frameConeClosure h hG O.T (InFrameCone₂.mem_frameConeClosure_of_inFrameCone ((O.lift_G h hG).inU h hG g 0))
    (InFrameCone₂.mem_frameConeClosure_of_inFrameCone ((O.lift_G h hG).inU h hG g 1))).2.1.symm
theorem nrm_V' (g : FinitaryGLZModPow p j) : nrm (V' O g) ^ 2 = 2 * (j * wd η) := by
  have one : ∀ i, nrm (O.G' (fr g i)) ^ 2 = j * wd η := fun i => by
    have mem := InFrameCone₂.mem_frameConeClosure_of_inFrameCone ((O.lift_G h hG).inU h hG g i)
    rw [← coneInner_self, (gr_frameConeClosure h hG O.T mem mem).2.2, (O.lift_G h hG).innerGUp _ (unif_fr_one g i), NNReal.coe_one, one_mul]
  rw [nrm_box_sq, one, one, ((O.opp_G h hG g 0).2 _ (off_fr (eqv_G h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : UniformVariablePoint W (j + 1)}
theorem label_pair_inU_and_image (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : FinitaryGLZModPow p j) (s) : InFrameCone G g (βP ϱ) (framePairLabel q q' g s) ∧
    O.gr (framePairLabel q q' g s) = O.Z.F γ (dl g s) ⊞₂ O.Z.F γ' (dl g (other s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := exists_lineFrame g s
  have m := hq.inU h hG g' 0
  have m' := hq'.inU h hG g' 1
  have ind := indep_fr g'
  rw [framePairLabel, lab, ← f.line, ← f.coline]
  refine ⟨(m.box h hG m').congr h hG (theta_span h hG g' g _ _ f.span ϱ _ _ (βP_apply ϱ) (βP_apply ϱ)), ?_⟩
  rw [InvMember.gr, (gr_frameConeClosure h hG O.T (InFrameCone₂.mem_frameConeClosure_of_inFrameCone m) (InFrameCone₂.mem_frameConeClosure_of_inFrameCone m')).2.1]
  refine (congrArg₂ _ (hq.gr_at h hG (ind.ne_zero 0)) (hq'.gr_at h hG (ind.ne_zero 1))).trans ?_
  refine ((two O h hG g').box_box (kept_F O h hG g' hq.prof (ind.ne_zero 0))
    (kept_F O h hG g' hq'.prof (ind.ne_zero 1)) ϱ).trans ?_
  rw [V'_eq O h hG, ← VB_eq_of_span_frame_eq h hG g' g _ _ f.span, ← V'_eq O h hG, dl, dl, ← f.bar₀, ← f.bar₁]
  rfl
theorem gr_framePairLabel_smul_up (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (s) :
    InFrameCone G g (βP ϱ) (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.gr (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (dl g s) ⊞₂ ϱ • V' O g := by
  simpa only [F_zero _ (dl_frame_ne_zero g _), box_zero] using label_pair_inU_and_image h hG hq (lift_smul_G O h hG ϱ) g s
abbrev chi (O : InvMember D η l G) (γ : ℝ → ℝ≥0) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := hR p C fun v => O.Z.F γ (dl g v)
theorem kept_chi (hγ : IsBoundedBorelProfile p γ) (g : FinitaryGLZModPow p j) (C) (s) : Kept O g (chi O γ g C s) :=
  (two O h hG g).both_rationalNodeFiber (fun v _ => kept_F O h hG g hγ (dl_frame_ne_zero g v)) s
theorem gr_curve (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    hR p C (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g) s ∈ FrameConeClosure G g ∧
    O.gr (hR p C (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g) s) =
      chi O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (gr_framePairLabel_smul_up h hG hq g v).1
  refine ⟨InFrameCone₂.mem_frameConeClosure_of_inFrameCone (InFrameCone.fib h hG C mem s), (gr_curveFiber h hG O.T C mem s).trans ?_⟩
  rw [rationalNodeFiber_congr_on_nodes C s fun v _ => (gr_framePairLabel_smul_up h hG hq g v).2]
  exact (two O h hG g).rationalNodeFiber_box_smul_level (fun v _ => kept_F O h hG g hq.prof (dl_frame_ne_zero g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, LivesOffEvenAndOddNames p j (y v)) (s) :
    hR p C (fun v => framePairLabel q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      hR p C (framePairLabel q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ hR p C y s := by
  have T := two O h hG 1
  have mx := fun v => (gr_framePairLabel_smul_up h hG hq 1 v).1
  have my := fun v hv => inFrameCone_zero_of_offA h hG 1 (hy v hv)
  have mxy := fun v hv => (mx v).box h hG (my v hv)
  have kF := fun v => kept_F O h hG 1 hq.prof (dl_frame_ne_zero (1 : FinitaryGLZModPow p j) v)
  have ky := fun v hv => kept_off O h hG (hy v hv)
  obtain ⟨mem, curve⟩ := gr_curve h hG hq 1 C s
  have mem' := InFrameCone₂.mem_frameConeClosure_of_inFrameCone (InFrameCone.fib h hG C my s)
  have label : ∀ v ∈ C, O.gr (framePairLabel q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (dl (1 : FinitaryGLZModPow p j) v) ⊞₂ O.gr (y v) ⊞₂ ϱ • V' O 1 := fun v hv => by
    rw [InvMember.gr, (gr_frameConeClosure h hG O.T (InFrameCone₂.mem_frameConeClosure_of_inFrameCone (mx v)) (InFrameCone₂.mem_frameConeClosure_of_inFrameCone (my v hv))).2.1, box_comm,
      box_comm (O.Z.F γ _), T.assoc (ky v hv) (kF v)]
    exact congrArg _ (gr_framePairLabel_smul_up h hG hq 1 v).2
  refine dist_eq_zero.1 ((gr_frameConeClosure h hG O.T (InFrameCone₂.mem_frameConeClosure_of_inFrameCone (InFrameCone.fib h hG C mxy s))
    ((cone_frameConeClosure h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [gr_curveFiber h hG O.T C mxy s, rationalNodeFiber_congr_on_nodes C s label, T.rationalNodeFiber_box_smul_level (fun v hv => T.both_box (kF v) (ky v hv)),
    (O.Z.curve_formula (indep_fr 1) hq.prof C _ (fun v hv => O.keptAll_off h hG (hy v hv)) s).1,
    (gr_frameConeClosure h hG O.T mem mem').2.1, gr_curveFiber h hG O.T C my s, box_comm (O.T.gr.fil (hR p C _ s)),
    box_comm (hR p C _ s),
    T.assoc (T.both_rationalNodeFiber ky s) (kept_chi h hG hq.prof 1 C s)]
  exact congrArg _ curve.symm
private theorem nrm_of_gr {g : FinitaryGLZModPow p j} {u : W.M.F} (mem : u ∈ FrameConeClosure G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.gr u = x ⊞₂ c • V' O g) (hx : Kept O g x) (orth : ∀ i, reduceVecModP (fr g i) ≠ 0 → ip x (O.G' (fr g i)) = 0) :
    nrm u ^ 2 = 2 * c ^ 2 * (j * wd η) + nrm x ^ 2 := by
  rw [← coneInner_self, ← (gr_frameConeClosure h hG O.T mem mem).2.2, coneInner_self, ← InvMember.gr, e, nrm_box_sq, coneInner_smul_right,
    (two O h hG g).inner_box_levels_eq_add hx.1, orth 0 ((indep_fr g).ne_zero 0), orth 1 ((indep_fr g).ne_zero 1), nrm_smul, mul_pow,
    nrm_V' O h hG]
  ring
private theorem inner_F_invMember_eq_zero (hγ : IsBoundedBorelProfile p γ) {d : Vec p} (hd : d ≠ 0) {a : AA p j} (ha : reduceVecModP a ≠ 0) :
    ip (O.Z.F γ d) (O.G' a) = 0 := (coneInner_comm _ _).trans (((O.keptAll_G h hG ha).orthogonal_and_keeps_profiles hγ).1 _ hd)
theorem nrm_label (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (s) :
    nrm (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * wd η) + nrm (O.Z.F γ (dl g s)) ^ 2 :=
  nrm_of_gr h hG (InFrameCone₂.mem_frameConeClosure_of_inFrameCone (gr_framePairLabel_smul_up h hG hq g s).1) (gr_framePairLabel_smul_up h hG hq g s).2
    (kept_F O h hG g hq.prof (dl_frame_ne_zero g s)) fun _ => inner_F_invMember_eq_zero h hG hq.prof (dl_frame_ne_zero g s)
theorem nrm_curve (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    nrm (hR p C (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * wd η) + nrm (chi O γ g C s) ^ 2 := by
  obtain ⟨mem, curve⟩ := gr_curve h hG hq g C s
  exact_mod_cast nrm_of_gr h hG mem curve (kept_chi h hG hq.prof g C s) fun i hi =>
    inner_rationalNodeFiber_eq_zero (O.opp_G h hG g i).1 (fun v _ => ⟨inner_F_invMember_eq_zero h hG hq.prof (dl_frame_ne_zero g v) hi,
      (coneInner_comm _ _).trans (O.keeps_G h hG hq.prof g i (dl_frame_ne_zero g v)).2⟩) s
theorem dist_curve (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (hR p C (framePairLabel q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • framePairLabel q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (chi O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (dl g s)) := by
  obtain ⟨mem, curve⟩ := gr_curve h hG hq g C s
  obtain ⟨mem', label⟩ := gr_framePairLabel_smul_up h hG hq g s
  rw [← (gr_frameConeClosure h hG O.T mem (InFrameCone₂.mem_frameConeClosure_of_inFrameCone (mem'.smul h hG _))).1, O.T.gr_smul, ← InvMember.gr, ← InvMember.gr, curve, label,
    smul_box _ (O.Z.F γ _), smul_smul, ← O.Z.F_smul hq.prof _ (dl_frame_ne_zero g s)]
  exact (two O h hG g).dist_box (kept_chi h hG hq.prof g C s)
    (kept_F O h hG g (hq.prof.smul _) (dl_frame_ne_zero g s)) _

end AbcFoundations.JetTheory.LiftCurves
