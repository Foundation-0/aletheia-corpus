module

public import AbcConjecture.Foundations.Places.Pointed.Defs
import AbcConjecture.Foundations.Places.LiftLimit.MonotoneLimit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace ModelOn
variable (m : ModelOn Name)
theorem exists_pointed : ∃ (J : SysFun Name) (Δ : ℕ → SysFun Name), m.IsPointed J ∧ IsModel LeveledPartitionParty.Plus J Δ :=
  ⟨_, _, fun _ _ => (LiftLimit.liftLim_joinDeg m).tendsto, LiftLimit.isModel_liftLim m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def excess (f : SysFun Name) (x x' : LeveledPartitionParty Name) (ϑ : ℝ) : ℝ :=
  (f (Sys.pair x x' ϑ) - ϑ) + (f (Sys.pair x' x ϑ) - ϑ)

private theorem dist_add_sq {I I' : Finset Name} {x y x' y' : LeveledPartitionParty Name} (cx : x.Chain) (cy : y.Chain)
    (cx' : x'.Chain) (cy' : y'.Chain) (hx : x.IsOn I) (hy : y.IsOn I) (hx' : x'.IsOn I') (hy' : y'.IsOn I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : LeveledPartitionParty Name} (hz : z.Chain) => (m.rep.mean_eq isLeveledPartitionPartyClass_chain m.isModel hz).1
  rw [m.add I I' x x' cx cx' hx hx' hd, m.add I I' y y' cy cy' hy hy' hd]
  exact FiniteLengthSystem.Indep.dist_box_sq (m.prod.indep hd) (PP.closed_word _) (PP.closed_word _) m.mass
    (fun a => .gen ⟨x, a, cx, hx, rfl⟩) (fun a => .gen ⟨x', a, cx', hx', rfl⟩) (fun a => .gen ⟨y, a, cy, hy, rfl⟩)
    (fun a => .gen ⟨y', a, cy', hy', rfl⟩) ((mean cx).trans (mean cy).symm)

private theorem pair_lift_mem {I : Finset Name} {x x' : LeveledPartitionParty Name} {ϱ₀ ϱ : ℝ}
    (h : LiftLimit.From ϱ₀ I fun b : Bool => if b then x' else x) (hϱ : ϱ₀ ≤ ϱ) (ϑ : ℝ) :
    joinDeg m.F (Sys.pair (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (joinDeg m.F (Sys.pair (x.lift ϱ₀ I) (x'.lift ϱ₀ I) ϑ) - ϑ) := by
  have low := m.isModel.laws.exists_sum_le _ (fun _ => true)
    (LiftLimit.valid_pair (h.chain ϱ hϱ false) (h.chain ϱ hϱ true) ϑ) fun _ _ => rfl
  have fall := LiftLimit.antitoneOn_joinDeg m (s := Sys.pair x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici hϱ hϱ
  simp only [LiftLimit.up_pair] at fall
  exact ⟨sub_nonneg.2 (by simpa [Sys.pair] using low), sub_le_sub_right fall ϑ⟩

variable {m} {J : SysFun Name} {Δ : ℕ → SysFun Name} (hJ : m.IsPointed J) (h : IsModel LeveledPartitionParty.Plus J Δ)
  {M : FiniteLengthSystem.{0} ℚ} {F : LeveledPartitionParty Name → M.F} (r : Rep LeveledPartitionParty.Plus J M F)

include hJ in
private theorem IsPointed.tendsto_pair {I : Finset Name} {x x' : LeveledPartitionParty Name} (hx : x.IsOn I) (hx' : x'.IsOn I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => joinDeg m.F (Sys.pair (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (Sys.pair x x' ϑ))) := by
  simpa only [LiftLimit.up_pair] using hJ _ I (LiftLimit.valid_pair ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (LiftLimit.on_pair hx hx' ϑ)

include hJ h r
theorem IsPointed.tendsto_dist {I : Finset Name} {x x' : LeveledPartitionParty Name} (hx : x.IsOn I) (hx' : x'.IsOn I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨ϱ₀, start⟩ := LiftLimit.exists_from (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : LiftLimit.From ϱ₀ I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ hϱ => by
      rintro (_ | _)
      exacts [start.chain ϱ hϱ true, start.chain ϱ hϱ false]⟩
  have formula := fun ϱ hϱ =>
    m.rep.dist_sq_eq isLeveledPartitionPartyClass_chain m.isModel (start.chain ϱ hϱ false) (start.chain ϱ hϱ true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, excess (joinDeg m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, excess J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (excess (joinDeg m.F) (x.lift ϱ₀ I) (x'.lift ϱ₀ I))
      ((eventually_ge_atTop ϱ₀).mono fun ϱ hϱ => (formula ϱ hϱ).1.aestronglyMeasurable)
      ((eventually_ge_atTop ϱ₀).mono fun ϱ hϱ => .of_forall fun ϑ => ?_) (formula ϱ₀ le_rfl).1
      (.of_forall fun ϑ => ((hJ.tendsto_pair hx hx' ϑ).sub_const ϑ).add ((hJ.tendsto_pair hx' hx ϑ).sub_const ϑ))
    have left := m.pair_lift_mem start hϱ ϑ
    have right := m.pair_lift_mem start' hϱ ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, excess J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_sq_eq isLeveledPartitionPartyClass_plus h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop ϱ₀).mono fun ϱ hϱ => ?_)
  exact (congrArg _ (formula ϱ hϱ).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem IsPointed.lift_dist (ϱ : ℝ≥0) (I : Finset Name) (x x' : LeveledPartitionParty Name) (hx : x.IsOn I) (hx' : x'.IsOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := hJ.tendsto_dist h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_lift, hx'.lift_lift] at lim
  exact tendsto_nhds_unique lim ((hJ.tendsto_dist h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem IsPointed.dist_add_sq {I I' : Finset Name} {x y x' y' : LeveledPartitionParty Name} (hx : x.IsOn I) (hy : y.IsOn I)
    (hx' : x'.IsOn I') (hy' : y'.IsOn I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((hJ.tendsto_dist h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hJ.tendsto_dist h r hx hy).pow 2).add ((hJ.tendsto_dist h r hx' hy').pow 2))
  filter_upwards [hx.eventually_chain_lift, hy.eventually_chain_lift, hx'.eventually_chain_lift,
    hy'.eventually_chain_lift, eventually_ge_atTop 0] with ϱ cx cy cx' cy' hϱ
  rw [LeveledPartitionParty.lift_add hx hx' hd hϱ, LeveledPartitionParty.lift_add hy hy' hd hϱ]
  exact m.dist_add_sq cx cy cx' cy' (hx.lift hϱ) (hy.lift hϱ) (hx'.lift hϱ) (hy'.lift hϱ) hd

private theorem IsPointed.dist_add_two {I I' : Finset Name} {x x' : LeveledPartitionParty Name} (hx : x.IsOn I) (hx' : x'.IsOn I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := hJ.dist_add_sq h r hx (hx.scale (ξ := (2 : ℝ≥0)) (by norm_num)) hx' LeveledPartitionParty.isOn_zero hd
  have apart := hJ.dist_add_sq h r hx LeveledPartitionParty.isOn_zero LeveledPartitionParty.isOn_zero hx' hd
  have ray : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using HCone.dist_ray 1 2 (F x)
  rw [LeveledPartitionParty.add_zero', r.F_scale isLeveledPartitionPartyClass_plus h ⟨I, hx⟩ two_ne_zero, ray, r.zero] at double
  rw [LeveledPartitionParty.add_zero', LeveledPartitionParty.add_comm', LeveledPartitionParty.add_zero', r.zero, dist_comm 0] at apart
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans apart.symm)

theorem IsPointed.add (I I' : Finset Name) (x x' : LeveledPartitionParty Name) (hx : x.IsOn I) (hx' : x'.IsOn I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  eq_box_of_dist (hJ.dist_add_two h r hx hx' hd)
    (by rw [LeveledPartitionParty.add_comm', hJ.dist_add_two h r hx' hx hd.symm, dist_comm])

omit hJ in
private theorem pointed_inner_eq_entropyInner {I : Finset Name} {x x' : LeveledPartitionParty Name} (hc : LeveledPartitionParty.OneChain I x x') :
    ip (F x) (F x') = LeveledPartitionParty.entropyInner I x x' := by
  rw [ip, (r.mean_eq isLeveledPartitionPartyClass_plus h ⟨I, hc.1⟩).2, (r.mean_eq isLeveledPartitionPartyClass_plus h ⟨I, hc.2.1⟩).2,
    r.dist_chain isLeveledPartitionPartyClass_plus h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, LeveledPartitionParty.entropyDist_sq hc.1 hc.2.1, hc.1.norm_sq, hc.2.1.norm_sq]
  ring

theorem IsPointed.lift (ϱ : ℝ≥0) (I : Finset Name) (x : LeveledPartitionParty Name) (hx : x.IsOn I) :
    F (x.lift ϱ I) = (ϱ • F (LeveledPartitionParty.F (fine I))) ⊞₂ F x := by
  have top : (LeveledPartitionParty.F (fine I)).IsOn I := LeveledPartitionParty.isOn_F le_rfl
  have up : (x.lift ϱ I).IsOn I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : LeveledPartitionParty Name}, z.IsOn I → nrm (F z) ^ 2 = LeveledPartitionParty.entropyInner I z z := fun hz => by
    rw [(r.mean_eq isLeveledPartitionPartyClass_plus h ⟨I, hz⟩).2, hz.norm_sq]
  have up_top := pointed_inner_eq_entropyInner h r (hx.oneChain_lift ϱ.coe_nonneg le_rfl).2.1
  have up_x := pointed_inner_eq_entropyInner h r (hx.oneChain_lift ϱ.coe_nonneg le_rfl).1
  have x_top := pointed_inner_eq_entropyInner h r (hx.oneChain_lift le_rfl le_rfl).2.1
  rw [hx.lift_zero] at up_x x_top
  have expand := fun {z : LeveledPartitionParty Name} (hz : z.IsOn I) => LeveledPartitionParty.entropyInner_lift hx hz ϱ.coe_nonneg
  have self : nrm (F (x.lift ϱ I)) ^ 2 =
      ip (F (x.lift ϱ I)) (ϱ • F (LeveledPartitionParty.F (fine I))) + ip (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, coneInner_smul_right, up_top, up_x, LeveledPartitionParty.entropyInner_comm I _ (x.lift ϱ I),
      LeveledPartitionParty.entropyInner_comm I x]
  have box : nrm (ϱ • F (LeveledPartitionParty.F (fine I)) ⊞₂ F x) ^ 2 = nrm (F (x.lift ϱ I)) ^ 2 := by
    rw [self, nrm_box_sq, nrm_smul, mul_pow, sq top, sq hx, coneInner_smul_left, coneInner_smul_right, coneInner_comm _ (F x), x_top, up_top,
      up_x, expand top, expand hx, LeveledPartitionParty.entropyInner_comm I x (LeveledPartitionParty.F _)]
    ring
  exact eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 box).ge (box.trans self).le
end ModelOn

end AbcFoundations
