module

public import AbcConjecture.Foundations.Places.AlphabetModels.Defs
import AbcConjecture.Foundations.Places.ModelLaws.JointNormality
import AbcConjecture.Foundations.Places.ModelLaws.IndependentJoin
import AbcConjecture.Foundations.Places.ModelLaws.FeasibleSetCompactness
import AbcConjecture.Foundations.Places.VariableEntropy.Chain.Reading

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

theorem HCone.eq_box_of_dist {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have half : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [HCone.dist_smul, NNReal.coe_ofNat]
    ring
  rw [box, mid, HCone.smul_geo _ _ _ (by norm_num)]
  exact geo_unique (by norm_num) (by rw [half, dist_comm, h₁]) (by rw [h₂, ← half]; norm_num)
theorem ChainNormal.facts {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} (hm : M.mass = 1) {Q : LeveledPartitionParty N → Prop}
    (hQ : IsLeveledPartitionClass Q) {F : LeveledPartitionParty N → M.F} (h : ChainNormal Q F) :
    F LeveledPartitionParty.zero = 0 ∧ (∀ x, Q x → (F x).mean = 0 ∧ nrm (F x) = x.norm ∧
      (∀ b, FiniteLengthSystem.lg ((F x).step b) = normalTail x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.scale ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → LeveledPartitionParty.OneChain I x x' →
      ip (F x) (F x') = LeveledPartitionParty.entropyInner I x x' ∧ dist (F x) (F x') = LeveledPartitionParty.entropyDist I x x' ∧
      ∀ ϑ, joinDeg F (Sys.pair x x' ϑ) = ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ := by
  refine ⟨ModelLaws.F_zero h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨ModelLaws.inner_eq_entropyInner h hx hx' hc, ModelLaws.dist_eq h hx hx' hc, ModelLaws.joinDeg_pair h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨ModelLaws.mean_eq h hx hI, ModelLaws.nrm_eq h hx hI, ModelLaws.length_step_of_isOn h hx hI, fun _ => ModelLaws.F_scale h hQ hx⟩
private theorem chain_lift {I : Finset N} {x : LeveledPartitionParty N} (hx : x.Chain) (h : x.IsOn I) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (x.lift ϱ I).Chain :=
  ⟨⟨I, h.lift hϱ⟩, fun t ht => by
    rw [LeveledPartitionParty.lift, ite_eq_left ht, LeveledPartitionParty.read, hx.2 _ (by linarith), bot_sup_eq, LeveledPartitionPartyLevels.fine_inf_off]⟩
theorem ModelOn.F_lift (m : ModelOn N) {I : Finset N} {x : LeveledPartitionParty N} (hx : x.Chain) (h : x.IsOn I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (LeveledPartitionParty.F (fine I))) ⊞₂ m.F x := by
  have below := (h.oneChain_lift ϱ.2 le_rfl).1
  have top := (h.oneChain_lift le_rfl le_rfl).2.1
  rw [h.lift_zero] at below top
  exact ModelLaws.eq_box_of_entropyInner m.normal (chain_lift hx h ϱ.2) hx (LeveledPartitionParty.chain_F (I := I) le_rfl) below
    (h.oneChain_lift ϱ.2 le_rfl).2.1 top fun u hu => LeveledPartitionParty.entropyInner_lift h hu ϱ.2
theorem ModelOn.rep (m : ModelOn N) : Rep LeveledPartitionParty.Chain (joinDeg m.F) m.M m.F :=
  ⟨m.mass, (ChainNormal.facts m.mass isLeveledPartitionPartyClass_chain m.normal).1, fun _ _ => rfl⟩
private theorem ModelOn.joinDeg_move (m : ModelOn N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : Sys N ρ κ)
    (g : Equiv.Perm (Omega N)) (hs : ∀ i, (s.x i).Chain) (hg : IsRenaming g) :
    joinDeg m.F (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)) = joinDeg m.F s := by
  rw [joinDeg_eq, joinDeg_eq]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem ModelOn.joinDeg_context (m : ModelOn N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : Sys N ρ κ) (I I' : Finset N) (x' : LeveledPartitionParty N) (hs : s.Valid LeveledPartitionParty.Chain) (on : s.IsSystemOn I) (hx' : x'.Chain)
    (on' : x'.IsOn I') (hd : Disjoint I I') : joinDeg m.F (s.mapLeveledPartitionParty fun x => x.add x') = joinDeg m.F s := by
  have box := ModelLaws.joinDegree_box_of_indep m.mass hs.2 (m.prod.indep hd) (PP.closed_word _) (PP.closed_word _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', on', rfl⟩) s.β
  rw [ModelLaws.mean_eq m.normal hx' on', mul_zero, add_zero] at box
  rw [joinDeg_eq, joinDeg_eq, ← box]
  simp only [Sys.mapLeveledPartitionParty, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) on' hd]
private theorem ModelOn.laws (m : ModelOn N) : Laws LeveledPartitionParty.Chain (joinDeg m.F) where
  add := joinDeg_add m.mass _ _
  diag x β hx := by
    rw [joinDeg_eq]
    refine (joinDegree_one_eq_sum m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (Sys.diag x β).x j = x j from rfl, ModelLaws.mean_eq m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := joinDeg_mono m.mass _ _
  tri := joinDeg_tri m.mass _ _
  move s g hs := m.joinDeg_move s g hs.1
  context := m.joinDeg_context
  raise := joinDeg_raise m.mass _ _
theorem ModelOn.isModel (m : ModelOn N) : IsModel LeveledPartitionParty.Chain (joinDeg m.F) m.Δ where
  laws := m.laws
  towers := m.towers
  unit s i q hq _ _ := joinDeg_unit m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).scale ξ) = ξ • m.F (s.x i) := fun i =>
      ModelLaws.F_scale m.normal isLeveledPartitionPartyClass_chain (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [joinDeg_eq, joinDeg_eq, ← joinDegree_smul m.mass hs.2]
    simp only [Sys.scale, smul]
  convex s hs := (convexOn_joinDegree m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (joinDeg_eq m.F (s.withβ β)).symm
  pair _ _ _ ϑ hx hx' hc := ModelLaws.joinDeg_pair m.normal m.mass hx hx' hc ϑ

theorem star_of_tendsto {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (hJ : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ IsCouplingForMatrix v sh w ∧
      d i ≤ couplingLogRatioSumCost v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsCouplingForMatrix v sh w ∧ d' ≤ couplingLogRatioSumCost v w := by
  refine ModelLaws.star_of_tendsto_error (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (hJ β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem couplingLogRatioSumCost_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsCouplingForMatrix v sh w → couplingLogRatioSumCost v w ≤ C :=
  let ⟨C, hC⟩ := ModelLaws.isCompact_cube.bddAbove_image (ModelLaws.cost_continuous_couplingEntropy v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, ModelLaws.mem_cube h, rfl⟩⟩
theorem couplingLogRatioSumCost_pair {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : IsCouplingForMatrix (fun _ _ => 1) sh w) :
    couplingLogRatioSumCost (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [couplingLogRatioSumCost, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem Laws.exists_sum_le {Q : LeveledPartitionParty N → Prop} {f : SysFun N} (h : Laws Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ) (c : ρ → κ) (hs : s.Valid Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [Sys.diag, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end AbcFoundations
