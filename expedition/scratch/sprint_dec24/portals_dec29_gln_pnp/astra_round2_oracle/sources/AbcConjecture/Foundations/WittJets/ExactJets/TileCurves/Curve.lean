module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.WittJets.ExactJets.TileCurves.Fiber
public import AbcConjecture.Foundations.JetTheory.LiftCurves.Curve
public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Frames
import AbcConjecture.Foundations.JetTheory.LiftByCutting.Curve

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.Tile
open HCone Hadamard JetTheory LiftCurves
variable {p : ℕ} [Fact p.Prime]

open Classical in
def nodesF (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def pick {α : Type} (a b c : α) (v : OnePoint (Kb p)) : α :=
  if v = ((0 : Kb p) : OnePoint (Kb p)) then a else if v = ((1 : Kb p) : OnePoint (Kb p)) then b else c

theorem rat_zero : rat (K := Kb p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : Kb p) : OnePoint (Kb p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (Kb p)))
theorem rat_one : rat (K := Kb p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : Kb p) : OnePoint (Kb p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (Kb p)))
theorem nodes3_eq : nodes3 p = (nodesF p).map (rat p) := by
  classical
  rw [nodes3, nodesF, Finset.map_insert, Finset.map_insert, Finset.map_singleton, rat_zero, rat_one]
  congr
theorem card_nodesF : (nodesF p).card = 3 := by
  classical
  rw [nodesF, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem sum_pick {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ nodes3 p, pick a b c v = a + b + c := by
  classical
  rw [nodes3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [pick]
abbrev dE (j : ℕ) (s : OnePoint (ZMod p)) : Vec p := LiftCurves.dl (1 : FinitaryGLZModPow p j) s

variable {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} [W.IsDense]

def IsPlaneLiftLabel (O : InvMember D η l G) (g : FinitaryGLZModPow p j) (γ : ℝ → ℝ≥0) (w : Vec p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ InFrameCone G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.gr u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (fr g 1) ⊞₂ w.2.1 • O.G' (fr g 0)

def Plane (g : FinitaryGLZModPow p j) : Prop := CutLift.Sp g {0, 1} = CutLift.Sp 1 {0, 1}

variable {O : InvMember D η l G} (h : JetTheory.Par p η l) (hG : Good D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : UniformVariablePoint W (j + 1)}
  {g : FinitaryGLZModPow p j}
include h hG

theorem lab_frameVector_zero_of_lift (hq : O.Lift c γ q) (g : FinitaryGLZModPow p j) : IsPlaneLiftLabel O g γ (reduceVecModP (fr g 0), c, 0) (q (fE (fr g 0))) :=
  ⟨BandLaw.reduceVecModP_fr_ne g 0, by simpa using hq.inU h hG g 0, by
    rw [hq.gr_at h hG (BandLaw.reduceVecModP_fr_ne g 0), HCone.zero_smul, box_zero, box_comm]⟩
theorem lab_frameVector_one_of_lift (hq : O.Lift c γ q) (g : FinitaryGLZModPow p j) : IsPlaneLiftLabel O g γ (reduceVecModP (fr g 1), 0, c) (q (fE (fr g 1))) :=
  ⟨BandLaw.reduceVecModP_fr_ne g 1, by simpa using hq.inU h hG g 1, by
    rw [hq.gr_at h hG (BandLaw.reduceVecModP_fr_ne g 1), HCone.zero_smul, box_zero, box_comm]⟩

theorem V'_plane (hg : Plane g) : V' O g = V' O 1 := by
  rw [V', V', CutLift.gr_V O h hG g zero_ne_one, CutLift.gr_V O h hG 1 zero_ne_one, VB_eq_of_span_frame_eq h hG g 1 _ _ hg]
theorem mem_fiberCone_plane_iff (hg : Plane g) {u : W.M.F} : InFrameCone G g (βP c) u ↔ InFrameCone G 1 (βP c) u := by
  rw [βP, ← CutLift.indicatorWeight_pair zero_ne_one]
  exact ⟨CutLift.inFrameCone_of_frameSpan_eq h hG hg, CutLift.inFrameCone_of_frameSpan_eq h hG hg.symm⟩

theorem lab_dE_labF (hq : O.Lift c γ q) (hg : Plane g) (s) :
    IsPlaneLiftLabel O g γ (dE j s, c, c) (framePairLabel q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, gr⟩ := gr_framePairLabel_smul_up h hG hq 1 s
  have d := dl_frame_ne_zero (1 : FinitaryGLZModPow p j) s
  refine ⟨d, (mem_fiberCone_plane_iff h hG hg).2 mem, ?_⟩
  rw [gr, ← V'_plane h hG hg, (two O h hG g).shift (kept_F O h hG g hq.prof d).1]

def bandCurve (O : InvMember D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (Kb p)) : O.T.N.F :=
  hInf p (nodes3 p) (fun v => O.Z.F γ (pick (dE j (0 : ZMod p)) (dE j (1 : ZMod p)) (dE j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem bandCurve_rat (s : OnePoint (ZMod p)) : bandCurve O γ (rat p s) = chi O γ 1 (nodesF p) s := by
  rw [bandCurve, nodes3_eq, hInf_rat]
  refine rationalNodeFiber_congr_on_nodes _ s fun v hv => congrArg _ ?_
  simp only [nodesF, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · simp [pick, rat_zero]
  · simp [pick, rat_one]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem curve (hγ : IsBoundedBorelProfile p γ) (hg : Plane g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ u₂ : W.M.F}
    (h₀ : IsPlaneLiftLabel O g γ (dE j (0 : ZMod p), a₀, b₀) u₀) (h₁ : IsPlaneLiftLabel O g γ (dE j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : IsPlaneLiftLabel O g γ (dE j OnePoint.infty, a₂, b₂) u₂) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (Kb p)} (hs : s ∉ nodes3 p ∨ ∃ t, rat p t = s) :
    hInf p (nodes3 p) (labelsAtZeroOneInfty u₀ u₁ u₂) s ∈ FrameConeClosure G 1 ∧
      O.gr (hInf p (nodes3 p) (labelsAtZeroOneInfty u₀ u₁ u₂) s) = bandCurve O γ s ⊞₂ e • V' O 1 := by
  have T := two O h hG g
  set d : OnePoint (Kb p) → Vec p := pick (dE j (0 : ZMod p)) (dE j (1 : ZMod p)) (dE j OnePoint.infty)
  have all : ∀ v, IsPlaneLiftLabel O g γ (d v, pick a₀ a₁ a₂ v, pick b₀ b₁ b₂ v) (labelsAtZeroOneInfty u₀ u₁ u₂ v) := fun v => by
    simp only [d, pick, labelsAtZeroOneInfty]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ nodes3 p) => (all v).2.1
  have kept := fun v => kept_F O h hG g hγ (all v).1
  constructor
  · have := fiber_mem_fiberCone_sum h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, sum_pick, sum_pick, ha, hb] at this
    exact InFrameCone₂.mem_frameConeClosure_of_inFrameCone ((mem_fiberCone_plane_iff h hG hg).1 this)
  have bot : O.gr (hInf p (nodes3 p) (labelsAtZeroOneInfty u₀ u₁ u₂) s) =
      hInf p (nodes3 p) (fun v => O.gr (labelsAtZeroOneInfty u₀ u₁ u₂ v)) s := by
    rw [nodes3_eq] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [gr_hInf_off h hG O card_nodesF.ge mem hs, gr_hInf_rat h hG O mem t]
  rw [bot, hInf_congr p _ _ _ s fun v _ => (all v).2.2,
    hInf_level T.opp₀ fun v _ => HCone.Par.box T.opp₀ (kept v).1 (T.keep.smul _),
    hInf_level T.opp₁ fun v _ => (kept v).2, sum_pick, sum_pick, ha, hb, ← V'_plane h hG hg,
    ← T.shift (hInf_par T.opp₀ (fun v _ => (kept v).1) s)]
  rfl

end AbcFoundations.WittJets.Tile
