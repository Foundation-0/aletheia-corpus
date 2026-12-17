/- Reading edition
Bounds the twentieth scale value by the sixth Ackermann function and combines
environmental and tower assumptions in a level three argument.
-/

import P.PureShimura.W.WeaklySpecialOrbitHullStructure
import P.SpecialPoints.A.AckermannReductionPipeline
import P.SpecialPoints.D.DefinabilityOverCountableFields
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.U
open PureShimura2 PureShimura2.HasLocalProductExpansion PureShimura2.BoundedEquationFamily MvPolynomial Set PureShimuraBounds2.K
open GrowthBounds (IsCutOutByHomogeneousEquations)

theorem scale_twenty_le_ack_six {R : ℕ} (b : ScaleAtLeast65536 R) : (ackScale 0 b).affineLineGrading 20 ≤ A 1 R := by
  have k : ∀ j, (ackScale 0 b).affineLineGrading j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((ackScale 0 b).succ_of_scale_by_q j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem combine_level_three_scale_bounds (v : Environment) (ch : PeriodCoordinateTopology) (fx : GrowthBounds.IsTrivialOn) : ComponentBoundsFromPeriods := fun D C b c _ _ _ _ g N _ _ _ _ hInput V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := orbitClosureModel_principal v B
  obtain ⟨d, d0, d1, d2, d3⟩ := termModel.hAuxHeight (Γ := D.level2 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, hAdjointPairs, -, hBsMid, hBsAux, -, hBsLast⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm2 D.L D.y₀ (D.level2 3) k f},
      ∀ B, IsAdaptedFrame2 D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨hWidthBound, hGenAux, ternaryWeights⟩ := hInput δ V ⟨{P | GrowthBounds.CoordDual univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := hBsLast n (φ ^ k) ⟨pow_mem (mem_of_bounded_weight v.nu a1 a3) k, pow_automorphy a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff hBsMid.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff hBsMid.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : ScaleAtLeast65536 (c δ + b) := g.trans le_add_self
  have : levelPowerOperator (ackScale 0 g') k 0 := ⟨hAdjointPairs.trans le_add_self⟩
  have : levelPowerOperator (ackScale 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : levelPowerOperator (ackScale 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (ackScale 0 g').affineLineGrading 2 ^ ZilberPink3.A.levelStepCount (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [ZilberPink3.A.levelStepCount]
    exact (le_affineLineGrading_of_le (ackScale 0 g') _ 20).trans (scale_twenty_le_ack_six g')
  unfold Comp2 Optimal2 sectionMassDefect dim chains2 Subvariety2
  rw [show Closed2 D.L D.y₀ (level2 D.L D.y₀ 3) = _ from h.e]
  refine ⟨hWidthBound, (Nat.cast_le.1 hGenAux).trans ((le_affineLineGrading_of_le (ackScale 0 g') _ 20).trans (scale_twenty_le_ack_six g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, hGSpec, hGMem⟩ := ZilberPink3.A.hShiftPartition fx B.model o.1 (ω := (ackScale 0 g').affineLineGrading 2) (le_affineLineGrading_of_le _ _ _) fun i => let ⟨_, P, a, p⟩ := ternaryWeights W o i
    ⟨P, p.1, isDefinedAtLevel.coordDual_mono2 p.2.1 ((Nat.cast_le.1 a).trans (le_affineLineGrading_of_le _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), IsForm2 D.L D.y₀ (D.level2 3) n f) ∧ ∀ y ∈ W, ∀ G, IsAdaptedFrame2 D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(hGMem.le u).1, fun f p => p.2 y u⟩) fun y u => hGMem.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := hGSpec P p
  obtain ⟨S, s1, s2⟩ := B.model.ratIndicator y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : AutomorphyHypothesis D (D.level2 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← eval_smul_of_isHomogeneous11 this]
    exact congrArg (eval · _) (funext fun l => (hBsAux l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (eval_poly_mem_holomorphic_growth B.holomorphic _).1 a (termModel.cusp_of_orders_11223 v.lv ch v.nu three_pos B s1 (eval_poly_mem_holomorphic_growth B.holomorphic P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (hGMem.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end PureShimuraBounds2.U
