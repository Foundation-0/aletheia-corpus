/- Reading edition
Recovers level points by shifting base submodules and constructs a representation whose
span volumes realize the prescribed values on standard rank structures.
-/

module
public import P.Auxiliary.L.LevelPointRankCost
public import P.Auxiliary.B.BlockExpressionsAndClosedLattices

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}
  {hQ : ChainClosure Q} {h : IsPartitionModel Q J Δ} {hf : NestedPowerBound Q J f} (W : (hf.toLevelChain hQ h).Real)

namespace NestedPowerBound
theorem U_eq_shift_neg_beta (l : LevelPoint Q) : W.U l = W.C.scale2 (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.shift4]
  exact congrArg W.U (show l = LevelPoint.shift2 l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [LevelPoint.shift2])

theorem span_mem_and_volume_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q)
    (hWitness : (LevelPoint.rankStructure v l).IsStandard Q) : SubmoduleModel.Sub.columnImageSpan v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => W.U (l i)) = f (LevelPoint.rankStructure v l) := by
  have hC := Closed2.matrixSpan_mem_closed v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.toMeasuredLattice.volume3 (W.C.joinShiftedUnit φ (SubmoduleModel.Sub.columnImageSpan v fun i => W.U (l i))) =
      f ((LevelPoint.rankStructure v l).joinShiftedUnit φ) := fun φ => by
    rw [W.value]
    show LevelPoint.shiftedUnitCost f φ v l - _ = _
    rw [LevelPoint.cost_eq]
    ring
  have hL := Closed2.mem_lattice_of_join_volume_lower hC fun φ => by rw [hvol]; exact hf.additionLawsExistIff.height_le_append_identity hQ.zero hWitness φ
  exact ⟨hL, tendsto_nhds_unique (Closed2.tendsto_volume_joinShiftedUnit hL)
    ((NestedPowerBound.tendsto_append_identity_height hQ h hf hWitness).congr fun φ => (hvol φ).symm)⟩

theorem U_mem_closed (l : LevelPoint Q) : W.U l ∈ W.C.L Unit := by
  have hWitness : (LevelPoint.rankStructure (1 : Matrix Unit Unit ℤ) fun _ => l).IsStandard Q :=
    PathScheme.isStandard_diagonal (fun _ => l.mem) _
  simpa only [SubmoduleModel.Sub.span_one_unit] using (span_mem_and_volume_eq W 1 (fun _ => l) hWitness).1

open Classical in
def baseSub (x : PartitionPath N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem baseSub_of_mem {x : PartitionPath N} (hx : Q x) : baseSub W x = W.U ⟨x, hx, 0⟩ := by simp [baseSub, hx]

theorem baseSub_topPath : baseSub W PartitionPath.zeroPath = W.C.o := by rw [baseSub_of_mem W hQ.zero]; exact W.origin2

theorem generalPosition_baseSub : W.C.toMeasuredLattice.GeneralPosition2 fun p : {x // Q x} × ℝ => W.C.scale2 p.2 (baseSub W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.scale2 p.2 (baseSub W p.1.1) ∈ W.C.L Unit
    rw [baseSub_of_mem W p.1.2]; exact Closed2.shift_mem_lattice _ (U_mem_closed W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', hEPrime⟩ := BlockExpr.exists_eval_of_generator_substitution (U := fun p : LevelPoint Q × ℝ => W.C.joinShiftedUnit p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := BlockExpr.exists_bounded_sup (fun p : {x // Q x} × ℝ => W.C.scale2 p.2 (baseSub W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨PartitionPath.zeroPath, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [Closed2.joinShiftedUnit, Closed2.pow_unit, baseSub_topPath, baseSub_of_mem W a.1.mem, ← U_eq_shift_neg_beta W a.1]) e
  exact ⟨e', by rw [hEPrime]; exact he⟩

def toShiftValuedLattice2 : Realization Q f where
  T := W.C
  U := baseSub W
  U_zero := baseSub_topPath W
  mem _ hx := by rw [baseSub_of_mem W hx]; exact W.mem _
  gen := generalPosition_baseSub W
  value s hs := by
    have e : (fun i => W.C.scale2 (-s.β i) (baseSub W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [baseSub_of_mem W (hs.1 i)]; exact (U_eq_shift_neg_beta W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan s.v fun i => W.C.scale2 (-s.β i) (baseSub W (s.x i))) = f s
    rw [e]; exact (span_mem_and_volume_eq W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end NestedPowerBound

end AuxiliaryTheory
