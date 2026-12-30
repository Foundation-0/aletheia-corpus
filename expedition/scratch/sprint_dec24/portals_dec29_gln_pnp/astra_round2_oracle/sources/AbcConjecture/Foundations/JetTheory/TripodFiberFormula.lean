module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Atomless
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Contact
public import AbcConjecture.Foundations.JetTheory.GradedStructure.SL2Action
public import AbcConjecture.Foundations.JetTheory.GradedStructure.FiberFormula
import AbcConjecture.Foundations.HarderNarasimhan.MeshLimit.SL2Structures
import AbcConjecture.Foundations.HarderNarasimhan.MeshLimit.Approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem Tripod.exists_slStr {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (ha : Atomless p L) (j : ℕ) :
    ∃ S : SL2Structure M, (∀ y, KeptByThreeGradings L y → ∀ a, S.Stable (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.wh (rat p s)) (L (rat p s)) ≤ 3 / 2 * √M.mass / p ^ j :=
  MeshLimit.exists_slStr p hL ha j

private theorem meshLimit_formula_wh_of_stable (S : SL2Structure M) : MeshLimit.Concl p S.wh {y | ∀ a, S.Stable (y.step a)} :=
  ⟨S.hInf_eq p, fun _ hy _ _ ne => have ne' := (rat p).injective.ne ne
    (S.opp_flagAt ne').keeps_iff_par.1 fun a => S.keepsSub_flagAt (hy a) ne'⟩

private theorem concl_of_atomless {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (ha : Atomless p L) :
    MeshLimit.Concl p L {y | KeptByThreeGradings L y} := by
  refine .of_approx fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.mass)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, stable, near⟩ := hL.exists_slStr p ha j
  exact (((meshLimit_formula_wh_of_stable p S).mono stable).inv_smul j).approx fun s => (near s).trans hj

private theorem concl (hM : M.mass = 1) {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) :
    MeshLimit.Concl p L {y | KeptByThreeGradings L y} := by
  refine .of_approx fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, near, kept⟩ := hL.exists_atomless p hM hε
  have concl' : MeshLimit.Concl p L' (FiniteLengthSystem.mapFiltration₂ φ hφ '' {y | KeptByThreeGradings L y}) :=
    (concl_of_atomless p hL' ha).mono (Set.forall_mem_image.2 kept)
  exact (concl'.approx (L := fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (L v)) near).of_mapFiltration

theorem hInf_eq_of_tripod (hM : M.mass = 1) {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → FiberFiltration M) (hy : ∀ v ∈ C, KeptByThreeGradings L (y (rat p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (rat p v) = ω v) (s : OnePoint (ZMod p)) :
    hInf p (C.map (rat p)) (fun v => w v • L v ⊞₂ y v) (rat p s) =
      deltaStarWeighted C ω • L (rat p (weightStarMap C ω s)) ⊞₂ hInf p (C.map (rat p)) y (rat p s) :=
  (concl p hM hL).fibre C y hy ω w hw s
end AbcFoundations.JetTheory
