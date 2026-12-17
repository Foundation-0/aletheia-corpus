/- Reading edition
Proves the torsion stabilizer implication by unpacking uniform constants from each
supplied statement and combining them prime by prime.
-/

import P.PureShimura.A.AdaptedChartsAndWeightLoci
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.H.HeightBoundStatementInterfaces
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix Complex PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.L Filter Topology
variable {D : Datum2} {s : TaggedSlotIndex} {E : Frame2 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ}
  {Z Z' a : Vec2 s.s.N ℂ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l} {U : RationalSubspace D.n} {t : Vec2 D.n ℤ}
variable {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e}
theorem stabilizer_implication_proof : stabilizerImplication := fun _ _ gt hStart hBlockEnd hBlockAux D C g selectionMatrix => by
  obtain ⟨c₁, h, h₁⟩ := hStart D C g selectionMatrix
  obtain ⟨c₂, -, h₂⟩ := hBlockEnd D C g selectionMatrix
  obtain ⟨c₃, -, h₃⟩ := hBlockAux g.toTaggedSlotIndex
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 hTRel hTAux => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (commute_of_mem_realSpan G.1.2.2 fun z m => by rw [ad_mul_vec_antisymm, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (adaptedChart_of_weight_data B G A)
  refine h₃ p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 hTRel hTAux r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end PureShimura2.TangentSymplecticCorrespondence.Q
