/- Reading edition
Establishes dimension, block-sum, and relative-defect properties for composed place
reductions and combines them with lifted group actions to prove existence of a
modulo-prime point reduction over ZMod P.
-/

module
public import P.Auxiliary.F.FrobeniusPointReductionDataPart2
import P.Auxiliary.R.ReductionsOfClosedTheoriesAndLiftedActions
import P.Auxiliary.F.FiltrationStepTransportAndModels
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace PlaceEmbedding
variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) {K : Type} [Field K] (r : T.ReductionData6 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def residueLift : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.placeImage

private theorem frobenius_lift_mem2 (S : M.Sub ι) : b.placeImage S ∈ T.C ι := (b.pure S).1.1
private theorem embed_le_power (S : M.Sub ι) : b.placeImage S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem val_composed (S : M.Sub ι) : FiniteRankModel.size2 (b.residueLift r S) = FiniteRankModel.size2 S :=
  (r.dimEq _ (b.frobenius_lift_mem2 S) (b.embed_le_power S)).trans (b.pure S).2

private theorem composed_sum (S : M.Sub ι) (S' : M.Sub κ) :
    b.residueLift r (S.blockSum S' : M.Sub (ι ⊕ κ)) = (b.residueLift r S).blockSum (b.residueLift r S') := by
  show r.ρ (b.placeImage _) = (r.ρ (b.placeImage S)).blockSum (r.ρ (b.placeImage S'))
  rw [b.blockSum, r.prodCompat _ (b.frobenius_lift_mem2 S) (b.embed_le_power S) _ (b.frobenius_lift_mem2 S') (b.embed_le_power S')]

private theorem composed_map_le (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.residueLift r S).map (intMatrixCast K t) ≤ b.residueLift r (S.map (intMatrixCast ℚ t)) ∧
    r.M.rel (b.residueLift r (S.map (intMatrixCast ℚ t))) ((b.residueLift r S).map (intMatrixCast K t)) ≤
      T.rel (b.placeImage (S.map (intMatrixCast ℚ t))) ((b.placeImage S).map t) := by
  show (r.ρ (b.placeImage S)).map _ ≤ r.ρ (b.placeImage _) ∧ r.M.rel (r.ρ (b.placeImage _)) ((r.ρ (b.placeImage S)).map _) ≤ _
  rw [← r.matrixCompat t _ (b.frobenius_lift_mem2 S) (b.embed_le_power S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.rel_reduce_eq_rel_join_low (b.frobenius_lift_mem2 _) (b.embed_le_power _) (T.mapMem t _ (b.frobenius_lift_mem2 S)) ((b.map t S).trans (b.embed_le_power _))]
  exact MeasuredSystem.rel_anti_right _ _ le_sup_left

private theorem val_composed_inf {S S' : M.Sub ι} (h : b.placeImage (S ⊔ S') = b.placeImage S ⊔ b.placeImage S') :
    FiniteRankModel.size2 (b.residueLift r S ⊓ b.residueLift r S') = FiniteRankModel.size2 (S ⊓ S') := by
  have e : b.residueLift r S ⊔ b.residueLift r S' = b.residueLift r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.placeImage _)
    rw [h, r.supCompat _ (b.frobenius_lift_mem2 S) (b.embed_le_power S) _ (b.frobenius_lift_mem2 S') (b.embed_le_power S')]
  have h1 := FiniteRankModel.dim_sup_add_dim_inf (b.residueLift r S) (b.residueLift r S')
  have h2 := FiniteRankModel.dim_sup_add_dim_inf S S'
  rw [e, b.val_composed r, b.val_composed r, b.val_composed r] at h1
  linarith

private theorem val_composed_iSup (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FiniteRankModel.size2 (M := r.M) (⨆ i, SubmoduleModel.Sub.mapVector (fun j => intMatrixCast K v j i) (b.residueLift r (U i))) =
      T.growthRate (SubmoduleModel.Sub.columnImageSpan v fun i => b.placeImage (U i)) := by
  have hV : ∀ i, b.placeImage (U i) ∈ T.C Unit ∧ b.placeImage (U i) ≤ T.o.pow Unit := fun i => ⟨b.frobenius_lift_mem2 _, b.embed_le_power _⟩
  have hs : SubmoduleModel.Sub.columnImageSpan v (fun i => b.placeImage (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ => (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.embed_le_power _)
  rw [← r.dimEq _ (T.matrixSpan_mem_closed v fun i => (hV i).1) hs, r.reduce_matrix_span v hV, SubmoduleModel.Sub.columnImageSpan,
    Finset.sup_univ_eq_iSup]
  rfl

end PlaceEmbedding

namespace Full2.Local2
variable {Z : Full2} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local2 P) (r : D.R.T.ReductionData6 (ZMod P))

private theorem equivariant_of_compat {a : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.placeEmbedding.residueLift r S) = D.placeEmbedding.residueLift r ((Z.toEquivariantModel2.act.hom g).app Unit S)) :
    Z.toEquivariantModel2.ModelTransportData r.M (D.placeEmbedding.residueLift r) a where
  size2 := D.placeEmbedding.val_composed r
  top := by
    show r.ρ (D.placeEmbedding.placeImage (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.placeEmbedding.lift_top2 Z.toEquivariantModel2.mass, r.reduce_origin_pow_eq_top]
  act := ha
  pair x x' hx hx' c c' := by
    rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
    exact D.placeEmbedding.val_composed_inf r (D.frobeniusLift_sup_eq Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, intMatrixCast (ZMod P) w = v :=
      ⟨Matrix.of fun i j => (v i j).cast, by ext i j; simp [intMatrixCast]⟩
    have e1 : ∀ i, D.placeEmbedding.placeImage ((Z.F (cp.pow (x i))).step (a' i)) = D.R.upperRay _ _ :=
      fun i => D.place_step_eq _ _ (cp.finite_support_pow_and_list_sum (h i)).1
    have e2 : ∀ i, D.placeEmbedding.placeImage ((Z.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a' i)) = D.R.upperRay _ _ :=
      fun i => D.place_step_eq _ _ (cp.finite_support_pow_and_list_sum (h i)).2
    have hValSup := D.placeEmbedding.val_composed_iSup r w fun i => (Z.F (cp.pow (x i))).step (a' i)
    have hValSupList := D.placeEmbedding.val_composed_iSup r w fun i => (Z.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at hValSup hValSupList
    exact hValSup.trans ((D.growthRate_span_pow_eq_listSum Fact.out cp w x a' h).trans hValSupList.symm)

theorem exists_mod_prime_reduction : Nonempty (FrobeniusPointReduction Z.toEquivariantModel2 D.placeEmbedding (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.nonempty_prime_field_reduction P (D.place_tree_compatible Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.exists_lifted_group_action ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.placeEmbedding.residueLift r S) = D.placeEmbedding.residueLift r ((Z.toEquivariantModel2.act.hom g).app ι S) :=
    fun g ι _ S => (ha g ι _ (D.placeEmbedding.frobenius_lift_mem2 S) (D.placeEmbedding.embed_le_power S)).trans
      (congrArg r.ρ (D.action_frobenius_lift_comm Fact.out g S))
  have hc := D.equivariant_of_compat r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.transportModel, D.placeEmbedding.residueLift r, D.placeEmbedding.val_composed r, fun _ _ _ => rfl, fun g ι _ S => (hact g ι S).symm,
    D.placeEmbedding.composed_sum r, D.placeEmbedding.composed_map_le r⟩⟩
end Full2.Local2

end AuxiliaryTheory
