import Foundations.Preparation
import Foundations.SmallRange
import Foundations.ChangeOrder
import UniversalDet.FinalModel

/-! Discharge the exact below-height collapse premise in FinalModel.
No upper bound is imposed on the rank of either component of the
intermediate ground order. The filter is hereditarily small in H. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M : Z} {δ : Ord}

theorem solovay_either (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : ExtendibleIn M δ ∨ SupercompactIn M δ) : SolovayAt M δ := by
  intro H full g hg small P R o gen
  obtain ⟨_,G,k,_,ev⟩ := full
  have hG : LevyGeneric M δ G := reverse_generic (fun _ => levy_mem) k
  have eq := Small.extension_eq (raw_valuation ev m.1.trans).universe_eq
  subst H
  obtain ⟨α,lt,big,early⟩ := local_small m.1 large hG o.conditions (fun _ h => gen.cond _ h) hg small
  obtain ⟨β,bd,K,kg,atom,count,A,ha,sub,free,J,j,same⟩ :=
    prepare_local m cnt large hG lt big o gen early
  have b : Base M P R := ⟨m.1,o⟩
  have v := b.zf gen
  have hd := b.ground gen (cardinal_of_either large).2.1
  have hb := Limit.Packing.low v hd bd
  have t := revBase v (band_mem v hd hb)
  obtain ⟨L,l,e⟩ := change_order (t.zf kg) (t.ground kg ha) (t.ground kg (levy_in v hb))
    (count.adjust (fun _ k => k) sub) count free atom ⟨_,(Collapse.top _).1⟩ j
  exact finish v hd bd kg l (same.trans e)

theorem solovay_at (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : ExtendibleIn M δ) : SolovayAt M δ :=
  solovay_either m cnt (.inl large)

theorem solovay_supercompact (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : SupercompactIn M δ) : SolovayAt M δ :=
  solovay_either m cnt (.inr large)

/-- Exactly the declaration required by the frozen verification. -/
theorem solovay : Construction.SolovayInput :=
  fun _ m cnt _ _ large => solovay_at m cnt large

theorem absorption (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : ExtendibleIn M δ) : SmallAbsorption M δ :=
  small_absorption m large (solovay_at m cnt large)

/-- Two external inputs remain. This is not the closed endpoint. -/
theorem main_of_berkeley_neeman (b : Construction.BerkeleyInput)
    (n : NeemanAtExtendibles) : MainStatement :=
  Construction.main b solovay n

end
end UniversalDet.Foundations
