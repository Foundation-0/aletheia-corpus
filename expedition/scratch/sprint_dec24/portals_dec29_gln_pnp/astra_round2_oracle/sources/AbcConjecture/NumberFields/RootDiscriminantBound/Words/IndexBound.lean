import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationEmbedding
import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Mesh

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcNumberFields.E.Scale (wtN app)
open AbcNumberFields.E (IVar Off mvF)
open AbcFoundations AbcFoundations.Heights HCone

private theorem mv_ind_eq {A : Host} (g : GG) (T : A.M.Sub Unit) :
    A.toLeveledPartitionPartyModel.mv g (Fil.ind T) = Fil.ind (A.mvS g T) := by
  refine Fil.ext (funext fun a => ?_)
  rw [A.toLeveledPartitionPartyModel.mv_step]
  simp only [Fil.ind_step]
  split_ifs <;> simp [Host.mvS]

private theorem move_center_comm {A : Host} (g : GG) (y : A.M.F) :
    A.toLeveledPartitionPartyModel.mv g y.ctr = (A.toLeveledPartitionPartyModel.mv g y).ctr := by
  show A.toLeveledPartitionPartyModel.mv g (y.addConst (-y.mean)) =
    (A.toLeveledPartitionPartyModel.mv g y).addConst (-(A.toLeveledPartitionPartyModel.mv g y).mean)
  rw [A.toLeveledPartitionPartyModel.mv_addConst, A.toLeveledPartitionPartyModel.mean_mv]

private theorem moveSub_moveSub_inv {A : Host} (g : GG) (S : A.M.Sub Unit) : A.mvS g (A.mvS g⁻¹ S) = S := by
  simp only [Host.mvS]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem indexBoundOf : IndexBoundOf := by
  intro A C J c eU eL eg q Λ p g x x' S K tw hS hK hp hJ hc hx' hU hL hg
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have hSS : A.mvS g (A.mvS g⁻¹ S) = S := moveSub_moveSub_inv g S
  have hwS' : A.Word (A.mvS g⁻¹ S) := hS.act g⁻¹
  have t4 := (tw.super q p S K hS hK).2
  have uSup := hU (S ⊔ K) (Or.inl rfl)
  have uInf := hU (S ⊓ K) (Or.inr rfl)
  have lK := hL K
  have lS' := hL (A.mvS g⁻¹ S)
  have t1p := (tw.inv q g p).1 _ hwS'
  have t1Λ := (tw.inv q g Λ).1 _ hwS'
  rw [hSS] at t1p t1Λ
  have hgp : (A.pl q).vol (g • p) = 0 := by rw [(A.vol_smul q g p).1]; exact hp
  have t2 := (tw.lip q (g • p) p hgp hp).1 S
  have t2' := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, ip (Fil.ind T).ctr x.ctr = ip (Fil.ind T) x - val T * x.mean := fun T => by
    rw [Fil.inner_centered_centered hm, Fil.mean_ind]
  have eS' : ip (Fil.ind (A.mvS g⁻¹ S)).ctr x.ctr = ip (Fil.ind S) (g • x) - val S * x.mean := by
    rw [← A.toLeveledPartitionPartyModel.inner_move_move₃ g, move_center_comm, move_center_comm, mv_ind_eq, hSS, Fil.inner_centered_centered hm, Fil.mean_ind,
      A.toLeveledPartitionPartyModel.mean_mv]
    rfl
  have emb1 := Fil.inner_ind_sub_le_mul_val_sub (le_sup_right : K ≤ S ⊔ K) hc
  have emb2 := Fil.mul_val_sub_le_ip_ind_sub (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := product_sub_product_le (Fil.ind S) x' x
  have n2 := product_sub_product_le (Fil.ind (S ⊓ K)) x x'
  have n3 := product_sub_product_le (Fil.ind S) x (g • x)
  have b1 := AbcFoundations.JetTheory.LeaveOne.nrm_ind_le hm S
  have b2 := AbcFoundations.JetTheory.LeaveOne.nrm_ind_le hm (S ⊓ K)
  have d1 : nrm (Fil.ind S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1
  have d2 : nrm (Fil.ind (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2
  have d3 : nrm (Fil.ind S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1
  have hmod : val (S ⊔ K) * x.mean + val (S ⊓ K) * x.mean = val S * x.mean + val K * x.mean := by
    rw [← add_mul, ← add_mul, ValLat.modular]
  have hrel := ValLat.rel_eq_sup S K
  have hB : ip (Fil.ind (S ⊔ K)).ctr x.ctr + ip (Fil.ind (S ⊓ K)).ctr x.ctr - ip (Fil.ind K).ctr x.ctr -
      ip (Fil.ind (A.mvS g⁻¹ S)).ctr x.ctr ≤ c * ValLat.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, eS', hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJ
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
