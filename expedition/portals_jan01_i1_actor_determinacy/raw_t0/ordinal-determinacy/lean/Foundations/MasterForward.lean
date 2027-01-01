import Foundations.MasterData
import Foundations.ClubImage

/-! The forward master condition argument of Lemma 2.27 for forcing
with total master conditions. No choice of a particular generic above the
master matters. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

theorem forward (m : ModelsZFC M) (b : Base M P R) (cl : Total M P R)
    (lim : IsSuccLimit δ) (hx : X ∈ M) (lt : X.rank < δ) (ha : A ∈ M)
    (s : OrdinaryTower M δ) (k : s.Index) (mq : Master M P R (s.images k) q)
    (gen : Generic (s.images k).target ((s.images k).map P) ((s.images k).map R) h)
    (qh : q ∈ h)
    (club : OnClub (extension M (pull P R (s.images k) q)) X
      (val (pull P R (s.images k) q) A)) :
    imageSupport (s.images k).map X ∈ val h ((s.images k).map A) := by
  let j := s.images k
  let G := pull P R j q
  have n := target_model m j
  have l := master_lift b n.1 mq gen qh
  have v := b.zf l.generic
  have w := b.ground l.generic
  obtain ⟨u,e,fix,ev⟩ := lift_image l
  have a : ModelsZFC u.target := e.symm ▸ l.tgt.zfc gen n.2
  have sub : j.target ⊆ u.target := by rw [e]; exact l.tgt.ground gen
  obtain ⟨C,c,inc⟩ := club
  have count := same_countable m.1 w (cl.old b l.generic) hx
  have hc : imageSupport u.map (CountableIn (extension M G) X) ∈ u.target := by
    rw [count]
    exact (countable_parts (seed_lifted m.1 s k u fix sub (countable_in m.1 hx)
      (rank_countable_lt M lim lt))).1
  have seed := club_point v u a (w hx) c hc (seed_lifted m.1 s k u fix sub hx lt)
  have result := map_subset v u c.member ((eval_extension M G _).mpr ⟨_,ha,rfl⟩) inc seed
  rwa [same_seed m.1 fix hx,ev _ ha] at result

theorem transfer_top (b : Base M P R) (j : Image M) (ht : IsTop P R t) :
    IsTop (j.map P) (j.map R) (j.map t) := by
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
      v 2 ∈ v 0 ∧ ∀ p ∈ v 0, pair p (v 2) ∈ v 1) := by firstOrder
  exact (c.transfer j.elem b.model.trans j.trans ![P,R,t] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point ht.1)).mp ht

end
end UniversalDet.Foundations.Persist
