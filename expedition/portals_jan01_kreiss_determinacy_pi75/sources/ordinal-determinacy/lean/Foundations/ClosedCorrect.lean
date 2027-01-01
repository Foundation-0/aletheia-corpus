import Foundations.HigherFixed

/-! Countably closed forcing is stationary correct on every old
support smaller than the given ordinary tower. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
open Persist

theorem force_club (b : Forcing.Base D P R) (ht : IsTop P R t) (gen : Generic D P R g)
    (hx : X ∈ D) (ha : A ∈ D) (h : OnClub (extension D g) X A) :
    ∃ p ∈ g, ∀ w, Generic D P R w → p ∈ w → OnClub (extension D w) X A := by
  let F := fun W (_ _ : Z) (v : Fin 3 → Z) => ClubCode.Contains W (v 0) (v 1) (v 2)
  have c : Expressible (fun W (v : Option (Option (Fin 3)) → Z) =>
      F W (v none) (v (some none)) (fun i => v (some (some i)))) :=
    ClubCode.contains_code (some (some 0)) (some (some 1)) (some (some 2))
  have hv : InModel D ![omegaZ,X,A] := by
    intro i; fin_cases i; exact b.model.omega_mem; exact hx; exact ha
  obtain ⟨p,hp,a⟩ := pair_truth (F := F) b ht gen c ha ha hv
    ((ClubCode.contains (b.zf gen) (b.ground gen hx)).mpr h)
  exact ⟨p,hp,fun w gw k => (ClubCode.contains (b.zf gw) (b.ground gw hx)).mp (a w gw k)⟩

theorem total_correct (d : ModelsZFC D) (cnt : (D : Set Z).Countable)
    (lim : IsSuccLimit δ) (s : OrdinaryTower D δ)
    (b : Forcing.Base D P R) (ht : IsTop P R t)
    (cl : Persist.Total D P R) (lt : P.rank < δ) (gen : Generic D P R g) :
    StationaryBelow D (extension D g) δ := by
  intro X hx low A ha sub club
  obtain ⟨p,hp,a⟩ := force_club b ht gen hx ha club
  apply s.criterion _ hx low _ ha sub
  intro k
  let j := s.images k
  have n := target_model d j
  have base := map_base b j n.1
  have count : (j.target : Set Z).Countable :=
    (extension_countable cnt (s.filters k)).mono (fun _ h => s.target k h)
  obtain ⟨q,mq,r⟩ := cl.masters δ lim lt s k p (gen.cond _ hp)
  have gg := ground_generic b n.1 mq
  obtain ⟨C,c,h⟩ := a _ gg (mem_sep.mpr ⟨gen.cond _ hp,r⟩)
  obtain ⟨w,gw,qw⟩ := base.through count mq.1
  obtain ⟨l,u,_⟩ := master_image d b cl lim s k mq gw qw
  have e := map_subset u.model l c.member (u.sub ha) h (u.club hx low c)
  rwa [u.fix _ ha,same_seed d.1 u.fix hx] at e

end
end UniversalDet.Foundations.Sealing
