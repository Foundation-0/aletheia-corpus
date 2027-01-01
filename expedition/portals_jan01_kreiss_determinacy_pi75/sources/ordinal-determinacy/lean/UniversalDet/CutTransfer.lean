import UniversalDet.UnionTruth
import UniversalDet.ZFCUp
import UniversalDet.IterationTransport

/-! A good cut and the full order, with their respective exterior generics.
Once the cut is ZFC and has the advertised name bound, both elementarity
and equality with an actual rank of the final model are conclusions. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Order Search.Code Iteration
variable {U D W V M N G g P R A S : Z} {s : Presentation} {b : Ord}

theorem extension_transitive (m : M.IsTransitive) (ext : Evaluates M W G) :
    W.IsTransitive := by
  intro x hx y hy
  obtain ⟨t,ht,rfl⟩ := (ext _).mp hx
  obtain ⟨u,hu,_,_,_,k⟩ := (mem_val_ground m ht).mp hy
  exact (ext _).mpr ⟨u,hu,k⟩

theorem val_restrict (m : M.IsTransitive) (agree : ∀ p ∈ M, p ∈ g ↔ p ∈ G)
    (t : Z) (ht : t ∈ M) : val g t = val G t := by
  induction t using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h t ih =>
    ext z
    rw [mem_val_ground m ht,mem_val_ground m ht]
    constructor
    · rintro ⟨u,hu,p,hp,k,rfl⟩
      exact ⟨u,hu,p,(agree p (snd_in m (m _ ht k))).mp hp,k,(ih u (first_lower k) hu).symm⟩
    · rintro ⟨u,hu,p,hp,k,rfl⟩
      exact ⟨u,hu,p,(agree p (snd_in m (m _ ht k))).mpr hp,k,ih u (first_lower k) hu⟩

theorem elementary_union (e : Elementary (fun _ => False) M N id)
    (m : M.IsTransitive) (hg : g ⊆ M) (agree : ∀ p ∈ M, p ∈ g ↔ p ∈ G)
    {F : UniformForcing} (lo : Interprets F M V g) (hi : Interprets F N W G)
    (names : Evaluates M V g) (whole : Evaluates N W G) :
    Elementary (fun _ => False) V W id := by
  have eq := val_restrict m agree
  have sub : V ⊆ W := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (names x).mp hx
    exact (whole _).mpr ⟨t,e.maps ht,(eq t ht).symm⟩
  exact chain sub e hg (fun _ hp => (agree _ (hg hp)).mp hp) lo hi names eq

theorem cut_eq (e : Elementary (fun _ => False) (rankIn V b) W id)
    (m : ModelsZF (rankIn V b)) (w : W.IsTransitive) (lim : IsSuccLimit b)
    (ord : ∀ a < b, a.toZFSet ∈ V) : rankIn V b = rankIn W b := by
  ext x
  constructor
  · exact fun h => rankIn_iff.mpr ⟨e.maps h,(rankIn_iff.mp h).2⟩
  · intro hx
    obtain ⟨hw,hr⟩ := rankIn_iff.mp hx
    have hs := lim.succ_lt hr
    have ha := rankIn_iff.mpr ⟨ord _ hs,(Ordinal.rank_toZFSet _).trans_lt hs⟩
    have eq := map_rankIn e m w ha
    simp only [id_eq,Ordinal.rank_toZFSet] at eq
    have h : x ∈ rankIn W (succ x.rank) := rankIn_iff.mpr ⟨hw,lt_succ _⟩
    rw [← eq] at h
    exact (rankIn_iff.mp h).1

/-- Generic set-order data in the exterior and the defining formulas
inside D. Both inputs may be used at any of the cuts. -/
structure Presented (s : Presentation) (U D G P R : Z) : Prop where
  trans : U.IsTransitive
  sep : Separates U
  ground : D ∈ U
  order : GroundOrder U P R
  generic : Generic U P R G
  union : UnionOrder s D P R

theorem Presented.truth (u : Presented s U D G P R) (ev : Evaluates D W G) :
    Interprets s.code.uniform D W G :=
  u.union.truth u.trans u.sep u.ground u.order u.generic ev

theorem good_cut (u : Presented s U D G P R) (v : Presented s U (rankIn D b) g A S)
    (e : Elementary (fun _ => False) (rankIn D b) D id)
    (agree : ∀ p ∈ rankIn D b, p ∈ g ↔ p ∈ G)
    (names : Evaluates (rankIn D b) (rankIn V b) g) (whole : Evaluates D W G)
    (m : ModelsZFC (rankIn V b)) (lim : IsSuccLimit b)
    (ord : ∀ a < b, a.toZFSet ∈ V) :
    ModelsZFC W ∧ rankIn V b = rankIn W b ∧
    Elementary (fun _ => False) (rankIn W b) W id ∧
    CutSemantics s.code.uniform D g W b := by
  have tr := extension_transitive u.union.model.trans whole
  have t : Interprets s.code.uniform (rankIn D b) (rankIn V b) g := v.truth names
  have h := elementary_union (F := s.code.uniform) e v.union.model.trans
    (fun _ hp => v.union.small (v.generic.cond _ hp)) agree t (u.truth whole) names whole
  have eq := cut_eq h m.1 tr lim ord
  refine ⟨h.zfc_up m tr,eq,?_,?_⟩
  · rwa [← eq]
  · constructor
    · rwa [← eq]
    · rwa [← eq]
end
end UniversalDet.Forcing
