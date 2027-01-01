import Foundations.Support

/-! Clubs on an old support are unchanged by passage between a ZF
rank segment and the full model. No regularity of its height is used. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve
variable {M X A Y C F U G S : Z} {η : Ord}
  (d : ModelsZF (rankIn M η))

theorem subset_in {a b : Z} (hb : b ∈ rankIn M η) (ha : a ∈ M) (k : a ⊆ b) :
    a ∈ rankIn M η :=
  rankIn_iff.mpr ⟨ha,(rank_mono k).trans_lt (rankIn_iff.mp hb).2⟩

include d

theorem old : OldPlays (rankIn M η) M :=
  fun _ hx x h => subset_in (d.product d.omega_mem hx) h (play_isFunc x).1

theorem same (hx : X ∈ rankIn M η) :
    CountableIn M X = CountableIn (rankIn M η) X := same_countable d low (old d) hx

theorem on_club (hx : X ∈ rankIn M η) :
    OnClub (rankIn M η) X A ↔ OnClub M X A := by
  constructor
  · rintro ⟨C,c,k⟩
    exact ⟨C,same_club d (fun _ h => h) low (fun _ _ _ h => h) (old d) hx c (low c.member),k⟩
  rintro ⟨C,c,k⟩
  have h : C ∈ rankIn M η :=
    subset_in (countable_in d hx) c.member ((same d hx) ▸ c.domain)
  exact ⟨C,same_club d low (fun _ h => h) (old d) (fun _ _ _ h => h) hx c h,k⟩

theorem order (s : Bool) (hx : X ∈ rankIn M η) (hu : U ∈ rankIn M η)
    (hf : F ∈ rankIn M η) (hg : G ∈ rankIn M η) :
    GHCode.Cmp s (rankIn M η) omegaZ Y (pair X F) (pair U G) ↔
    OnClub M (X ∪ U) ((CountableIn M (X ∪ U)).sep
      (CompareAt s X (CountableIn M X) F U (CountableIn M U) G Y)) := by
  have hd := d.un hx hu
  rw [← on_club d hd, same d hd, same d hx, same d hu]
  constructor
  · rintro ⟨_,_,_,_,e,_,_,_,_,e',V,hv,v,W,hw,w,D,dm,r,C,hc,c,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
    obtain rfl := ClubCode.unique d hv v
    obtain rfl := ClubCode.unique d hw w
    have eq : D = X ∪ U := by
      ext z
      exact ⟨fun k => mem_union.mpr ((r _ (d.trans _ dm k)).mp k),
        fun k => (r _ (d.trans _ hd k)).mpr (mem_union.mp k)⟩
    subst D
    have l := (ClubCode.club d hd hc).mp c
    exact ⟨_,l,fun {_} h => mem_sep.mpr ⟨l.domain h,t _ h⟩⟩
  rintro ⟨C,c,k⟩
  exact ⟨_,hx,_,hf,rfl,_,hu,_,hg,rfl,_,countable_in d hx,ClubCode.space _ _,
    _,countable_in d hu,ClubCode.space _ _,_,hd,fun _ _ => mem_union,_,c.member,
    (ClubCode.club d hd c.member).mpr c,fun _ h => (mem_sep.mp (k h)).2⟩

theorem chosen (s : Bool) (hx : X ∈ rankIn M η) (hf : F ∈ rankIn M η) :
    GHCode.Chosen s (rankIn M η) omegaZ Y (pair X F) S ↔
    OnClub M X ((CountableIn M X).sep fun a => ∃ x ∈ Y, pair a x ∈ F ∧ sign s x S) := by
  rw [← on_club d hx,same d hx]
  constructor
  · rintro ⟨_,_,_,_,e,C,hc,c,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have l := (ClubCode.club d hx hc).mp c
    exact ⟨_,l,fun {_} h => mem_sep.mpr ⟨l.domain h,t _ h⟩⟩
  rintro ⟨C,c,k⟩
  exact ⟨_,hx,_,hf,rfl,_,c.member,(ClubCode.club d hx c.member).mpr c,
    fun _ h => (mem_sep.mp (k h)).2⟩

end
end UniversalDet.Foundations.Cross
