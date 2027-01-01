import Continuum.DirectedSupport
namespace CanonicalContinuum.Directed
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Forcing
open UniversalDet.Iteration UniversalDet.Iteration.Frame
variable {P : Type*} [Preorder P] {T : Iteration.Frame UniversalDet.Ord P Z Z}
    {M V W H G F A Q S R : Z} {C : Frame.Coding M T} {a : Alphabet C}
    {i j κ η ρ : UniversalDet.Ord} {g : Set P}
    {t : P} {u : Set.Iio ρ → P}
local notation "I" => ρ.toZFSet

theorem active (A : T.Presentation)
    (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hg : g ∈ T.worlds) (ne : g.Nonempty) :
    T.active 0 (guards t u) g = Set.range u := by
  obtain ⟨p,hp⟩ := ne
  have h := (A.filter g hg).up hp (A.proj_le (show (0 : Ord) ≤ T.endPt from bot_le) p)
  rw [zero_fix A top tail] at h
  ext q
  constructor
  · rintro ⟨_,k,_⟩
    exact k.2
  · exact fun z => ⟨t,⟨rfl,z⟩,(zero_fix A top tail t).symm ▸ h⟩

theorem literal_list (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (worlds : Frame.Tower C) (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (short : ∀ h ∈ C.cuts, ρ < h)
    (big : ∀ j, ∀ hj : j < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
      ρ < (worlds.atCut j hj g hg).row.κ)
    (r : I ∈ M) (hf : F ∈ M) (fn : IsFunc I C.poset F)
    (code : ∀ n : Set.Iio ρ, pair n.val.toZFSet (C.code (u n)) ∈ F)
    (down : ∀ n j, ∃ k, u k ≤ u n ∧ u k ≤ u j) :
    ∃ p ∈ C.poset, BelowList I C.poset a.relation F p := by
  let v := T.merge 0 t (guards t u)
  have nat := native A m a top tail short r hf fn code
  have base : ∀ s p, (s,p) ∈ guards t u → T.proj 0 s ≤ T.proj 0 p := by
    intro s p _
    rw [zero_fix A top tail,zero_fix A top tail]
  have leg : T.legal T.endPt v := by
    apply merge_legal A (show (0 : UniversalDet.Ord) ≤ T.endPt from bot_le) nat base
    · intro j _ hj g hg hr _ hit
      apply directed_agree A hj hg hit
      rw [active A top tail hg ⟨_,hr⟩]
      rintro _ ⟨n,rfl⟩ _ ⟨k,rfl⟩
      obtain ⟨x,l,d⟩ := down n k
      exact ⟨_,⟨x,rfl⟩,l,d⟩
    · intro j _ hj g hg hr _ sm
      let w := worlds.atCut j hj g hg
      apply w.row.biUnion _ _ _ sm
      rw [active A top tail hg ⟨_,hr⟩,show
        (fun p => domain (T.entries p j g)) '' Set.range u =
        Set.range (fun i => domain (T.entries (u i) j g)) from by
          ext y
          exact ⟨by rintro ⟨_,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩,
            by rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩⟩]
      exact list_indexed (u := fun _ => u) w.row.model w.row.inside
        (domainsAt a A w.row.model w.extendsGround w.generic hj)
        (big j hj g hg) ⟨F,w.extendsGround hf,fn,code⟩
  let q := T.stem T.endPt v
  refine ⟨_,a.contains q,?_⟩
  intro i hi x _ z
  obtain ⟨n,hn,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  let j : Set.Iio ρ := ⟨n,hn⟩
  have tag : (t,u j) ∈ guards t u := ⟨rfl,j,rfl⟩
  have h : q ≤ T.proj 0 t := by
    have k := A.proj_le (show (0 : UniversalDet.Ord) ≤ T.endPt from bot_le) q
    rwa [zero_fix A top tail q,← zero_fix A top tail t] at k
  have l := literal A bot_le le_rfl (nat _ le_rfl) leg tag (base _ _ tag)
    (show q ≤ T.stem T.endPt v from le_rfl) h
  rw [A.last] at l
  rw [isFunc_unique fn z (code j)]
  exact (a.relates_code _ _).mpr l

end
end CanonicalContinuum.Directed
