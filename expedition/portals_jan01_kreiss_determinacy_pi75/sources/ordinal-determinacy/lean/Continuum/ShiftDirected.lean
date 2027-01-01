import Continuum.ShiftPair
import Continuum.CutConditions

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord

/- The directed union lemma of DirectedMerge and DirectedRows
   with the bound supplied separately at each row. -/
open CanonicalContinuum.Directed UniversalDet.Search.Code UniversalDet.Forcing
variable {P : Type*} [Preorder P] {T : Iteration.Frame UniversalDet.Ord P Z Z}
    {M V W H G F A Q S R : Z} {C : Frame.Coding M T} {a : Alphabet C}
    {i j κ η ρ : UniversalDet.Ord} {g : Set P}
    {t : P} {u : Set.Iio ρ → P}
local notation "I" => ρ.toZFSet

theorem literal_list (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (worlds : Bundle C) (top : ∀ i < T.endPt, T.read t i = ∅)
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
theorem directed (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (worlds : Bundle C) (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (short : ∀ h ∈ C.cuts, ρ < h)
    (big : ∀ j, ∀ hj : j < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
      ρ < (worlds.atCut j hj g hg).row.κ)
    (r : I ∈ M) : Closed M C.poset a.relation ρ := by
  intro F hf fn linked
  have get (n : Set.Iio ρ) : ∃ p, pair n.val.toZFSet (C.code p) ∈ F := by
    obtain ⟨x,h,_⟩ := fn.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr n.property)
    obtain ⟨p,rfl⟩ := C.range _ (pair_mem_prod.mp (fn.1 h)).2
    exact ⟨p,h⟩
  choose u code using get
  refine literal_list A m a worlds top tail short big r hf fn code ?_
  intro i j
  obtain ⟨k,hk,z,_,e,l,w⟩ := linked _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property)
    _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr j.property)
    _ (a.contains _) _ (a.contains _) (code i) (code j)
  obtain ⟨d,k',rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  let n : Set.Iio ρ := ⟨d,k'⟩
  obtain rfl := isFunc_unique fn e (code n)
  exact ⟨n,(a.relates_code _ _).mp l,(a.relates_code _ _).mp w⟩

end
end CanonicalContinuum.Flat.Shift
