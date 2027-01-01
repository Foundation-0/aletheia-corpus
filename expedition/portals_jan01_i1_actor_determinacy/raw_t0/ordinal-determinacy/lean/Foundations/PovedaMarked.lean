import Foundations.PovedaCover

/-! A large sample is required to contain a fixed countable set.
The requirement keeps the order closed under increasing unions and
lets every sample be lifted to a preselected stable club. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def marked (P D : Z) := P.sep fun a => ∀ z ∈ D, z ∈ a

theorem marked_mem (m : ModelsZF M) (hp : P ∈ M) (hd : D ∈ M) : marked P D ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
    ∀ z ∈ v (some 0), z ∈ v none) := by firstOrder
  exact c.sep m hp ![D] (by intro i; fin_cases i; exact hd)

theorem marked_club (s : Stage M K W) (hu : U ∈ W) (c : ClosedUnbounded M U P)
    (hd : D ∈ CountableIn M U) : ClosedUnbounded M U (marked P D) := by
  have u : U ⊆ W := fun _ r => s.large.trans _ hu r
  have m := s.model
  refine ⟨marked_mem m.1 c.member (countable_parts hd).1,fun _ e => c.domain (mem_sep.mp e).1,?_,?_⟩
  · intro a ha
    obtain ⟨C,k,t⟩ := (s.contains (count_mono hd u)).and s (s.maintain hu c)
    obtain ⟨b,hb,l⟩ := k.cofinal _ (count_mono ha u)
    obtain ⟨r,e⟩ := t _ hb
    exact ⟨_,mem_sep.mpr ⟨e,fun _ q => mem_inter.mpr ⟨r q,(countable_parts hd).2 q⟩⟩,
      fun _ q => mem_inter.mpr ⟨l q,(countable_parts ha).2 q⟩⟩
  intro v hv k inc
  exact mem_sep.mpr ⟨c.closed _ hv (fun i => (mem_sep.mp (k i)).1) inc,
    fun _ q => chain_iff.mpr ⟨0,(mem_sep.mp (k 0)).2 _ q⟩⟩

theorem mark (s : Stage M K W) (unb : UnboundedSupercompacts M)
    (hu : U ∈ W) (u : Levels M U) (c : ClosedUnbounded M W C) :
    ∃ P, ClosedUnbounded M U P ∧ P ⊆ samples M U ∧
      (∀ a ∈ P, ∃ b ∈ C, a = b ∩ U) ∧ ∀ a ∈ P, ∀ b ∈ samples M U, a ⊆ b → b ∈ P := by
  have m := s.model
  obtain ⟨T,t,l⟩ := club_project m u.member s.member (fun _ r => s.large.trans _ hu r) c
  obtain ⟨D,hd,k⟩ := control m unb u t
  refine ⟨_,marked_club s hu (samples_club m u) hd,sep_subset,?_,?_⟩
  · intro a ha
    obtain ⟨h,d⟩ := mem_sep.mp ha
    exact l _ (k _ (mem_sep.mp h).1 (mem_sep.mp h).2 (fun _ p => d _ p))
  intro a ha b hb s
  exact mem_sep.mpr ⟨hb,fun _ e => s ((mem_sep.mp ha).2 _ e)⟩

end
end UniversalDet.Foundations.Poveda
