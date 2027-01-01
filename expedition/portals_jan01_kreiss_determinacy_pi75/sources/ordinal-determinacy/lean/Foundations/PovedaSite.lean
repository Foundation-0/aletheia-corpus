import Foundations.PovedaLevels

/-! The simplest site uses every sample closed under pairs and
unique partial evaluation. It exists below each higher supercompact. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def samples (M U : Z) := (CountableIn M U).sep (Basic U)

theorem samples_mem (m : ModelsZF M) (hu : U ∈ M) : samples M U ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) => v (some 0) ∈ v none ∧
      (∀ x ∈ v none, ∀ y ∈ v none, pair x y ∈ v none) ∧
      ∀ f ∈ v none, ∀ x ∈ v none, ∀ y ∈ v (some 1), pair x y ∈ f →
        (∀ z ∈ v (some 1), pair x z ∈ f → z = y) → y ∈ v none) := by firstOrder
  exact c.sep m (countable_in m hu) ![∅,U] (by intro i; fin_cases i; exact m.empty; exact hu)

theorem basic_club (m : ModelsZFC M) (u : Levels M U) :
    HoldsClub M U (Basic U) := by
  let T : Rule3 (Fin 1) := fun _ _ x y z => z = pair x y
  have t : Described3 T := by intro β v x y z; unfold T; firstOrder
  have h : InModel M (fun _ : Fin 1 => U) := fun _ => u.member
  have p := answer_club m u.member t h (fun _ x _ y =>
    ⟨_,u.pairing (pair_mem_prod.mpr ⟨x,y⟩),rfl⟩)
  let E : Rule3 (Fin 1) := fun _ v f x z => (∃ y ∈ v 0, pair x y ∈ f) → pair x z ∈ f
  have e : Described3 E := by intro β v f x z; unfold E; firstOrder
  have q := answer_club m u.member e h (by
    intro f _ x hx
    by_cases k : ∃ y ∈ U, pair x y ∈ f
    · obtain ⟨y,hy,l⟩ := k
      exact ⟨_,hy,fun _ => l⟩
    exact ⟨_,hx,fun l => (k l).elim⟩)
  apply ((contains_on m u.member u.empty).and m u.member (p.and m u.member q)).mono
  rintro a ha ⟨z,r,s⟩
  refine ⟨z,?_,?_⟩
  · intro x hx y hy
    obtain ⟨w,l,b⟩ := r _ hx _ hy
    exact (show w = pair x y from b) ▸ l
  intro f hf x hx y hy a' k
  obtain ⟨w,l,b⟩ := s _ hf _ hx
  exact k _ ((countable_parts ha).2 l) (b ⟨_,hy,a'⟩) ▸ l

theorem samples_club (m : ModelsZFC M) (u : Levels M U) :
    ClosedUnbounded M U (samples M U) := by
  refine ⟨samples_mem m.1 u.member,sep_subset,?_,?_⟩
  · intro a h
    obtain ⟨C,c,w⟩ := basic_club m u
    obtain ⟨b,hb,r⟩ := c.cofinal _ h
    exact ⟨_,mem_sep.mpr ⟨c.domain hb,w _ hb⟩,r⟩
  intro v hv k inc
  have e (i) := (mem_sep.mp (k i)).2
  refine mem_sep.mpr ⟨count_chain m u.member v hv (fun i => (mem_sep.mp (k i)).1),
    chain_iff.mpr ⟨0,(e 0).1⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,a⟩ := chain_iff.mp hx
    obtain ⟨j,b⟩ := chain_iff.mp hy
    exact chain_iff.mpr ⟨_,(e (max i j)).2.1 _ (chain_mono inc (le_max_left i j) a)
      _ (chain_mono inc (le_max_right i j) b)⟩
  intro f hf x hx y hy r s
  obtain ⟨i,a⟩ := chain_iff.mp hf
  obtain ⟨j,b⟩ := chain_iff.mp hx
  exact chain_iff.mpr ⟨_,(e (max i j)).2.2 _ (chain_mono inc (le_max_left i j) a)
    _ (chain_mono inc (le_max_right i j) b) _ hy r s⟩

theorem site_above (m : ModelsZFC M) (sk : SupercompactIn M κ) (l : κ < δ)
    (sc : SupercompactIn M δ) (hx : X ∈ rankIn M δ) :
    ∃ U ∈ rankIn M δ, U.IsTransitive ∧ X ∈ U ∧
      Site M κ U (samples M U) ∧ samples M U ∈ rankIn M δ := by
  have d := Magidor.cut m.1 sc
  have hk := rankIn_iff.mpr ⟨m.1.rank_mem sk.2.1.1,(rankIn_le _ _).trans_lt l⟩
  obtain ⟨B,hb,t,i,k⟩ := d.bound hx hk
  obtain ⟨U,hu,z,s,u⟩ := levels_above m sc hb t (t _ k (Magidor.cut m.1 sk).empty)
  have h := samples_club m u
  have a := countable_in d hu
  rw [← Cross.same d hu] at a
  exact ⟨_,hu,z,s i,⟨u,fun _ w => s (t _ k w),h,fun _ r => (mem_sep.mp r).2⟩,
    Cross.subset_in a h.member h.domain⟩

end
end UniversalDet.Foundations.Poveda
