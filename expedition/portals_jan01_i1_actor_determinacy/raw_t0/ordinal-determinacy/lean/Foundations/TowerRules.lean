import Foundations.TowerClosure

/-! Intersection gives a least sample closed under the selected outputs.
This yields a club of traces on any smaller support. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

theorem family_hulls (m : ModelsZFC M) (hu : U ∈ M) (hd : D ∈ CountableIn M U)
    (hf : F ∈ M) (u : UniqueValues F) : Hulls M U (family M U D F) := by
  let H := family M U D F
  have cl := family_club m hu hd hf u
  refine ⟨cl,?_⟩
  intro a ha
  obtain ⟨b,hb,l⟩ := cl.cofinal _ ha
  let B := b.sep fun x => ∀ c ∈ H, (∀ y ∈ a, y ∈ c) → x ∈ c
  have hB : B ∈ M := by
    have q : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ c ∈ v (some 0), (∀ y ∈ v (some 1), y ∈ c) → v none ∈ c) := by firstOrder
    exact q.sep m.1 (m.1.trans _ cl.member hb) ![H,a]
      (by intro i; fin_cases i; exact cl.member; exact (countable_parts ha).1)
  have r : B ⊆ b := sep_subset
  have d := count_subset m.1 (cl.domain hb) hB r
    (show B ⊆ U from fun _ e => (countable_parts (cl.domain hb)).2 (r e))
  refine ⟨B,mem_sep.mpr ⟨d,?_,fun _ e => e,?_⟩,fun x h => mem_sep.mpr ⟨l h,fun _ _ t => t _ h⟩,
    fun _ h t _ e => (mem_sep.mp e).2 _ h t⟩
  · intro x hx
    have t (c) (hc : c ∈ H) := (mem_sep.mp hc).2.1 x hx
    exact mem_sep.mpr ⟨t _ hb,fun _ hc _ => t _ hc⟩
  intro x hx y hy p hp e c hc k z hz
  have w (a') (h : a' ∈ H) (j : ∀ w ∈ a, w ∈ a') :=
    (mem_sep.mp h).2.2.2 x ((mem_sep.mp hx).2 _ h j) y ((mem_sep.mp hy).2 _ h j) p hp e c hc k z hz
  exact mem_sep.mpr ⟨w _ hb (fun _ t => l t),w⟩

def Responds (V S a : Z) :=
  ∀ x ∈ a, ∀ y ∈ a, ∃ b ∈ V, pair (pair x y) b ∈ S ∧ b ⊆ a

theorem witnesses (m : ModelsZFC M) (hu : U ∈ M) (hd : D ∈ CountableIn M U) (hs : S ∈ M)
    (total : ∀ x ∈ U, ∀ y ∈ U, ∃ b ∈ CountableIn M U, pair (pair x y) b ∈ S) :
    ∃ H, Hulls M U H ∧ ∀ a ∈ H, D ⊆ a ∧ Responds (CountableIn M U) S a := by
  obtain ⟨F,hf,f,s⟩ := Omega.select m (m.1.product hu hu) (countable_in m.1 hu) hs (by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
    exact total _ hx _ hy)
  have l := family_hulls m hu hd hf (isFunc_unique f)
  refine ⟨_,l,?_⟩
  intro a ha
  obtain ⟨w,t,h⟩ := mem_sep.mp ha
  have r := (countable_parts w).2
  refine ⟨fun {_} => t _,?_⟩
  intro x hx y hy
  have p := pair_mem_prod.mpr ⟨r hx,r hy⟩
  obtain ⟨b,k,_⟩ := f.2 _ p
  have v := (pair_mem_prod.mp (f.1 k)).2
  exact ⟨_,v,s k,fun {_} => h.2 _ hx _ hy _ (m.1.trans _ (m.1.product hu hu) p) rfl _ v k _⟩

theorem projected (m : ModelsZFC M) (hx : X ∈ M) (hu : U ∈ M) (sub : X ⊆ U)
    (hd : D ∈ CountableIn M U) (hs : S ∈ M)
    (total : ∀ x ∈ U, ∀ y ∈ U, ∃ b ∈ CountableIn M U, pair (pair x y) b ∈ S) :
    ∃ C, ClosedUnbounded M X C ∧ ∀ a ∈ C,
      ∃ z ∈ CountableIn M U, D ⊆ z ∧ Responds (CountableIn M U) S z ∧ a = z ∩ X := by
  obtain ⟨H,h,q⟩ := witnesses m hu hd hs total
  refine ⟨_,h.project m hx sub,?_⟩
  intro a ha
  obtain ⟨z,hz,t⟩ := (mem_sep.mp ha).2
  exact ⟨_,h.domain hz,(q _ hz).1,(q _ hz).2,t.unique trace⟩

end
end UniversalDet.Foundations.Tower
