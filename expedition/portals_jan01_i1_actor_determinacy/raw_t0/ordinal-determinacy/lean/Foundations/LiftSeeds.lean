import Foundations.MasterFilter

/-! Lifts through a master agree on arbitrary ground parameters,
including arbitrary supports and their countable subsets. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

theorem check_natural (m : ModelsZF M) (j : Image M) (n : ModelsZF j.target)
    (hp : p ∈ M) (hx : X ∈ M) : j.map (check p X) = check (j.map p) (j.map X) := by
  have a := check_mem m hp hx
  have t := (trace_code collects_code (0 : Fin 3) 1 2).transfer j.elem m.trans n.trans
    ![p,X,check p X] (by intro i; fin_cases i; exact hp; exact hx; exact a)
  exact (check_iff n (j.elem.maps hp) (j.elem.maps hx) (j.elem.maps a)).mp
    (t.mp ((check_iff m hp hx a).mpr rfl))

variable {j : Image M}

theorem lift_image (d : SetLift M j.target P R g h j.map) :
    ∃ l : Image (extension M g), l.target = extension j.target h ∧
      (∀ x ∈ M, l.map x = j.map x) ∧ ∀ t ∈ M, l.map (val g t) = val h (j.map t) := by
  obtain ⟨l,e,w⟩ := d.lift
  obtain ⟨p,hp⟩ := d.generic.nonempty
  have m := d.src.model
  have fix : ∀ x ∈ M, l x = j.map x := by
    intro x hx
    have a := d.src.point (d.generic.cond p hp)
    have t := w _ (check_mem m a hx)
    rwa [val_check hp,check_natural m j d.tgt.model a hx,val_check (d.hits p hp)] at t
  exact ⟨⟨_,(d.tgt.zf d.larger).trans,l,e,
    fun i => (fix _ (m.trans _ m.omega_mem (natZ_in_omega i))).trans (j.nat i),
    (fix _ m.omega_mem).trans j.omega⟩,rfl,fix,w⟩

theorem same_seed {l : Image V} (m : ModelsZF M) (fix : ∀ x ∈ M, l.map x = j.map x)
    (hx : X ∈ M) : imageSupport l.map X = imageSupport j.map X := by
  unfold imageSupport
  congr 1
  funext i
  exact fix _ (m.trans _ hx i.property)

theorem seed_lifted (m : ModelsZF M) (s : OrdinaryTower M δ) (k : s.Index)
    (l : Image V) (fix : ∀ x ∈ M, l.map x = (s.images k).map x)
    (sub : (s.images k).target ⊆ l.target) (hx : X ∈ M) (lt : X.rank < δ) :
    imageSupport l.map X ∈ CountableIn l.target (l.map X) := by
  rw [same_seed m fix hx,fix X hx]
  have a := seed_count s k hx lt
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (countable_parts a).2,
    sub (countable_parts a).1⟩,?_⟩
  rcases countTest a with no|⟨f,hf,k⟩
  · exact .inl no
  exact .inr ⟨f,sub hf,k⟩

theorem seed_part (m : ModelsZF M) (j : Image M)
    (hx : X ∈ M) (hy : Y ∈ M) (sub : X ⊆ Y) :
    imageSupport j.map X = imageSupport j.map Y ∩ j.map X := by
  ext z
  rw [mem_inter]
  constructor
  · intro h
    refine ⟨?_,seed_in m j hx h⟩
    obtain ⟨u,rfl⟩ := mem_range.mp h
    exact mem_range.mpr ⟨⟨_,sub u.property⟩,rfl⟩
  rintro ⟨k,t⟩
  obtain ⟨u,rfl⟩ := mem_range.mp k
  exact mem_range.mpr ⟨⟨_,(j.elem.mem (m.trans _ hy u.property) hx).mpr t⟩,rfl⟩

end
end UniversalDet.Foundations.Persist
