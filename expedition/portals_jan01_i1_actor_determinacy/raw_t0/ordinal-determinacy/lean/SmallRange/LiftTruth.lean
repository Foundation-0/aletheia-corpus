import SmallRange.Witness

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- Translate the given truth test to the section over the named set of reals in the extension. -/

abbrev Columns (ι : Type) := Option (Option (Option ι))

theorem section_expr (φ : Form (Option ι)) :
    Expressible fun M (v : Columns ι → Z) =>
      Holds (Construct.sectionL M (v none) (v (some none))) φ
        (v ∘ some ∘ some) :=
  Block.change (Construct.truth_code (erase φ) none (some none) (some ∘ some))
    fun _ _ => erase_eq _ _ _ _

def inSection (φ : Form (Option ι)) : Form (Columns ι) := (section_expr φ).choose

def names (P T t y : Z) (v : ι → Z) : Columns ι → Z :=
  bindVar (allReals P T t) (bindVar (check t ∅) (check t ∘ bindVar y v))

theorem names_mem (o : Base H P R) (top : Forcing.IsTop P R t) (h : T ∈ H)
    (b : y ∈ H) {v : ι → Z} (u : InModel H v) : InModel H (names P T t y v) := by
  have a := o.point top.1
  have m := o.model
  refine InModel.cons (InModel.cons ?_ (check_mem m a m.empty))
    (all_mem m a o.order.conditions h)
  intro i
  exact check_mem m a (u.cons b i)

theorem lift_truth (d : ModelsZF D) (a : A ∈ D)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : Base (L D A) P R) (top : Forcing.IsTop P R t)
    (j : Generic (L D A) P R g) (r : val g (allReals P T t) = Cantor D)
    (φ : Form (Option ι)) {v : ι → Z} (u : InModel (L D A) (names P T t y v)) :
    Holds (extension (L D A) g) (inSection φ) (val g ∘ names P T t y v) ↔
      Holds D φ (bindVar y v) := by
  have m := o.zf j
  have h : InModel (extension (L D A) g) (val g ∘ names P T t y v) := fun i =>
    (eval_extension _ _ _).mpr ⟨_,u i,rfl⟩
  refine ((section_expr φ).choose_spec _ m.trans (fun _ => False) _ h).trans ?_
  have b : Cantor D ∈ extension (L D A) g := (eval_extension _ _ _).mpr ⟨_,u none,r⟩
  change Holds (Construct.sectionL _ (val g (allReals P T t)) (val g (check t ∅))) φ
    (val g ∘ check t ∘ bindVar y v) ↔ _
  rw [r,val_check (top.member j),same_section d a closed o j b]
  rw [show val g ∘ check t ∘ bindVar y v = bindVar y v from
    funext fun i => val_check (top.member j) _]

theorem forcing_iff [Fintype ι] (d : ModelsZF D) (ct : (D : Set Z).Countable) (a : A ∈ D)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : Base (L D A) P R) (top : Forcing.IsTop P R t)
    (h : T ∈ L D A) (w : Tickets D (L D A) P R T B)
    (b : y ∈ L D A) (φ : Form (Option ι)) {v : ι → Z} (u : InModel (L D A) v) :
    Holds D φ (bindVar y v) ↔
      ∃ p ∈ P, forces (L D A) P R p (inSection φ) (names P T t y v) := by
  have l := names_mem o top h b u
  have f := fun p (q : p ∈ P) => w.through d ct (Construct.subset _ _ _) top q
  constructor
  · intro z
    obtain ⟨g,j,_,r⟩ := f _ top.1
    obtain ⟨p,e,c⟩ := (o.truth j _ _ l).mp ((lift_truth d a closed o top j r φ l).mpr z)
    exact ⟨p,j.cond _ e,c⟩
  rintro ⟨p,q,c⟩
  obtain ⟨g,j,e,r⟩ := f _ q
  exact (lift_truth d a closed o top j r φ l).mp (o.sound j e _ _ l c)

end
end VerificationMaster.SmallRange.Prefix
