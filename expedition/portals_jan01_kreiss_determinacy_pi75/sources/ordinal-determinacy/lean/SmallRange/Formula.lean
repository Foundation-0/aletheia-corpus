import SmallRange.Law

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

namespace Test
def Empty (x : Z) := ∀ z ∈ x, ¬ z = z

theorem empty_iff : Empty x ↔ x = ∅ := by
  constructor
  · intro h
    ext z
    exact iff_of_false (fun k => h z k rfl) (notMem_empty _)
  rintro rfl _ h
  exact (notMem_empty _ h).elim

def Image (M I F Y : Z) := ∀ y ∈ M, y ∈ Y ↔ ∃ i ∈ I, pair i y ∈ F

theorem image_iff (m : ModelsZF M) (a : X ∈ M) (h : Y ∈ M) (f : IsFunc I X F) :
    Image M I F Y ↔ Y = im I (ev F) := by
  constructor
  · intro p
    ext y
    rw [im_iff]
    constructor
    · intro t
      obtain ⟨i,l,v⟩ := (p _ (m.trans _ h t)).mp t
      exact ⟨i,l,ev_eq (isFunc_iff.mp f).2.1 v⟩
    rintro ⟨i,t,rfl⟩
    exact (p _ (m.trans _ a (value f t))).mpr ⟨i,t,entry f t⟩
  rintro rfl y _
  rw [im_iff]
  refine ⟨?_,fun ⟨i,t,p⟩ => ⟨_,t,ev_eq (isFunc_iff.mp f).2.1 p⟩⟩
  rintro ⟨i,t,rfl⟩
  exact ⟨i,t,entry f t⟩

def Row (M I K X F : Z) := IsFunc I X F ∧ (Empty K ∨
  ∃ b ∈ K, ∃ Y ∈ M, Image M I F Y ∧ List M b Y)

theorem row_iff (m : ModelsZF M) (i : I ∈ M) (k : K ∈ M) (a : X ∈ M) (d : F ∈ M) :
    Row M I K X F ↔ F ∈ rows M I K X := by
  constructor
  · rintro ⟨f,s⟩
    refine mem_sep.mpr ⟨mem_powers.mpr ⟨d,f.1⟩,f,?_⟩
    rcases s with l|⟨b,t,Y,h,e,v⟩
    · exact .inl (empty_iff.mp l)
    obtain rfl := (image_iff m a h f).mp e
    exact .inr ⟨b,t,(list_iff m (m.trans _ k t) h).mp v⟩
  intro t
  obtain ⟨_,f,l⟩ := mem_sep.mp t
  have y := im_mem m i (show Fn M (ev F) by model)
  refine ⟨f,?_⟩
  rcases l with e|⟨b,h,v⟩
  · exact .inl (empty_iff.mpr e)
  exact .inr ⟨b,h,_,y,(image_iff m a y f).mpr rfl,(list_iff m (m.trans _ k h) y).mpr v⟩

def RowSet (M I K X S : Z) := ∀ F ∈ M, F ∈ S ↔ Row M I K X F

theorem set_iff (m : ModelsZF M) (i : I ∈ M) (k : K ∈ M) (a : X ∈ M) (s : S ∈ M) :
    RowSet M I K X S ↔ S = rows M I K X := by
  constructor
  · intro p
    ext F
    exact ⟨fun h => (row_iff m i k a (m.trans _ s h)).mp ((p _ (m.trans _ s h)).mp h),
      fun h => (p _ (row_rep m a h).old).mpr ((row_iff m i k a (row_rep m a h).old).mpr h)⟩
  rintro rfl F h
  exact (row_iff m i k a h).symm

def Less (U X F G : Z) := ∃ A ∈ U, ∀ i ∈ A, ∃ x ∈ X, ∃ y ∈ X,
  pair i x ∈ F ∧ pair i y ∈ G ∧ x ∈ y

theorem less_iff (u : IsMeasure M I U) (f : F ∈ rows M I K X) (g : G ∈ rows M I K X) :
    Less U X F G ↔ Below U F G := by
  have p := (mem_sep.mp f).2.1
  have q := (mem_sep.mp g).2.1
  constructor
  · rintro ⟨A,t,v⟩
    refine ⟨A,t,?_⟩
    intro i h
    obtain ⟨x,_,y,_,l,r,b⟩ := v _ h
    rw [ev_eq (isFunc_iff.mp p).2.1 l,ev_eq (isFunc_iff.mp q).2.1 r]
    exact b
  rintro ⟨A,t,v⟩
  refine ⟨A,t,?_⟩
  intro i h
  have a := (u.parts t).2 h
  exact ⟨_,value p a,_,value q a,entry p a,entry q a,v i h⟩

def Labels (U X S Y G : Z) := IsFunc S Y G ∧
  (∀ y ∈ Y, ∃ F ∈ S, pair F y ∈ G) ∧
    ∀ F ∈ S, ∀ y ∈ Y, pair F y ∈ G →
      ∀ x ∈ y, ∃ H ∈ S, Less U X H F ∧ pair H x ∈ G

def Order (U X S Y G : Z) := Labels U X S Y G ∧
    ∀ F ∈ S, ∀ y ∈ Y, pair F y ∈ G →
      ∀ H ∈ S, ∀ x ∈ Y, Less U X H F → pair H x ∈ G → x ∈ y

def Value (M I K U X Y : Z) :=
  ∃ S ∈ M, RowSet M I K X S ∧ ∃ G ∈ M, Order U X S Y G

theorem row_code (i k x s : ι) : Expressible fun M v => RowSet M (v i) (v k) (v x) (v s) := by
  unfold RowSet Row Empty Image List
  firstOrder

theorem less_code (u x f g : ι) : Expressible fun _ v => Less (v u) (v x) (v f) (v g) := by
  unfold Less
  firstOrder

theorem value_code (i k u x y : ι) :
    Expressible fun M v => Value M (v i) (v k) (v u) (v x) (v y) := by
  unfold Value
  apply Expressible.bound
  apply Expressible.conj (row_code _ _ _ _)
  apply Expressible.bound
  unfold Order Labels Less
  firstOrder
end Test

end
end VerificationMaster.SmallRange
