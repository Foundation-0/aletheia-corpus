import Boundary.Binary
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


def AD (D : Z) := ∀ A, IsPayoff D omegaZ A → WinnerIn D omegaZ A

def prefixEq (n x y : Z) := ∀ i ∈ n, i ∈ x ↔ i ∈ y

def Nowhere (D A : Z) := ∀ n ∈ omegaZ, ∀ x ∈ Cantor D,
  ∃ k ∈ omegaZ, ∃ y ∈ Cantor D, n ⊆ k ∧ prefixEq n x y ∧
    ∀ z ∈ A, ¬ prefixEq k y z

def Meager (D A : Z) :=
  ∃ F ∈ D, IsFunc omegaZ (powers D (Cantor D)) F ∧
    (∀ n ∈ omegaZ, Nowhere D (ev F n)) ∧ ∀ x ∈ A, ∃ n ∈ omegaZ, x ∈ ev F n

/-- Jackson, Determinacy notes, Thm 2.16, and the Baire theorem. -/
def CategoryUnion :=
  ∀ D, ModelsZF D → AD D → ∀ L ∈ D, L.IsOrdinal → ∀ F ∈ D,
    IsFunc L (powers D (Cantor D)) F → (∀ i ∈ L, Meager D (ev F i)) →
    ¬ ∀ x ∈ Cantor D, ∃ i ∈ L, x ∈ ev F i

/-- BP under AD and Pettis (Kechris 9.9) for the Cantor group. -/
def CategoryDifference :=
  ∀ D, ModelsZF D → AD D → ∀ A ∈ powers D (Cantor D), ¬ Meager D A →
    ∃ n ∈ omegaZ, ∀ z ∈ Cantor D, (∀ i ∈ n, i ∉ z) →
      ∃ x ∈ A, ∃ y ∈ A, ∀ i ∈ omegaZ, i ∈ z ↔ diffBit x y i

theorem binary_span (pet : CategoryDifference) (m : ModelsZF D) (ad : AD D)
    (a : A ∈ powers D (Cantor D)) (big : ¬ Meager D A) :
    ∃ n ∈ omegaZ, ∀ z ∈ Cantor D, ∃ x ∈ A, ∃ y ∈ A, tailXor D n x y = z := by
  obtain ⟨n,b,h⟩ := pet D m ad A a big
  obtain ⟨k,rfl⟩ := omegaZ_cases b
  refine ⟨_,b,?_⟩
  intro z hz
  obtain ⟨old,zero,r⟩ := padded m k hz
  obtain ⟨x,hx,y,hy,t⟩ := h _ old zero
  have c := (mem_powers.mp a).1
  refine ⟨_,hx,_,hy,real_ext (tail_real m b (m.trans _ c hx) (m.trans _ c hy)) hz ?_⟩
  intro i
  exact (tail_iff m k i).trans ((t _ (natZ_in_omega _)).symm.trans (r i))

/-- The cover is used only on a single U-large set A. No uniform
choice of category witnesses or selection of representatives. -/
theorem cover_span (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (a : A ∈ U) {f : Z → Z} (hf : Fn D f)
    (sub : ∀ i ∈ I, f i ⊆ Cantor D)
    (large : ∀ x ∈ Cantor D, AE U fun i => x ∈ f i) :
    ∃ i ∈ A, ∃ n ∈ omegaZ, ∀ z ∈ Cantor D, ∃ x ∈ f i, ∃ y ∈ f i, tailXor D n x y = z := by
  obtain ⟨L,hl,ol,G,hg,g,t⟩ := o
  obtain ⟨b,e⟩ := u.nonempty a
  have ha := (u.parts a).1
  have hb := m.trans _ ha e
  classical
  let index := fun j => if ev G j ∈ A then ev G j else b
  have idx (j : Z) : index j ∈ A := by unfold index; split <;> assumption
  let r := fun j => f (index j)
  have old : Fn D r := hf.use (by unfold index; model)
  have alg (j : Z) (l : j ∈ L) : r j ∈ powers D (Cantor D) :=
    mem_powers.mpr ⟨old.val (m.trans _ hl l),sub _ ((u.parts a).2 (idx j))⟩
  have h : ∃ j ∈ L, ¬ Meager D (r j) := by
    by_contra! no
    apply cat D m ad L hl ol _ (graph_mem (q := r) m hl old) (graph_fn alg)
      (fun j l => by rw [ev_graph l]; exact no j l)
    intro x hx
    obtain ⟨i,s,k,hi⟩ := ((large x hx).and u (AE.of_mem a)).get u
    obtain ⟨j,l,rfl⟩ := t i s
    exact ⟨_,l,by rw [ev_graph l]; unfold r index; rwa [ite_eq_left hi]⟩
  obtain ⟨j,l,ne⟩ := h
  exact ⟨_,idx j,binary_span pet m ad (alg j l) ne⟩

theorem closed_from_cover (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (hf : F ∈ D)
    {f : Z → Z} (old : Fn D f) (sub : ∀ i ∈ I, f i ⊆ Cantor D)
    (large : ∀ x ∈ Cantor D, AE U fun i => x ∈ f i) {p : Z → Prop} (pos : AE U p)
    (win : ∀ i ∈ I, p i → ∀ n ∈ omegaZ, ∀ x ∈ f i, ∀ y ∈ f i, i ∈ ev F (tailXor D n x y)) :
    I.sep (fun i => ∀ z ∈ Cantor D, i ∈ ev F z) ∈ U := by
  have c := cantor_mem m
  apply AE.closed _ m u (by model)
  by_contra h
  have neg := AE.other h m u (by model)
  obtain ⟨A,a,k⟩ := pos.and u neg
  obtain ⟨i,b,n,t,l⟩ := cover_span cat pet m ad o u a old sub large
  apply (k _ b).2
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := l _ hz
  exact win _ ((u.parts a).2 b) (k _ b).1 _ t _ hx _ hy


end
end UniversalDet.Boundary

