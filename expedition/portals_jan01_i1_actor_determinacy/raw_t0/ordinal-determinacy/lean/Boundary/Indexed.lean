import Boundary.TowerScope
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Classical

def Cantor (D : Z) := powers D omegaZ

theorem cantor_mem (m : ModelsZF D) : Cantor D ∈ D := m.power _ m.omega_mem

def ImageOf (D X Y : Z) :=
  ∃ F ∈ D, IsFunc X Y F ∧ ∀ y ∈ Y, ∃ x ∈ X, ev F x = y

def Wellorderable (D I : Z) := ∃ L ∈ D, L.IsOrdinal ∧ ImageOf D L I

def ClosedUnder (D I U X : Z) :=
  ∀ F ∈ D, IsFunc X U F → I.sep (fun i => ∀ x ∈ X, i ∈ ev F x) ∈ U

def AllCommute (D I U X : Z) :=
  ∀ J ∈ D, ImageOf D X J → ∀ V, IsMeasure D J V → Commute D I J U V
def AllCompare (D I U X : Z) :=
  ∀ J ∈ D, ImageOf D X J → ∀ V, IsMeasure D J V → Square D I J U V

theorem image_fn (m : ModelsZF D) (hx : X ∈ D) {f : Z → Z} (a : Fn D f)
    (t : ∀ x ∈ X, f x ∈ Y) (s : ∀ y ∈ Y, ∃ x ∈ X, f x = y) : ImageOf D X Y := by
  refine ⟨graphOn X f,graph_mem m hx a,graph_fn t,?_⟩
  intro y h
  obtain ⟨x,k,rfl⟩ := s y h
  exact ⟨_,k,ev_graph k⟩

theorem Wellorderable.ordinal (m : ModelsZF D) (hi : I ∈ D) (o : I.IsOrdinal) :
    Wellorderable D I :=
  ⟨I,hi,o,image_fn m hi (f := id) (Tm.var ()) (fun _ a => a) (fun _ a => ⟨_,a,rfl⟩)⟩

theorem ImageOf.comp (m : ModelsZF D) (hx : X ∈ D) (h : ImageOf D X Y)
    (k : ImageOf D Y J) : ImageOf D X J := by
  obtain ⟨F,hf,f,s⟩ := h
  obtain ⟨G,hg,g,t⟩ := k
  apply image_fn m hx (f := fun x => ev G (ev F x)) (by model) (fun _ a => value g (value f a))
  intro j a
  obtain ⟨y,b,rfl⟩ := t _ a
  obtain ⟨x,c,rfl⟩ := s _ b
  exact ⟨_,c,rfl⟩

theorem ClosedUnder.image (h : ClosedUnder D I U X) (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) (hy : Y ∈ D) (s : ImageOf D X Y) : ClosedUnder D I U Y := by
  obtain ⟨G,hg,g,t⟩ := s
  intro F hf f
  let a := fun x => ev F (ev G x)
  have b := h _ (graph_mem (q := a) m hx (by unfold a; model))
    (graph_fn fun _ e => value f (value g e))
  apply AE.closed _ m u (by model)
  apply (AE.of_sep b).mono u
  intro i _ k y e
  obtain ⟨x,r,rfl⟩ := t _ e
  have v := k _ r
  rwa [ev_graph r] at v

theorem ClosedUnder.commutes (h : ClosedUnder D I U X) (m : ModelsZF D)
    (u : IsMeasure D I U) (v : IsMeasure D X V) : Commute D I X U V := by
  intro E he
  have hi := dom u
  have hu := u.internal
  have hx := dom v
  have e := (mem_powers.mp he).1
  let A := fun x => I.sep fun i => pair i x ∈ E
  let B := fun x => if A x ∈ U then A x else I \ A x
  have old : Fn D A := by unfold A; model
  have good (x : Z) (a : x ∈ X) : A x ∈ powers D I :=
    mem_powers.mpr ⟨old.val (m.trans _ hx a),sep_subset⟩
  have yes (x : Z) (a : x ∈ X) : B x ∈ U := by
    unfold B
    split
    · assumption
    · exact (u.decides _ (good x a)).resolve_left (by assumption)
  have b := h _ (graph_mem (q := B) m hx (by unfold B A; model)) (graph_fn yes)
  have eq : AE U fun i => (AE V fun x => pair i x ∈ E) ↔
      (AE V fun x => AE U fun i => pair i x ∈ E) := by
    apply (AE.of_sep b).mono u
    intro i a k
    apply AE.congr v
    intro x l
    have d := k x l
    rw [ev_graph l] at d
    have z : (AE U fun j => pair j x ∈ E) ↔ A x ∈ U :=
      ⟨fun w => w.to_sep u (mem_powers.mp (good x l)).1,AE.of_sep⟩
    rw [z]
    unfold B at d
    split at d
    · exact iff_of_true (mem_sep.mp d).2 (by assumption)
    · exact iff_of_false (fun t => (mem_sdiff.mp d).2 (mem_sep.mpr ⟨a,t⟩)) (by assumption)
  exact (AE.by_agreement u eq).trans (AE.const u)

theorem ClosedUnder.all (h : ClosedUnder D I U X) (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) : AllCommute D I U X :=
  fun _ hj s _ v => (h.image m u hx hj s).commutes m u v

theorem AllCommute.all (h : AllCommute D I U X) (m : ModelsZF D) (u : IsMeasure D I U) :
    AllCompare D I U X :=
  fun J hj s V v => square_of_test m u v (commute_test m u v (h J hj s V v))

theorem ClosedUnder.principal (h : ClosedUnder D I U X) (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) (s : ImageOf D X I) : Principal D I U := by
  by_contra no
  have hi := dom u
  have t := h.image m u hx hi s
  have b (i : Z) (a : i ∈ I) : I \ ({i} : Z) ∈ U := by
    have sing : ({i} : Z) ∈ powers D I :=
      mem_powers.mpr ⟨m.sing (m.trans _ hi a),fun _ k => (mem_singleton.mp k).symm ▸ a⟩
    exact (u.decides _ sing).resolve_left fun k => no (principal_of_singleton m u k)
  have e := t _ (graph_mem (q := fun i => I \ ({i} : Z)) m hi (by model)) (graph_fn b)
  obtain ⟨i,a,k⟩ := (AE.of_sep e).get u
  have y := k _ a
  rw [ev_graph a] at y
  exact (mem_sdiff.mp y).2 (mem_singleton.mpr rfl)

def Criterion (D I U X J V : Z) :=
  (Square D I J U V ↔ ProductTest D I J U V) ∧
  (ProductTest D I J U V ↔ ClosedUnder D I U X) ∧
  (ClosedUnder D I U X ↔ AllCommute D I U X) ∧
  (AllCommute D I U X ↔ AllCompare D I U X) ∧
  (AllCompare D I U X ↔ Square D I J U V)

theorem criterion (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hx : X ∈ D) (s : ImageOf D X J)
    (h : ProductTest D I J U V → ClosedUnder D I U X) : Criterion D I U X J V := by
  have a := square_iff m u v
  have b := fun t : ClosedUnder D I U X => t.all m u hx
  have c := fun t : AllCommute D I U X => t.all m u
  have d := fun t : AllCompare D I U X => t J (dom v) s V v
  exact ⟨a,⟨h,fun t => a.mp (d (c (b t)))⟩,⟨b,fun t => h (a.mp (d (c t)))⟩,
    ⟨c,fun t => b (h (a.mp (d t)))⟩,⟨d,fun t => c (b (h (a.mp t)))⟩⟩


end
end UniversalDet.Boundary

