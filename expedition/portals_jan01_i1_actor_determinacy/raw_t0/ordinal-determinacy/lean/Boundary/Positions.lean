import Boundary.Hartogs
import UniversalDet.SearchOrder

/-! Use one internal least-element selector for all the fibers of
an ordinal-indexed family. The order type need not be a cardinal. -/
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {K L : Z}

def firstIn (A : Z) := ⋃₀ (A.sep fun x => ∀ y ∈ x, y ∉ A)

def pickGraph (D L : Z) := graphOn (powers D L) firstIn

def pick (m : ModelsZF D) (hl : L ∈ D) (o : L.IsOrdinal) (s : A ⊆ L) :
    Selection D A where
  graph := pickGraph D L
  member := graph_mem m (m.power _ hl) (by unfold firstIn; model)
  picks B hb t ne := by
    obtain ⟨x,hx,k⟩ := ZFSet.mem_wf.has_min {z | z ∈ B} ne
    have e : firstIn B = x := by
      apply singleton_union hx
      intro y hy
      rcases (o.mem (s (t hy))).mem_trichotomous (o.mem (s (t hx))) with a|a|a
      · exact (k y hy a).elim
      · subst y
        exact iff_of_true (fun z b c => k z c b) rfl
      · exact ⟨fun h => (h x a hx).elim,fun q => (mem_irrefl _ (q ▸ a)).elim⟩
    have b : B ∈ powers D L := mem_powers.mpr ⟨hb,fun _ z => s (t z)⟩
    exact ⟨x,hx,pair_graphOn.mpr ⟨b,e.symm⟩,fun _ z => (pair_graphOn.mp z).2.trans e⟩

theorem portion (m : ModelsZF D) (ha : A ∈ D) (w : Selection D A) :
    ∃ B ∈ D, B.IsOrdinal ∧ ∃ F ∈ D,
      (∀ x ∈ B, ev F x ∈ A) ∧
      (∀ x ∈ B, ∀ y ∈ B, ev F x = ev F y → x = y) ∧
      (∀ a ∈ A, ∃ x ∈ B, Listing.Index D A w.graph x a) := by
  obtain ⟨B,hb,F,hf,p,eq⟩ := Listing.max_portion m ha w
  have fn := p.2.1
  refine ⟨B,hb,Listing.ordinal_iff.mp p.1,F,hf,fun _ h => value fn h,?_,?_⟩
  · intro x hx y hy e
    have t := entry fn hx
    rw [e] at t
    exact Listing.index_unique w ((eq _ _).mp t) ((eq _ _).mp (entry fn hy))
  · intro x h
    by_contra! no
    obtain ⟨C,hc,t⟩ := Listing.unused_internal m ha hb hf
    have ne : C.Nonempty := ⟨x,(t.2 _ h).mpr fun i a k => no i a ((eq i x).mp k)⟩
    obtain ⟨y,hy,hg,_⟩ := w.picks C hc (fun {_} => t.1 _) ne
    have next : Listing.Index D A w.graph B y :=
      ⟨_,m.adjoin hb hb,_,m.adjoin (m.ordered hb (m.trans _ hc hy)) hf,
        Listing.extend p hc t hy hg,mem_insert _ _,mem_insert _ _⟩
    exact mem_irrefl B (pair_mem_prod.mp (fn.1 ((eq _ _).mpr next))).1

def position (D K G A x : Z) := ⋃₀ (K.sep fun i => Listing.Index D A G i x)

theorem short_fiber (m : ModelsZF D) (ha : A ∈ D) (w : Selection D A)
    (o : K.IsOrdinal) (no : ¬ Emb D K A) (a : x ∈ A) :
    position D K w.graph A x ∈ K ∧
    Listing.Index D A w.graph (position D K w.graph A x) x := by
  obtain ⟨B,_,ord,F,hf,t,s,c⟩ := portion m ha w
  have e : B ∈ K := by
    by_contra k
    exact no ((show Emb D B A from ⟨_,hf,t,s⟩).down ((ord.notMem_iff_subset o).mp k))
  obtain ⟨i,h,r⟩ := c _ a
  have b := o.mem_trans h e
  have eq : position D K w.graph A x = i :=
    singleton_union b fun _ _ => ⟨fun l => Listing.index_unique w l r,by rintro rfl; exact r⟩
  rw [eq]
  exact ⟨b,r⟩

set_option maxHeartbeats 2000000 in
theorem repetition (m : ModelsZF D) (hl : L ∈ D) (ol : L.IsOrdinal)
    (hk : K ∈ D) (ok : K.IsOrdinal) (hx : X ∈ D)
    (high : hart D (prod X K) ⊆ L) {b : Z → Z} (hb : Fn D b)
    (maps : ∀ x ∈ L, b x ∈ X) :
    ∃ a ∈ X, Emb D K (L.sep fun x => b x = a) := by
  by_contra! no
  let A (x : Z) := L.sep fun y => b y = b x
  let G := pickGraph D L
  let r (x : Z) := position D K G (A x) x
  have ha (x : Z) (a : x ∈ L) : A x ∈ D := by
    have t := m.trans _ hl a
    apply Rel.sep m hl
    model
  have test (x : Z) (a : x ∈ L) :
      r x ∈ K ∧ Listing.Index D (A x) G (r x) x :=
    short_fiber m (ha x a) (pick m hl ol sep_subset) ok (no _ (maps _ a))
      (mem_sep.mpr ⟨a,rfl⟩)
  have hg : G ∈ D := (pick m hl ol (A := L) (fun _ t => t)).member
  have old : Fn D (fun x => pair (b x) (r x)) := by
    unfold r position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused A
    zf
  apply (hart_spec m (m.product hx hk)).2.2.1
  apply Emb.down (A := L) _ high
  apply emb_of_fn m hl old (fun x h => pair_mem_prod.mpr ⟨maps x h,(test x h).1⟩)
  intro x a y c e
  obtain ⟨k,l⟩ := pair_inj.mp e
  have t : A x = A y := by unfold A; rw [k]
  have u := (test x a).2
  rw [t,l] at u
  exact Listing.value_unique (pick m hl ol (A := A y) sep_subset) u (test y c).2


end
end UniversalDet.Boundary

