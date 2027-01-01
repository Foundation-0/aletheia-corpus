import Literature.Past
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

open RankBound

def fwd (W x a : Z) := ⋃₀ (omegaZ.sep fun i => Mark W x i a)
def back (W A x i : Z) := ⋃₀ (A.sep fun a => Mark W x i a)

theorem fwd_eq (k : OmegaOne D K) (hx : x ∈ X) (hb : b ∈ K)
    (hf : F ∈ D) (l : Presents D (ev B x) b F) (a' : a ∈ b) :
    fwd (table D K X B) x a = ev F a := by
  apply singleton_union (l.1.1 _ a')
  intro i e
  exact ⟨fun h => (coordinates k hb l (lookup.mp h).2.2.2).2.symm,
    by rintro rfl; exact lookup.mpr ⟨hx,e,k.ord.mem_trans a' hb,_,hb,_,hf,l,a',rfl⟩⟩

theorem back_eq (k : OmegaOne D K) (hx : x ∈ X) (ha : A ∈ K) (hb : b ∈ A)
    (hf : F ∈ D) (l : Presents D (ev B x) b F) (a' : a ∈ b) :
    back (table D K X B) A x (ev F a) = a := by
  have h := k.ord.mem_trans hb ha
  apply singleton_union ((k.ord.mem ha).mem_trans a' hb)
  intro y _
  constructor
  · intro g
    obtain ⟨u,e⟩ := coordinates k h l (lookup.mp g).2.2.2
    exact l.1.2 _ u _ a' e
  rintro rfl
  exact lookup.mpr ⟨hx,l.1.1 _ a',k.ord.mem_trans a' h,_,h,_,hf,l,a',rfl⟩

theorem bounded_read {P : Z → Prop} (ha : A ⊆ T) (e : (∅ : Z) ∈ T)
    (uniq : ∀ x ∈ A, P x → ∀ y ∈ A, P y → x = y) : ⋃₀ (A.sep P) ∈ T := by
  by_cases a : ∃ x ∈ A, P x
  · obtain ⟨x,b,c⟩ := a
    rw [singleton_union b (p := P) fun y t => ⟨fun z => uniq _ t z _ b c,by rintro rfl; exact c⟩]
    exact ha b
  have t : A.sep P = ∅ := by
    ext x
    exact iff_of_false (fun h => a ⟨_,mem_sep.mp h⟩) (notMem_empty _)
  rwa [t,sUnion_empty]

theorem stable (h : Shrink D X p) {f : Z → Z} (a : Steady p (ev (graphOn X f))) : Steady p f := by
  obtain ⟨i,t⟩ := a
  exact ⟨i,((all h (P := fun x => x ∈ X) (fun _ e => e)).and h t).mono
    fun _ k => (ev_graph k.1).symm.trans k.2⟩

def Checks (D K X B A : Z) (p : ℕ → Z) :=
  Steady p (fun x => readOrd D K (ev B x)) ∧
    (∀ a ∈ A, Steady p (fun x => fwd (table D K X B) x a)) ∧
    ∀ i ∈ omegaZ, Steady p (fun x => back (table D K X B) A x i)

theorem observe (m : ModelsZF D) (k : OmegaOne D K) (ha : A ∈ K) (hx : X ∈ D) (hb : B ∈ D)
    (h : ∀ x ∈ X, ∃ b ∈ A, Codes D (ev B x) b) :
    ∃ M T, Watches D X M T ∧ ∀ p, Shrink D X p → Stabilized p M → Checks D K X B A p := by
  let W := RankBound.table D K X B
  have ow : W ∈ D := table_in m k hx hb
  have oa := m.trans _ k.old ha
  have w := m.omega_mem
  have u := read_fn m k.old
  let g := graphOn X fun x => readOrd D K (ev B x)
  let r := fun a => graphOn X fun x => fwd W x a
  let l := fun i => graphOn X fun x => back W A x i
  have og : g ∈ D := by
    apply graph_mem m hx
    apply u.use
    model
  have fr : Fn D r := by unfold r fwd Mark; model
  have fl : Fn D l := by unfold l back Mark; model
  have z : (∅ : Z) ∈ omegaZ := by simpa [natZ] using natZ_in_omega 0
  have so : small D omegaZ := omega_small m fun _ e => e
  have sa : small D A := subset_count m (k.small _ ha) oa (fun _ e => e) (fun _ e => e)
  let c := fun _ : Z => g
  have fc : Fn D c := Tm.const og
  refine ⟨_,_,⟨small.union m (small.map m so fc) (small.union m (small.map m sa fr)
    (small.map m so fl)),small.union m so sa,?_⟩,?_⟩
  · intro f t x a
    obtain ⟨b,hb',d⟩ := h x a
    have j := k.ord.mem_trans hb' ha
    rcases mem_union.mp t with q|q
    · obtain ⟨_,_,rfl⟩ := im_iff.mp q
      unfold c g
      rw [ev_graph a,read_eq m k j d]
      exact mem_union.mpr (.inr hb')
    obtain ⟨_,F,_,p⟩ := d
    rcases mem_union.mp q with v|v
    · obtain ⟨i,_,rfl⟩ := im_iff.mp v
      unfold r
      rw [ev_graph a]
      apply bounded_read (fun _ y => mem_union.mpr (.inl y)) (mem_union.mpr (.inl z))
      intro q _ s t _ l
      exact (coordinates k j p (lookup.mp s).2.2.2).2.symm.trans (coordinates k j p (lookup.mp l).2.2.2).2
    obtain ⟨i,_,rfl⟩ := im_iff.mp v
    unfold l
    rw [ev_graph a]
    apply bounded_read (fun _ y => mem_union.mpr (.inr y)) (mem_union.mpr (.inl z))
    intro q _ s t _ l
    obtain ⟨a',s'⟩ := coordinates k j p (lookup.mp s).2.2.2
    obtain ⟨b',l'⟩ := coordinates k j p (lookup.mp l).2.2.2
    exact p.1.2 _ a' _ b' (s'.trans l'.symm)
  intro p h st
  exact ⟨stable h (st g (mem_union.mpr (.inl (im_iff.mpr ⟨_,z,rfl⟩)))),
    fun _ a => stable h (st _ (mem_union.mpr (.inr (mem_union.mpr (.inl (im_iff.mpr ⟨_,a,rfl⟩)))))),
    fun _ a => stable h (st _ (mem_union.mpr (.inr (mem_union.mpr (.inr (im_iff.mpr ⟨_,a,rfl⟩))))))⟩

end Game

end
end UniversalDet.Literature
