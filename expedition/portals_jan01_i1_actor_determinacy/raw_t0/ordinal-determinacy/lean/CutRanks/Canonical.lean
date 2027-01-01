import CutRanks.Types

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

def part (X F i : Z) := X.sep fun a => ev F a ∈ i

def canonical (D L X F i : Z) := ordValue D L (part X F i)

theorem canonical_fn (m : ModelsZF D) (l : L ∈ D) (x : X ∈ D) (f : F ∈ D) :
    Fn D (canonical D L X F) := by
  unfold canonical ordValue part Orders
  zf

theorem valid (m : ModelsZF D) (l : OmegaOne D L) (x : X ∈ D) (o : X.IsOrdinal)
    (f : F ∈ D) (p : Boundary.Injects X L F) (t : i ∈ L) :
    canonical D L X F i ∈ L ∧ ∃ G ∈ D, Orders (part X F i) (canonical D L X F i) G := by
  have h := m.trans _ l.old t
  have a : part X F i ∈ D := Rel.sep m x (by model)
  exact ord_value m l x o a sep_subset t
    ⟨F,f,fun _ e => (mem_sep.mp e).2,fun _ a _ b => p.2 _ (mem_sep.mp a).1 _ (mem_sep.mp b).1⟩

theorem closure (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    {p : Z → Z} (f : Fn D p) (v : ∀ i ∈ L, p i ∈ L) :
    AE (clubFilter D L) fun i => Fixed p i := by
  obtain ⟨b,h⟩ := points_club m ad l f v
  exact AE.of_sep (show points L p ∈ clubFilter D L from
    mem_sep.mpr ⟨mem_powers.mpr ⟨b,h.1⟩,_,b,h,fun _ a => a⟩)

theorem included (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    (x : X ∈ D) (f : F ∈ D) (g : G ∈ D) (p : Boundary.Injects X L F)
    (q : Boundary.Injects Y L G) (s : X ⊆ Y) :
    AE (clubFilter D L) fun i => part X F i ⊆ part Y G i := by
  let inverse (z : Z) := ⋃₀ (X.sep fun a => ev F a = z)
  have old := l.old
  have b := m.empty
  let op (z : Z) := if ev G (inverse z) ∈ L then ev G (inverse z) else ∅
  have r : Fn D op := by unfold op inverse; model
  have a (z) (_ : z ∈ L) : op z ∈ L := by
    unfold op
    split
    · assumption
    exact zero_in m l
  apply (closure m ad l r a).mono (solovay D m ad L l).1
  intro i _ hi u t
  obtain ⟨uX,w⟩ := mem_sep.mp t
  have eq : inverse (ev F u) = u := by
    apply singleton_union uX
    intro y b
    exact ⟨p.2 _ b _ uX,by rintro rfl; rfl⟩
  have v := hi.2 _ w
  unfold op at v
  rw [eq,ite_eq_left (q.1 _ (s uX))] at v
  exact mem_sep.mpr ⟨s uX,v⟩

theorem fixed_value (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L) (x : X ∈ D)
    (f : F ∈ D) (g : G ∈ D) (p : Boundary.Injects X L F) (q : Boundary.Injects X L G) :
    AE (clubFilter D L) fun i => canonical D L X F i = canonical D L X G i := by
  have u := (solovay D m ad L l).1
  have b := included m ad l x f g p q (fun _ a => a)
  have c := included m ad l x g f q p (fun _ a => a)
  exact (b.and u c).mono u fun _ _ t => congrArg (ordValue D L)
    (ZFSet.ext fun _ => ⟨fun a => t.1 a,fun a => t.2 a⟩)

theorem increasing (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L)
    (y : Y ∈ D) (o : Y.IsOrdinal) (f : F ∈ D) (g : G ∈ D)
    (p : Boundary.Injects X L F) (q : Boundary.Injects Y L G) (w : X ∈ Y) :
    AE (clubFilter D L) fun i => canonical D L X F i ∈ canonical D L Y G i := by
  have u := (solovay D m ad L l).1
  have x := m.trans _ y w
  have b := included m ad l x f g p q (o.subset_of_mem w)
  have c := closure m ad l (p := fun _ => ev G X) (by model) (fun _ _ => q.1 _ w)
  apply (b.and u c).mono u
  intro i t d
  obtain ⟨j,v,_⟩ := d.2.1.1
  have e : X ∈ part Y G i := mem_sep.mpr ⟨w,d.2.2 j v⟩
  obtain ⟨_,_,_,a⟩ := valid m l x (o.mem w) f p t
  obtain ⟨_,_,_,h⟩ := valid m l y o g q t
  exact a.strict h d.1 e sep_subset

end
end VerificationMaster.CutRanks
