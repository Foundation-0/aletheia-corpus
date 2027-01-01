import Coding.Classes

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Search.Code.Listing
variable {W E : Z} {ι : Type}

def Packed (D K X G R P E : Z) := IsFunc X K E ∧
  ∀ x ∈ X, ∃ i ∈ K, pair x i ∈ R ∧ ∃ C ∈ D, (∀ y ∈ C, y ∈ X) ∧
    (∀ y ∈ X, y ∈ C ↔ pair y i ∈ R) ∧ ∃ j ∈ K, Listing.Index D C G j x ∧
      ∃ z ∈ D, z = pair i j ∧ ∃ b ∈ K, pair z b ∈ P ∧ pair x b ∈ E

theorem packed_code (k a g r p e : ι) :
    Expressible (fun D v => Packed D (v k) (v a) (v g) (v r) (v p) (v e)) := by
  firstOrder

theorem Packed.eval (r : IsFunc X K R) (p : IsFunc (prod K K) K P)
    (b : Packed D K X G R P E) (h : x ∈ X) :
    ∃ j ∈ K, Listing.Index D (cell X R (ev R x)) G j x ∧
      ev E x = ev P (pair (ev R x) j) := by
  obtain ⟨i,_,a,C,_,s,d,j,v,k,z,_,rfl,b',_,e,g⟩ := b.2 _ h
  have eq : C = cell X R i := by
    ext y
    exact ⟨fun l => mem_sep.mpr ⟨s _ l,(d _ (s _ l)).mp l⟩,fun t =>
      (d _ (mem_sep.mp t).1).mpr (mem_sep.mp t).2⟩
  rw [ev_eq (isFunc_iff.mp r).2.1 a,← eq]
  exact ⟨_,v,k,(ev_eq (isFunc_iff.mp b.1).2.1 g).trans (ev_eq (isFunc_iff.mp p).2.1 e).symm⟩

theorem Packed.unique (w : Selection D X) (r : IsFunc X K R)
    (p : IsFunc (prod K K) K P) (a : Packed D K X w.graph R P E)
    (b : Packed D K X w.graph R P F) : E = F := by
  apply graph_ext a.1 b.1
  intro x h
  obtain ⟨j,_,v,e⟩ := a.eval r p h
  obtain ⟨i,_,u,d⟩ := b.eval r p h
  have q := Listing.index_unique (restricted w (A := cell X R (ev R x)) sep_subset) v u
  rw [e,d,q]

theorem Packed.injects (m : ModelsZF D) (t : Theta D K) (w : Selection D X)
    (r : IsFunc X K R) (p : pairOp D K K K K P) (b : Packed D K X w.graph R P E) :
    Boundary.Injects X K E := by
  refine ⟨fun _ h => value b.1 h,?_⟩
  intro x h y l d
  have f := (pair_spec p).1
  obtain ⟨i,u,a,e⟩ := b.eval r f h
  obtain ⟨j,v,c,g⟩ := b.eval r f l
  rw [e,g] at d
  obtain ⟨q,s⟩ := pair_inj.mp ((pair_injects m t p).2 _ (pair_mem_prod.mpr ⟨value r h,u⟩)
    _ (pair_mem_prod.mpr ⟨value r l,v⟩) d)
  rw [q,s] at a
  exact Listing.value_unique (restricted w (A := cell X R (ev R y)) sep_subset) a c

theorem packed (m : ModelsZF D) (t : Theta D K) (hx : X ∈ D)
    (s : X ⊆ powers D (Cantor D)) (w : Selection D X)
    (b : R ∈ D) (d : Assigned D omegaZ K X w.graph R) (a : P ∈ D)
    (p : IsFunc (prod K K) K P) : ∃ E ∈ D, Packed D K X w.graph R P E := by
  let f (x : Z) := position D K w.graph (cell X R (ev R x)) x
  have k := t.1
  have g := w.member
  have defn : Fn D f := by
    unfold f cell position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have old (x : Z) (l : x ∈ X) : cell X R (ev R x) ∈ D := by
    have e := m.trans _ hx l
    apply Rel.sep m hx
    model
  have u (x : Z) (l : x ∈ X) :
      f x ∈ K ∧ Listing.Index D (cell X R (ev R x)) w.graph (f x) x :=
    short_fiber m (old x l) (restricted w sep_subset) t.2.1
      (cell_small m t hx s w d (value d.1 l)) (mem_sep.mpr ⟨l,entry d.1 l⟩)
  let q (x : Z) := ev P (pair (ev R x) (f x))
  have fn : Fn D q := by unfold q; model
  have j (x : Z) (l : x ∈ X) : pair (ev R x) (f x) ∈ prod K K :=
    pair_mem_prod.mpr ⟨value d.1 l,(u x l).1⟩
  refine ⟨_,graph_mem m hx fn,graph_fn (fun _ l => value p (j _ l)),?_⟩
  intro x l
  exact ⟨_,value d.1 l,entry d.1 l,_,old x l,fun _ v => (mem_sep.mp v).1,
    fun y v => mem_sep.trans (and_iff_right v),_,(u _ l).1,(u _ l).2,
    _,m.trans _ (m.product k k) (j _ l),rfl,_,value p (j _ l),entry p (j _ l),
    pair_graphOn.mpr ⟨l,rfl⟩⟩

end
end VerificationMaster.Coding
