import Goldberg.RouteCheck

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Search.Code.Foundation

def Desc (I R : Z) := ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
  pair x y ∈ R → pair y z ∈ R → pair x z ∈ R

def Weak (I R : Z) := ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
  pair x y ∉ R → pair y z ∉ R → pair x z ∉ R

def Bottom (D I R : Z) :=
  ∀ B ∈ powers D I, (∃ x ∈ I, x ∈ B) →
    ∃ x ∈ I, x ∈ B ∧ ∀ y ∈ I, y ∈ B → pair x y ∉ R

def Proper (D I R : Z) := Desc I R ∧ Weak I R ∧ Bottom D I R

theorem order_of_proper (m : ModelsZF D) (a : I ∈ D) (r : R ∈ D)
    (p : Proper D I R) : Order D I R := by
  refine ⟨m,a,r,?_,p.1,p.2.1⟩
  intro x i
  by_contra t
  let B := I.sep fun x => x ∉ Good D I R
  have g := good_in m a r
  have h : B ∈ powers D I := mem_powers.mpr ⟨Rel.sep m a (by model),sep_subset⟩
  obtain ⟨z,j,c,v⟩ := p.2.2 _ h ⟨_,i,mem_sep.mpr ⟨i,t⟩⟩
  apply (mem_sep.mp c).2
  apply good_of_children m a r j
  intro y k e
  exact by_contra fun l => v _ k (mem_sep.mpr ⟨k,l⟩) e

theorem proper_of_values {f : Z → Z} (o : A.IsOrdinal)
    (e : ∀ x ∈ I, f x ∈ A) (r : ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R ↔ f y ∈ f x) :
    Proper D I R := by
  refine ⟨?_,?_,?_⟩
  · intro x i y j z k p q
    exact (r _ i _ k).mpr ((o.mem (e _ i)).mem_trans ((r _ j _ k).mp q) ((r _ i _ j).mp p))
  · intro x i y j z k p q w
    have l := ((o.mem (e _ j)).notMem_iff_subset (o.mem (e _ i))).mp
      (fun v => p ((r _ i _ j).mpr v))
    exact q ((r _ j _ k).mpr (l ((r _ i _ k).mp w)))
  intro B _ v
  obtain ⟨x,i,t⟩ := v
  obtain ⟨_,⟨y,j,h,rfl⟩,b⟩ := ZFSet.mem_wf.has_min {z | ∃ x ∈ I, x ∈ B ∧ f x = z}
    ⟨_,x,i,t,rfl⟩
  exact ⟨y,j,h,fun z k l w => b _ ⟨z,k,l,rfl⟩ ((r _ j _ k).mp w)⟩

def lengthOf (D I R : Z) := im I (score D I R)

theorem Order.old (o : Order D I R) : lengthOf D I R ∈ D :=
  im_mem o.model o.domain (score_fn o.model o.domain o.edges)

theorem Order.value (_o : Order D I R) (a : x ∈ I) : score D I R x ∈ lengthOf D I R :=
  im_iff.mpr ⟨_,a,rfl⟩

theorem Order.bound_length (r : Order D I R) (o : I.IsOrdinal) (h : Hart D I H) :
    lengthOf D I R ∈ H := by
  have m := r.model
  have a := r.domain
  have f := score_fn m a r.edges
  let B := fun i => I.sep fun x => score D I R x = i
  let g := fun i => firstIn (B i)
  have d : Fn D g := by unfold g B firstIn; model
  have y (i) (t : i ∈ lengthOf D I R) : g i ∈ I ∧ score D I R (g i) = i := by
    obtain ⟨x,j,e⟩ := im_iff.mp t
    exact mem_sep.mp (Heights.minimum o (A := B i) sep_subset ⟨_,mem_sep.mpr ⟨j,e⟩⟩).1
  by_contra k
  apply h.2.1
  apply Emb.down (A := lengthOf D I R) _ ((r.ordinal.notMem_iff_subset h.1).mp k)
  apply emb_of_fn m r.old d (fun _ u => (y _ u).1)
  intro i b j c w
  exact (y _ b).2.symm.trans ((congrArg (score D I R) w).trans (y _ c).2)

theorem Order.score_unique (r : Order D I R) {f : Z → Z} (o : A.IsOrdinal)
    (v : ∀ x ∈ I, f x ∈ A) (a : ∀ i ∈ A, ∃ y ∈ I, f y = i)
    (l : ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R ↔ f y ∈ f x) (h : x ∈ I) :
    score D I R x = f x := by
  suffices ∀ i ∈ A, ∀ x ∈ I, f x = i → score D I R x = i from this _ (v _ h) _ h rfl
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro j y b c
    ext k
    constructor
    · intro t
      obtain ⟨z,d,e,rfl⟩ := r.prior b t
      have k := (l _ b _ d).mp e
      rw [c] at k
      rwa [ih _ k (v _ d) _ d rfl]
    intro t
    obtain ⟨z,d,rfl⟩ := a _ (o.mem_trans t j)
    rw [← ih _ t (v _ d) _ d rfl]
    exact r.lower b d ((l _ b _ d).mpr (c.symm ▸ t))

end
end VerificationMaster.Goldberg
