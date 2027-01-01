import CutRanks.Criterion
import Literature.Club

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

/-- Order isomorphism from an ordinal to a subset of an ordinal. -/
def Orders (X I F : Z) :=
  I.IsOrdinal ∧ IsFunc I X F ∧ (∀ x ∈ X, ∃ i ∈ I, ev F i = x) ∧
  ∀ i ∈ I, ∀ j ∈ I, (ev F i ∈ ev F j ↔ i ∈ j)

theorem first_min (o : K.IsOrdinal) (s : A ⊆ K) (a : x ∈ A) : x ∉ firstIn A := by
  obtain ⟨z,b,h⟩ := ZFSet.mem_wf.has_min {z | z ∈ A} ⟨x,a⟩
  have e : firstIn A = z := by
    apply singleton_union b
    intro y t
    rcases (o.mem (s t)).mem_trichotomous (o.mem (s b)) with l|l|l
    · exact (h y t l).elim
    · subst y; exact iff_of_true (fun w p q => h w q p) rfl
    exact ⟨fun n => (n z l b).elim,fun q => (mem_irrefl _ (q ▸ l)).elim⟩
  rw [e]
  exact h x a

theorem orders (m : ModelsZF D) (h : K ∈ D) (o : K.IsOrdinal)
    (a : X ∈ D) (s : X ⊆ K) : ∃ I ∈ D, ∃ F ∈ D, Orders X I F := by
  let w := pick m h o s
  obtain ⟨I,t,F,b,p,e⟩ := Listing.max_portion m a w
  have z := Listing.ordinal_iff.mp p.1
  have f := p.2.1
  have lt (i) (u : i ∈ I) (j) (v : j ∈ I) (l : i ∈ j) : ev F i ∈ ev F j := by
    obtain ⟨A,_,r,d,c⟩ := p.have u (entry f u)
    obtain ⟨B,_,q,y,_⟩ := p.have v (entry f v)
    have j' := (q.2 _ (q.1 _ y)).mp y
    have jA := (r.2 _ (q.1 _ y)).mpr (fun k g => j' k ((z.mem v).mem_trans g l))
    have eq : ev F i = firstIn A := (pair_graphOn.mp c).2
    rcases (o.mem (s (value f u))).mem_trichotomous (o.mem (s (value f v))) with t|t|t
    · exact t
    · exact (j' _ l (t ▸ entry f u)).elim
    exact (first_min o (fun _ y => s (r.1 _ y)) jA (eq ▸ t)).elim
  refine ⟨I,t,F,b,z,f,?_,?_⟩
  · intro x a'
    obtain ⟨_,_,_,_,_,_,_,onto⟩ := portion m a w
    obtain ⟨i,_,d⟩ := onto x a'
    have l := (e i x).mpr d
    exact ⟨i,(pair_mem_prod.mp (f.1 l)).1,ev_eq (isFunc_iff.mp f).2.1 l⟩
  intro i u j v
  refine ⟨?_,lt i u j v⟩
  intro d
  rcases (z.mem u).mem_trichotomous (z.mem v) with t|t|t
  · exact t
  · subst i; exact (mem_irrefl _ d).elim
  exact (mem_asymm d (lt j v i u t)).elim

theorem Orders.rank_le (p : Orders X I F) (q : Orders Y J G) (s : X ⊆ Y)
    (a : i ∈ I) (b : j ∈ J) (e : ev F i = ev G j) : i ⊆ j := by
  induction i using ZFSet.mem_wf.induction generalizing j with
  | h i ih =>
    intro r t
    have d := p.1.mem_trans t a
    obtain ⟨k,u,z⟩ := q.2.2.1 _ (s (value p.2.1 d))
    have l := (p.2.2.2 _ d _ a).mpr t
    rw [e,← z] at l
    have v := (q.2.2.2 _ u _ b).mp l
    exact (p.1.mem d).mem_of_subset_of_mem (q.1.mem b) (ih _ t d u z.symm) v

theorem Orders.mono (p : Orders X I F) (q : Orders Y J G) (s : X ⊆ Y) : I ⊆ J := by
  intro i a
  obtain ⟨j,b,e⟩ := q.2.2.1 _ (s (value p.2.1 a))
  exact (p.1.mem a).mem_of_subset_of_mem q.1 (p.rank_le q s a b e.symm) b

theorem Orders.strict (p : Orders X I F) (q : Orders Y J G) (s : X ⊆ Y)
    (e : x ∈ Y) (u : X ⊆ x) : I ∈ J := by
  obtain ⟨i,a,w⟩ := q.2.2.1 _ e
  have d : I ⊆ i := by
    intro r t
    obtain ⟨j,b,z⟩ := q.2.2.1 _ (s (value p.2.1 t))
    have l := (q.2.2.2 j b i a).mp (by rw [w,z]; exact u (value p.2.1 t))
    exact (p.1.mem t).mem_of_subset_of_mem (q.1.mem a) (p.rank_le q s t b z.symm) l
  exact p.1.mem_of_subset_of_mem q.1 d a

def ordValue (D L X : Z) := ⋃₀ (L.sep fun I => ∃ F ∈ D, Orders X I F)

theorem ord_value (m : ModelsZF D) (l : OmegaOne D L)
    (h : K ∈ D) (o : K.IsOrdinal) (a : X ∈ D) (s : X ⊆ K)
    (t : i ∈ L) (b : Emb D X i) : ordValue D L X ∈ L ∧ ∃ F ∈ D, Orders X (ordValue D L X) F := by
  obtain ⟨I,u,F,v,p⟩ := orders m h o a s
  have y : I ∈ L := by
    by_contra no
    have inc := (p.1.notMem_iff_subset l.ord).mp no
    have e : Emb D I X := by
      refine ⟨F,v,fun _ c => value p.2.1 c,?_⟩
      intro i b j d eq
      rcases (p.1.mem b).mem_trichotomous (p.1.mem d) with z|z|z
      · exact (mem_irrefl _ (eq ▸ (p.2.2.2 _ b _ d).mpr z : ev F j ∈ ev F j)).elim
      · exact z
      exact (mem_irrefl _ (eq ▸ (p.2.2.2 _ d _ b).mpr z : ev F j ∈ ev F j)).elim
    obtain ⟨P,k,r,q⟩ := e.down inc
    obtain ⟨Q,w,f,g⟩ := b
    obtain ⟨R,j,z,n⟩ := count_emb m (l.small _ t)
    have o : Emb D L omegaZ := emb_of_fn m l.old
      (q := fun x => ev R (ev Q (ev P x))) (by model)
      (fun _ a => z _ (f _ (r _ a)))
      fun _ a _ b d => q _ a _ b (g _ (r _ a) _ (r _ b)
        (n _ (f _ (r _ a)) _ (f _ (r _ b)) d))
    exact l.large (count_of_lists m l.old (fun _ z => z) (o.lists m l.old m.omega_mem))
  have eq : ordValue D L X = I := by
    apply singleton_union y
    intro J _
    constructor
    · rintro ⟨G,_,q⟩
      ext i
      exact ⟨fun a => q.mono p (fun _ h => h) a,fun a => p.mono q (fun _ h => h) a⟩
    rintro rfl
    exact ⟨_,v,p⟩
  rw [eq]
  exact ⟨y,_,v,p⟩

end
end VerificationMaster.CutRanks
