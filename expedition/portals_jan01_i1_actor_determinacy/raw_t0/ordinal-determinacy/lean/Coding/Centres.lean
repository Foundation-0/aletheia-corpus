import Coding.Signed
import Coding.Result

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Search.Code.Listing
variable {W : Z} {ι : Type}

def Long (D K X G : Z) := ∀ i ∈ K, ∃ x ∈ X, Listing.Index D X G i x

def Hit (D W X G x i : Z) := ∃ y ∈ X, Listing.Index D X G i y ∧ Signed D W y x

/-- In the short case use the actual listing index. Otherwise use
the first of the K centers whose signed responses cover x. -/
def Eligible (D W K X G x i : Z) :=
  (Long D K X G ∧ Hit D W X G x i) ∨ (¬ Long D K X G ∧ Listing.Index D X G i x)

def First (D W K X G x i : Z) :=
  Eligible D W K X G x i ∧ ∀ j ∈ i, ¬ Eligible D W K X G x j

theorem hit_code (w a g x i : ι) :
    Expressible (fun D v => Hit D (v w) (v a) (v g) (v x) (v i)) := by
  unfold Hit
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply signed_code

theorem eligible_code (w k a g x i : ι) :
    Expressible (fun D v => Eligible D (v w) (v k) (v a) (v g) (v x) (v i)) := by
  unfold Eligible
  apply Expressible.disj
  · apply Expressible.conj
    · firstOrder
    apply hit_code
  firstOrder

theorem first_code (w k a g x i : ι) :
    Expressible (fun D v => First D (v w) (v k) (v a) (v g) (v x) (v i)) := by
  unfold First
  apply Expressible.conj
  · apply eligible_code
  apply Expressible.boundedAll
  apply Expressible.neg
  apply eligible_code

theorem First.unique (o : K.IsOrdinal) (a : i ∈ K) (b : j ∈ K)
    (p : First D W K X G x i) (q : First D W K X G x j) : i = j := by
  rcases (o.mem a).mem_trichotomous (o.mem b) with e|e|e
  · exact (q.2 _ e p.1).elim
  · exact e
  exact (p.2 _ e q.1).elim

theorem hits (m : ModelsZF D) (ad : Boundary.AD D) (t : Theta D K)
    (hx : X ∈ D) (s : X ⊆ powers D (Cantor D)) (w : Selection D X)
    (a : x ∈ X) : ∃ i ∈ K, Eligible D omegaZ K X w.graph x i := by
  by_cases h : Long D K X w.graph
  · obtain ⟨L,_,F,hf,p,e⟩ := Listing.max_portion m hx w
    have sub : K ⊆ L := by
      intro i hi
      obtain ⟨y,_,u⟩ := h i hi
      exact (pair_mem_prod.mp (p.2.1.1 ((e _ _).mpr u))).1
    have v (i) (k : i ∈ K) := (e i _).mp (entry p.2.1 (sub k))
    have inj : Boundary.Injects K X F := by
      refine ⟨fun _ k => (v _ k).element,?_⟩
      intro i hi j hj b
      have d := v _ hi
      rw [b] at d
      exact Listing.index_unique w d (v _ hj)
    by_contra bad
    apply no_cover m t hf inj (fixed m (mem_powers.mp (s a)).1)
    intro i k
    have r := s (inj.1 _ k)
    apply signed_trace m r
    exact (signed_compare m ad (s a) r).resolve_right
      (fun g => bad ⟨_,k,.inl ⟨h,_,inj.1 _ k,v _ k,g⟩⟩)
  obtain ⟨L,_,_,_,_,_,_,q⟩ := portion m hx w
  obtain ⟨i,_,e⟩ := q _ a
  refine ⟨i,?_,.inr ⟨h,e⟩⟩
  by_contra b
  have sub := (e.ordinal.notMem_iff_subset t.2.1).mp b
  apply h
  intro j k
  obtain ⟨B,d,F,f,p,u,_⟩ := e
  have j' := (ordinal_iff.mp p.1).mem_trans (sub k) u
  exact ⟨_,value p.2.1 j',_,d,_,f,p,j',entry p.2.1 j'⟩

theorem first_exists (m : ModelsZF D) (ad : Boundary.AD D) (t : Theta D K)
    (hx : X ∈ D) (s : X ⊆ powers D (Cantor D)) (w : Selection D X)
    (a : x ∈ X) : ∃ i ∈ K, First D omegaZ K X w.graph x i := by
  obtain ⟨i,k,h⟩ := hits m ad t hx s w a
  obtain ⟨j,⟨l,v⟩,q⟩ := ZFSet.mem_wf.has_min
    {j : Z | j ∈ K ∧ Eligible D omegaZ K X w.graph x j} ⟨_,k,h⟩
  exact ⟨_,l,v,fun _ e d => q _ ⟨t.2.1.mem_trans e l,d⟩ e⟩

end
end VerificationMaster.Coding
