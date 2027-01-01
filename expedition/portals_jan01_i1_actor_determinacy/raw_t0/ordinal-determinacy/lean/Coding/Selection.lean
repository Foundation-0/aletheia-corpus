import Coding.Moves

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Search.Code.Listing

theorem minimum (o : L.IsOrdinal) (s : A ⊆ L) (h : A.Nonempty) :
    firstIn A ∈ A := by
  obtain ⟨x,hx,k⟩ := ZFSet.mem_wf.has_min {z | z ∈ A} h
  have e : firstIn A = x := by
    apply singleton_union hx
    intro y hy
    rcases (o.mem (s hy)).mem_trichotomous (o.mem (s hx)) with a|a|a
    · exact (k y hy a).elim
    · subst y
      exact iff_of_true (fun z b c => k z c b) rfl
    exact ⟨fun l => (l x a hx).elim,fun q => (mem_irrefl _ (q ▸ a)).elim⟩
  exact e.symm ▸ hx

theorem selector (m : ModelsZF D) (hx : X ∈ D) (w : Wellorderable D X) :
    Nonempty (Selection D X) := by
  obtain ⟨L,hL,o,E,hE,_,hit⟩ := w
  let f (a : Z) := ev E (firstIn (L.sep fun i => ev E i ∈ a))
  have d : Fn D f := by unfold f firstIn; model
  refine ⟨⟨graphOn (powers D X) f,graph_mem m (m.power _ hx) d,?_⟩⟩
  intro a ha s n
  have b : a ∈ powers D X := mem_powers.mpr ⟨ha,s⟩
  have e : f a ∈ a := by
    obtain ⟨x,c⟩ := n
    obtain ⟨i,k,rfl⟩ := hit x (s c)
    exact (mem_sep.mp (minimum (A := L.sep fun i => ev E i ∈ a) o sep_subset
      ⟨_,mem_sep.mpr ⟨k,c⟩⟩)).2
  exact ⟨_,e,pair_graphOn.mpr ⟨b,rfl⟩,fun _ t => (pair_graphOn.mp t).2⟩

def restricted (w : Selection D X) (s : A ⊆ X) : Selection D A where
  graph := w.graph
  member := w.member
  picks b hb l n := w.picks b hb (fun _ p => s (l p)) n

theorem infinite (m : ModelsZF D) (t : Theta D K) : omegaZ ⊆ K := by
  apply (t.2.1.notMem_iff_subset (show omegaZ.IsOrdinal from isOrdinal_toZFSet _)).mp
  intro e
  apply t.2.2.2.1
  apply Reduction.image_emb m t.1 (cantor_mem m) t.2.2.1
  apply emb_of_fn m t.1 (q := fun x => x) (by model) _ (fun _ _ _ _ v => v)
  intro i a
  have r := (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem_trans a e
  obtain ⟨n,rfl⟩ := omegaZ_cases r
  exact tag_real m n

theorem labels (m : ModelsZF D) (t : Theta D K) (hx : X ∈ D)
    (w : Selection D X) (no : ¬ Emb D K X) : Emb D X K := by
  let r (x : Z) := Boundary.position D K w.graph X x
  have h (x) (e : x ∈ X) : r x ∈ K ∧ Listing.Index D X w.graph (r x) x :=
    short_fiber m hx w t.2.1 no e
  have rfn : Fn D r := by
    have u := t.1
    have g := w.member
    unfold r Boundary.position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  exact emb_of_fn m hx rfn (fun _ e => (h _ e).1) fun x a y b eq =>
    value_unique w (eq ▸ (h x a).2) (h y b).2

end
end VerificationMaster.Coding
