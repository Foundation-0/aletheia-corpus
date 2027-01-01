import Literature.Cut
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game


def Limit (i : Z) := (∃ j ∈ i, j = j) ∧ ∀ j ∈ i, insert j j ∈ i
def Fixed (f : Z → Z) (i : Z) := Limit i ∧ ∀ j ∈ i, f j ∈ i
def points (K : Z) (f : Z → Z) := K.sep (Fixed f)
def advance (f : Z → Z) (i : Z) := insert i i ∪ ⋃₀ (im i fun j => insert (f j) (f j))

theorem either_union (o : i.IsOrdinal) (p : j.IsOrdinal) : i ∪ j = i ∨ i ∪ j = j := by
  by_cases e : i ∈ j
  · right
    ext v
    exact mem_union.trans ⟨fun r => r.elim (fun t => p.mem_trans t e) id,Or.inr⟩
  left
  ext v
  exact mem_union.trans ⟨fun r => r.elim id (fun a => (o.notMem_iff_subset p).mp e a),Or.inl⟩

theorem next_le (o : i.IsOrdinal) (e : j ∈ i) : insert j j ⊆ i := by
  intro v h
  rcases mem_insert_iff.mp h with rfl|a
  · exact e
  exact o.mem_trans a e

variable {f : Z → Z}
theorem advance_step (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (hf : Fn D f)
    (l : ∀ i ∈ K, f i ∈ K) (a : i ∈ K) :
    advance f i ∈ K ∧ i ∈ advance f i ∧ ∀ j ∈ i, insert j j ∈ advance f i ∧ f j ∈ advance f i := by
  have d : Fn D (fun j => insert (f j) (f j)) := by uniform
  have y := bounded_image m ad k (k.small _ a) d (fun _ e => k.next m (l _ (k.ord.mem_trans e a)))
  have b := k.next m a
  refine ⟨?_,mem_union.mpr (.inl (mem_insert _ _)),?_⟩
  · rcases either_union (k.ord.mem b) (k.ord.mem y) with e|e <;> unfold advance <;> rwa [e]
  intro j h
  refine ⟨mem_union.mpr (.inl ?_),mem_union.mpr (.inr (mem_sUnion.mpr
    ⟨_,im_iff.mpr ⟨_,h,rfl⟩,mem_insert _ _⟩))⟩
  exact (isOrdinal_succ ((k.ord.mem a).mem h)).mem_of_subset_of_mem (k.ord.mem b)
    (next_le (k.ord.mem a) h) (mem_insert _ _)

theorem points_club (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (hf : Fn D f)
    (l : ∀ i ∈ K, f i ∈ K) : points K f ∈ D ∧ Club K (points K f) := by
  have old : points K f ∈ D := by
    apply Rel.sep m k.old
    unfold Fixed Limit
    repeat' first | apply hf.use | modelStep | uniform
  refine ⟨old,sep_subset,?_,?_⟩
  · intro a ha
    have zero := m.empty
    have step : Fn D (fun r => advance f (right r)) := by
      apply Tm.join m
      · unfold right; uniform
      apply Tm.union m
      apply Tm.image (q := fun _ j => insert (f j) (f j)) m
      · unfold right; uniform
      uniform
    obtain ⟨p,⟨g,b,t⟩,h,e⟩ := recurse m (m.trans _ k.old (k.next m ha))
      (g := fun _ => advance f) step
    have u (n : ℕ) : p n ∈ K := by
      induction n with
      | zero => rw [h]; exact k.next m ha
      | succ n ih => rw [e]; exact (advance_step m ad k hf l ih).1
    have s : ⋃₀ (im omegaZ g) ∈ K := by
      apply bounded_image m ad k (omega_small m (X := omegaZ) fun _ z => z) b
      intro i hi
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      rw [t]
      exact u n
    have inc (n : ℕ) : p n ⊆ ⋃₀ (im omegaZ g) :=
      fun _ w => mem_sUnion.mpr ⟨_,im_iff.mpr ⟨_,natZ_in_omega n,t n⟩,w⟩
    have aa := inc 0 (show a ∈ p 0 by rw [h]; exact mem_insert _ _)
    have cl (i : Z) (v : i ∈ ⋃₀ (im omegaZ g)) :
        insert i i ∈ ⋃₀ (im omegaZ g) ∧ f i ∈ ⋃₀ (im omegaZ g) := by
      obtain ⟨j,hj,w⟩ := mem_sUnion.mp v
      obtain ⟨r,q,rfl⟩ := im_iff.mp hj
      obtain ⟨n,rfl⟩ := omegaZ_cases q
      rw [t] at w
      have y := (advance_step m ad k hf l (u n)).2.2 i w
      rw [← e n] at y
      exact ⟨inc _ y.1,inc _ y.2⟩
    exact ⟨_,mem_sep.mpr ⟨s,⟨⟨_,aa,rfl⟩,fun i v => (cl i v).1⟩,fun i v => (cl i v).2⟩,aa⟩
  intro a ha live co
  have cl (i : Z) (hi : i ∈ a) : insert i i ∈ a ∧ f i ∈ a := by
    obtain ⟨b,u,g,v⟩ := co i hi
    have y := (mem_sep.mp u).2
    exact ⟨(k.ord.mem ha).mem_trans (y.1.2 i g) v,(k.ord.mem ha).mem_trans (y.2 i g) v⟩
  exact mem_sep.mpr ⟨ha,⟨live.elim (fun _ h => ⟨_,h,rfl⟩),fun i v => (cl i v).1⟩,fun i v => (cl i v).2⟩

end Game

end
end UniversalDet.Literature
