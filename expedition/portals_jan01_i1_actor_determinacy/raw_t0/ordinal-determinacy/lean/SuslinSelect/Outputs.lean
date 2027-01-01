import SuslinSelect.Prefixes

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
def output (D K T x : Z) := omegaZ.sep fun i =>
  ∃ n ∈ omegaZ, i ∈ n ∧ ∃ y ∈ Cantor D, ∃ t ∈ sequences D K,
    Best D K T x y t n ∧ i ∈ y

def labels (D K T x : Z) := (prod omegaZ K).sep fun p =>
  ∃ i ∈ omegaZ, ∃ n ∈ omegaZ, i ∈ n ∧ ∃ y ∈ Cantor D, ∃ t ∈ sequences D K,
    Best D K T x y t n ∧ p = pair i (ev t i)

theorem output_fn (m : ModelsZF D) (h : Closed D K T) : Fn D (output D K T) := by
  have b := h.old
  have w := m.omega_mem
  have c := cantor_mem m
  have d := sequences_in m h.labels
  unfold output Best Agree At
  model

theorem labels_old (m : ModelsZF D) (h : Closed D K T) (a : x ∈ Cantor D) :
    labels D K T x ∈ D := by
  have b := h.old
  have w := m.omega_mem
  have c := cantor_mem m
  have d := sequences_in m h.labels
  have r := (mem_powers.mp a).1
  apply Rel.sep m (m.product w h.labels)
  unfold Best Agree At
  model

theorem Best.matches (c : Closed D K T) (p : n ∈ omegaZ) (q : j ∈ omegaZ)
    (h : Best D K T x y t n) (r : Best D K T x z u j)
    (a : i ∈ n) (b : i ∈ j) : (i ∈ y ↔ i ∈ z) ∧ ev t i = ev u i := by
  have o := isOrdinal_toZFSet Ordinal.omega0
  rcases (o.mem p).mem_trichotomous (o.mem q) with l|l|l
  · exact h.unique c p (r.down ((o.mem q).subset_of_mem l)) i a
  · subst j
    exact h.unique c p r i a
  exact (h.down ((o.mem p).subset_of_mem l)).unique c q r i b

theorem Best.bit (c : Closed D K T) (p : n ∈ omegaZ) (h : Best D K T x y t n)
    (a : i ∈ n) : i ∈ output D K T x ↔ i ∈ y := by
  constructor
  · intro q
    obtain ⟨_,_,l,b,_,_,_,_,r,g⟩ := mem_sep.mp q
    exact (h.matches c p l r a b).1.mpr g
  obtain ⟨_,e,f⟩ := c.types h.1
  exact fun g => mem_sep.mpr ⟨(mem_powers.mp e).2 g,n,p,a,y,e,t,f,h,g⟩

theorem Best.label (c : Closed D K T) (p : n ∈ omegaZ) (h : Best D K T x y t n)
    (a : i ∈ n) : pair i z ∈ labels D K T x ↔ z = ev t i := by
  constructor
  · intro q
    obtain ⟨_,_,_,_,l,b,_,_,_,_,r,g⟩ := mem_sep.mp q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp g
    exact (h.matches c p l r a b).2.symm
  obtain ⟨_,e,f⟩ := c.types h.1
  have w := (isOrdinal_toZFSet Ordinal.omega0).mem_trans a p
  rintro rfl
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨w,value (stream.mp f).2 w⟩,i,w,n,p,a,y,e,t,f,h,rfl⟩

end
end VerificationMaster.SuslinSelect
