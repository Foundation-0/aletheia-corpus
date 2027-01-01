import SuslinSelect.Flatten

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD
variable {J : Z}

/-- The same ordinal K works for all positive relations. In addition
to inclusion, we identify the precise domain of the subrelation. -/
def FixedPairs (D K U P : Z) :=
  ∀ A ∈ pos D U P, ∀ R ∈ D, R ⊆ prod A (Cantor D) →
    (∀ x ∈ A, ∃ y ∈ Cantor D, pair x y ∈ R) →
    ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ T, Closed D K T ∧
      (∀ x ∈ Cantor D, ∀ y ∈ Cantor D, Projection D K T x y → pair x y ∈ R) ∧
      (∀ x ∈ Cantor D, x ∈ B ↔ ∃ y ∈ Cantor D, Projection D K T x y)

/-- Countable completeness is applied only to an internal sequence
of rank complements of the explicitly coded finite approximations.
The norm may have an extra top class outside the measured set. -/
theorem fixed_of_rank (d : Bound D K) (ad : AD D) (o : J.IsOrdinal)
    (u : IsMeasure D I U) (hp : P ∈ D) (p : IsFunc (Cantor D) J P)
    (q : Represented D K fun x y => ev P x ∈ ev P y) : FixedPairs D K U P := by
  let m := d.zf
  intro A a R b s l
  have c := (mem_powers.mp (mem_sep.mp a).1).2
  have old := firstRank_old m hp
  obtain ⟨z,e,t,k⟩ := Sparse.thin m ad old (firstRank_func m p) o (flatten_mem m c b s)
  obtain ⟨f,h⟩ := paths m old
  have covered (i) (w : i ∈ omegaZ) (x) (j : x ∈ Cantor D) (y) (v : y ∈ Cantor D)
      (n : pair z (link D (natZ 0) x y) ∈ f i) : pair x y ∈ R :=
    (flatten_iff m c s j v).mp (t ((h.output m old e (links m 0 j v).1).mpr ⟨i,w,n⟩))
  have sub (i) (w : i ∈ omegaZ) : domainAt D z f i ⊆ A := by
    intro x v
    obtain ⟨j,y,o,n⟩ := mem_sep.mp v
    exact (pair_mem_prod.mp (s (covered _ w _ j _ o n))).1
  obtain ⟨i,w,H⟩ := one_length m u hp (domain_fn m e h.old) sub a (covers_ranks m hp c s l e t k h)
  obtain ⟨T,g,j⟩ := h.sectionRep d (firstRank_rel d q) e w
  refine ⟨_,H,sub i w,_,g,fun x hx y hy v => covered _ w x hx y hy ((j _ hx _ hy).mpr v),?_⟩
  intro x v
  rw [domainAt,mem_sep,and_iff_right v]
  exact exists_congr fun y => and_congr_right fun b => j x v y b

theorem FixedPairs.dense (m : ModelsZF D) (f : FixedPairs D K U P) : DensePairs D U P := by
  intro A a R b s l
  obtain ⟨B,t,v,T,c,h,e⟩ := f A a R b s l
  have rep : Represented D K (Projection D K T) := ⟨_,c,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨S,g,j⟩ := represented_set m rep
  refine ⟨_,t,v,_,g,?_,?_⟩
  · intro z v
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (g.2.1 v)
    obtain ⟨a,b,k⟩ := (j x y).mp v
    exact h _ a _ b k
  intro x u
  have k := (mem_powers.mp (mem_sep.mp t).1).2 u
  obtain ⟨y,b,n⟩ := (e x k).mp u
  exact ⟨_,b,(j x y).mpr ⟨k,b,n⟩⟩

theorem dense_of_rank (m : ModelsZF D) (ad : AD D) (o : J.IsOrdinal)
    (u : IsMeasure D I U) (hp : P ∈ D) (p : IsFunc (Cantor D) J P)
    (r : StrictSuslin D P) : DensePairs D U P := by
  obtain ⟨K,d,q⟩ := r.bound m
  exact (fixed_of_rank d ad o u hp p q).dense m

theorem uniform_of_rank (m : ModelsZF D) (ad : AD D) (o : J.IsOrdinal)
    (u : IsMeasure D I U) (hp : P ∈ D) (p : IsFunc (Cantor D) J P)
    (r : StrictSuslin D P) : Pullback.Uniform D U P :=
  uniform m (dense_of_rank m ad o u hp p r)

end
end VerificationMaster.SuslinSelect
