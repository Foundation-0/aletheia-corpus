import Foundations.InternalSeed

/-! Realize all the decisions of a countably complete ultrafilter
on one countable sample by a single point. The list of choices is
constructed in the model quantifying over lists. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {M I C U a : Z} {ι : Type}

def Realizes (a U x : Z) := ∀ A ∈ a, A ∈ U ↔ x ∈ A

def Picks (I U A B : Z) :=
  (A ∈ U ∧ B = A) ∨ (A ∉ U ∧ (∀ x ∈ B, x ∈ I) ∧ ∀ x ∈ I, x ∈ B ↔ x ∉ A)

open scoped Classical in
theorem picks_iff {A B : Z} : Picks I U A B ↔ B = if A ∈ U then A else I \ A := by
  by_cases h : A ∈ U
  · simp [Picks,h]
  rw [ite_eq_right h]
  constructor
  · rintro (⟨k,_⟩|⟨_,sub,e⟩)
    · exact (h k).elim
    ext z
    exact ⟨fun u => mem_sdiff.mpr ⟨sub z u,(e z (sub z u)).mp u⟩,fun u =>
      (e z (mem_sdiff.mp u).1).mpr (mem_sdiff.mp u).2⟩
  rintro rfl
  exact .inr ⟨h,fun _ u => (mem_sdiff.mp u).1,fun _ k => mem_sdiff.trans (and_iff_right k)⟩

theorem signed (m : ModelsZF M) (hi : I ∈ M) (hc : C ∈ M) (hu : U ∈ M)
    (u : Ultra M I C U) (p : Play (El C)) (hp : playZ p ∈ M) :
    ∃ f : ℕ → Z, seqZ f ∈ M ∧ (∀ n, f n ∈ U) ∧ ∀ n, Picks I U (p n).val (f n) := by
  classical
  let f := fun n => if (p n).val ∈ U then (p n).val else I \ (p n).val
  have k (n : ℕ) : f n ∈ U := by
    unfold f
    split
    · assumption
    next h => exact (u.decides _ (p n).property).resolve_left h
  refine ⟨f,?_,k,fun _ => picks_iff.mpr rfl⟩
  have e : seqZ f = (prod omegaZ U).sep (fun z =>
      ∃ i ∈ omegaZ, ∃ A ∈ C, ∃ B ∈ U, z = pair i B ∧ pair i A ∈ playZ p ∧ Picks I U A B) := by
    ext z
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,k n⟩,_,natZ_in_omega n,
        _,(p n).property,_,k n,rfl,mem_range.mpr ⟨n,rfl⟩,picks_iff.mpr rfl⟩
    intro h
    obtain ⟨i,_,A,_,B,_,rfl,l,t⟩ := (mem_sep.mp h).2
    obtain ⟨n,q⟩ := mem_range.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact mem_range.mpr ⟨n,congrArg (pair (natZ n)) (picks_iff.mp t).symm⟩
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ i ∈ v (some 0), ∃ A ∈ v (some 1), ∃ B ∈ v (some 2),
        v none = pair i B ∧ pair i A ∈ v (some 3) ∧ Picks (v (some 4)) (v (some 2)) A B) := by
    unfold Picks
    firstOrder
  rw [e]
  exact c.sep m (m.product m.omega_mem hu) ![omegaZ,C,U,playZ p,I]
    (by intro i; fin_cases i; exact m.omega_mem; exact hc; exact hu; exact hp; exact hi)

theorem principal (m : ModelsZF M) (hi : I ∈ M) (hc : C ∈ M) (hu : U ∈ M)
    (u : Ultra M I C U) (ha : a ∈ CountableIn M C) : ∃ x ∈ I, Realizes a U x := by
  by_cases ne : a.Nonempty
  · obtain ⟨p,hp,e⟩ := enumerates ha ne
    obtain ⟨f,h,k,t⟩ := signed m hi hc hu u p hp
    have g := u.complete f h k
    have b : (meet I f).Nonempty := by
      by_contra q
      have z : meet I f = ∅ := by
        ext x
        exact ⟨fun v => (q ⟨_,v⟩).elim,fun v => (notMem_empty _ v).elim⟩
      exact u.proper (z ▸ g)
    obtain ⟨x,l⟩ := b
    obtain ⟨i,r⟩ := mem_sep.mp l
    refine ⟨x,i,fun A hA => ?_⟩
    have b := (countable_parts ha).2 hA
    rw [← e] at hA
    obtain ⟨n,d⟩ := (filterZ_mem _ b).mp hA
    have q := t n
    rw [d] at q
    rcases q with ⟨l,z⟩|⟨l,_,z⟩
    · exact iff_of_true l (show x ∈ (⟨A,b⟩ : El C).val from z ▸ r n)
    exact iff_of_false l ((z x i).mp (r n))
  have non : I.Nonempty := by
    by_contra q
    have z : I = ∅ := by
      ext x
      exact ⟨fun v => (q ⟨_,v⟩).elim,fun v => (notMem_empty _ v).elim⟩
    exact u.proper (z ▸ u.unit)
  obtain ⟨x,l⟩ := non
  exact ⟨_,l,fun _ h => (ne ⟨_,h⟩).elim⟩

end
end UniversalDet.Foundations.Point
