import Descent.Mixture

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

/-- A table of unary tests over an ordinal, with countable consistency
checked on one common first coordinate. No selector of the table is given. -/
structure Table (D K L N R : Z) : Prop where
  zf : ModelsZF D
  dc : DC D
  base : IsMeasure D K N
  source : L ∈ D
  table : R ∈ D
  total : ∀ A ∈ powers D L, ∃ C ∈ powers D (prod K K), pair C A ∈ R
  neg : ∀ A ∈ powers D L, ∀ C ∈ powers D (prod K K), pair C A ∈ R →
    pair (prod K K \ C) (L \ A) ∈ R
  empty : ∀ s ∈ traces D L, ∀ t ∈ traces D (prod K K), (∀ A ∈ s, ∃ C ∈ t, pair C A ∈ R) →
    (¬ ∃ a ∈ L, ∀ A ∈ s, a ∈ A) →
      AE N fun i => ¬ ∃ z ∈ prod K K, left z = i ∧ ∀ C ∈ t, z ∈ C

def decode (D L R M : Z) := (powers D L).sep fun A => ∃ C ∈ M, pair C A ∈ R

def Above (N M : Z) := ∀ A ∈ N, AE M fun z => left z ∈ A

namespace Table
variable (r : Table D K L N R)
include r

theorem read_fn : Fn D (decode D L R) := by
  have m := r.zf
  have a := r.table
  have p := m.power _ r.source
  unfold decode
  model

theorem decision (u : IsMeasure D (prod K K) M) : Total D L (decode D L R M) := by
  intro A a
  obtain ⟨C,c,v⟩ := r.total A a
  rcases u.decides _ c with d|d
  · exact .inl (mem_sep.mpr ⟨a,_,d,v⟩)
  have g : L \ A ∈ powers D L :=
    mem_powers.mpr ⟨r.zf.difference r.source (mem_powers.mp a).1,fun _ i => (mem_sdiff.mp i).1⟩
  exact .inr (mem_sep.mpr ⟨g,_,d,r.neg _ a _ c v⟩)

theorem countable (u : IsMeasure D (prod K K) M) (p : Above N M) :
    Meets L (traces D L) (decode D L R M) := by
  have m := r.zf
  intro s w
  have d := r.read_fn.val u.internal
  let S := s ∩ decode D L R M
  have b : S ∈ traces D L := subset_count m w
    (m.intersection (countable_parts w).1 d) (fun _ i => (mem_inter.mp i).1)
    (fun _ i => (mem_sep.mp (mem_inter.mp i).2).1)
  obtain ⟨f,hf,k⟩ := TA.cover m r.dc u.internal r.table b ⟨_,u.unit⟩
    (fun _ t => (mem_sep.mp (mem_inter.mp t).2).2)
  let t := ZFSet.range fun n => (f n).val
  have ft : t ∈ CountableIn D M := range_small m u.internal hf (fun n => (f n).property)
  have e := small_mono ft u.onAlgebra
  have a : ∃ a ∈ L, ∀ A ∈ S, a ∈ A := by
    by_contra none
    obtain ⟨X,h,g⟩ := r.empty S b t e (fun A i => by
      obtain ⟨n,l⟩ := k A i
      exact ⟨_,mem_range.mpr ⟨n,rfl⟩,l⟩) none
    obtain ⟨Y,y,j⟩ := u.common m e
    obtain ⟨z,i,v,l⟩ := ((p X h).and u (AE.of_mem y)).get u
    exact g _ v ⟨z,i,rfl,fun _ b => j _ b ((countable_parts ft).2 b) l⟩
  obtain ⟨z,i,y⟩ := a
  exact ⟨z,i,fun _ l h => y _ (mem_inter.mpr ⟨l,h⟩)⟩

theorem measure (u : IsMeasure D (prod K K) M) (p : Above N M) :
    IsMeasure D L (decode D L R M) :=
  from_tests r.zf r.source (r.read_fn.val u.internal) sep_subset (r.decision u) (r.countable u p)

theorem read_iff (u : IsMeasure D (prod K K) M) (p : Above N M)
    (a : A ∈ powers D L) (c : C ∈ powers D (prod K K)) (e : pair C A ∈ R) :
    A ∈ decode D L R M ↔ C ∈ M := by
  refine ⟨fun z => ?_,fun b => mem_sep.mpr ⟨a,_,b,e⟩⟩
  apply (u.decides _ c).resolve_right
  intro b
  have g : L \ A ∈ powers D L :=
    mem_powers.mpr ⟨r.zf.difference r.source (mem_powers.mp a).1,fun _ i => (mem_sdiff.mp i).1⟩
  have x := r.measure u p
  have y : L \ A ∈ decode D L R M := mem_sep.mpr ⟨g,_,b,r.neg _ a _ c e⟩
  obtain ⟨_,i⟩ := x.nonempty (x.inter _ z _ y)
  exact (mem_sdiff.mp (mem_inter.mp i).2).2 (mem_inter.mp i).1

end Table

end
end VerificationMaster.Descent
