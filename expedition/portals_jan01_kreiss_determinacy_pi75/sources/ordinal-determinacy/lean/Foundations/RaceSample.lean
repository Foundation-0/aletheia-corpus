import Foundations.RacePlay

/-! The countable sample needs only one seed. Once it contains
the path it contains all stored records, hence all shift graphs. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}
open Band
variable {C Q R S T E K U V G F A B I J L H D a w : Z}

theorem sample (m : ModelsZFC M) (u : UnboundedSupercompacts M) (i : a ∈ M) :
    ∃ C, a ∈ C ∧ Supply C ∧ ∃ H T ρ, Copy.Sample M C H T ρ := by
  have l : Limit.Packing.Lists M omegaZ ({a} : Z) := by
    refine ⟨_,m.1.sing (m.1.ordered (natZ_mem m.1 0) i),?_,?_⟩
    · intro x y z f g
      exact (pair_inj.mp ((mem_singleton.mp f).trans (mem_singleton.mp g).symm)).2
    intro x h
    obtain rfl := mem_singleton.mp h
    exact ⟨_,natZ_in_omega 0,mem_singleton.mpr rfl⟩
  obtain ⟨C,g,z,h⟩ := enlarge m u (m.1.sing i) l
  exact ⟨C,g (mem_singleton.mpr rfl),z,h⟩

structure Listed (C : Z) (s : State) : Prop where
  cache : s.cache ∈ C
  rank : s.s.a ∈ C

structure Logged (C : Z) (s : State) (t : Round) : Prop where
  node : t.r.t ∈ C
  support : t.r.H ∈ C
  oddGraph : t.r.G ∈ C
  reply : t.a.I ∈ C
  next : t.j t.b.I ∈ C
  low : t.b.I ∈ C
  evenGraph : graphOn s.s.d.Q t.j ∈ C

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t) (d : Supply C) (v : playZ r ∈ C)
include h d v

theorem listed (n : ℕ) : Listed C (c n) := by
  have p := d.eval v (d.nat n) (isFunc_unique (play_isFunc r)) ((at_nat r n).mpr rfl)
  rw [h.trace] at p
  obtain ⟨k,w⟩ := d.parts p
  exact ⟨(d.parts w).2,(d.parts (d.parts (d.parts k).2).2).2⟩

theorem logged (n : ℕ) : Logged C (c n) (t n) := by
  have l := (h.pre (n+1)).src
  have e := l.save n (by rw [h.length]; omega)
  have p := d.eval (h.listed d v (n+1)).cache (d.nat n) l.unique e
  rw [h.previous (Nat.lt_succ_self n)] at p
  obtain ⟨a,b⟩ := d.parts p
  obtain ⟨f,g⟩ := d.parts a
  obtain ⟨i,j⟩ := d.parts b
  obtain ⟨u,w⟩ := d.parts (d.parts f).2
  exact ⟨u,(d.parts w).1,(d.parts w).2,(d.parts g).1,
    (d.parts (d.parts (d.parts i).1).2).1,(d.parts j).1,(d.parts j).2⟩

end Execution

end
end UniversalDet.Foundations.Race
