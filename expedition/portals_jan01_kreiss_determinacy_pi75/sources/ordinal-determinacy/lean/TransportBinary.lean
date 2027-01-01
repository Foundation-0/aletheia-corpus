import SieveInventory
import TransportSample

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace Real
open Cutoffs
local notation "Bin" => (natZ 2)

open Classical in
def stream (x : Z) := graphOn omegaZ fun i => if i ∈ x then natZ 1 else natZ 0
def subset (y : Z) := omegaZ.sep fun i => ev y i = natZ 1

theorem query (x : Z) (i b : ℕ) : Sieve.bit (stream x) i b ↔ bit x i = b := by
  classical
  simp only [Sieve.bit,num_iff,at_iff,stream,pair_graphOn]
  unfold bit
  split
  · rename_i h
    exact ⟨fun ⟨_,_,rfl,rfl,_,k⟩ => (natZ_inj.mp (k.trans (ite_eq_left h))).symm,
      by rintro rfl; exact ⟨_,_,rfl,rfl,natZ_in_omega i,(ite_eq_left h).symm⟩⟩
  · rename_i h
    exact ⟨fun ⟨_,_,rfl,rfl,_,k⟩ => (natZ_inj.mp (k.trans (ite_eq_right h))).symm,
      by rintro rfl; exact ⟨_,_,rfl,rfl,natZ_in_omega i,(ite_eq_right h).symm⟩⟩

theorem binary (m : ModelsZF W) :
    Correspondence W (Cantor W) (sequences W Bin) stream subset := by
  classical
  have w := m.omega_mem
  have lo : natZ 0 ∈ Bin := natZ_lt.mpr (by decide)
  have hi : natZ 1 ∈ Bin := natZ_lt.mpr (by decide)
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have c := natZ_mem m 2
  have f : Fn W stream := by unfold stream; model
  have g : Fn W subset := by unfold subset; model
  have t (x : Z) (hx : x ∈ Cantor W) : stream x ∈ sequences W Bin :=
    word.mpr ⟨f.val (mem_powers.mp hx).1,graph_fn fun _ _ => by split <;> assumption⟩
  have u (x : Z) (hx : x ∈ sequences W Bin) : subset x ∈ Cantor W :=
    mem_powers.mpr ⟨g.val (word.mp hx).1,sep_subset⟩
  refine ⟨cantor_mem m,sequences_in m c,f,g,t,u,?_,?_⟩
  · intro x hx
    ext i
    rw [subset,mem_sep]
    constructor
    · rintro ⟨r,e⟩
      rw [stream,ev_graph r] at e
      by_contra k
      rw [ite_eq_right k] at e
      exact Nat.zero_ne_one (natZ_inj.mp e)
    · intro r
      have y := (mem_powers.mp hx).2 r
      exact ⟨y,by rw [stream,ev_graph y,ite_eq_left r]⟩
  · intro x hx
    have l := (word.mp hx).2
    refine graph_ext (word.mp (t _ (u _ hx))).2 l ?_
    intro i k
    rw [stream,ev_graph k]
    split
    · rename_i e; exact (mem_sep.mp e).2.symm
    rename_i e
    obtain ⟨j,d,r⟩ := natZ_cases (value l k)
    have z : j ≠ 1 := by rintro rfl; exact e (mem_sep.mpr ⟨k,r.symm⟩)
    have v : j = 0 := by omega
    rwa [←v]

theorem to_binary (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W J V)
    (s : ImageOf W (Cantor W) J) (c : Criterion W I U (Cantor W) J V) :
    Criterion W I U (sequences W Bin) J V :=
  let e := binary m
  Boundary.criterion m u v e.right
    (ImageOf.comp m e.right (e.symm.onto m) s)
    fun t => (c.2.1.mp t).image m u e.left e.right (e.onto m)

theorem fine (m : ModelsZF W) (a : Boundary.AD W) (u : IsMeasure W I U) (o : Wellorderable W I)
    (v : FineMeasure W (sequences W Bin) V) :
    Criterion W I U (sequences W Bin) (CountableIn W (sequences W Bin)) V := by
  have e := (binary m).symm
  have r := e.sample m
  have s := (Stronger.martin_part m a).2.1 I U o u
  have t := (s.2 _ (e.fine m v)).1
  exact to_binary m u v.measure (ImageOf.comp m e.right (countable_image m) (r.symm.onto m))
    (r.via m u v.measure (ImageOf.comp m e.right (countable_image m) (r.symm.onto m)) e.right t)
end Real


end
end SieveTransport
