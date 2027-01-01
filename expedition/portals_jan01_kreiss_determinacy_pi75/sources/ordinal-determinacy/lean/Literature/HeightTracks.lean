import Literature.Contest
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


theorem uncountable (m : ModelsZF D) (k : OmegaOne D K) : omegaZ ∈ K := by
  by_contra h
  exact k.large (subset_count m (omega_small m (X := omegaZ) fun _ e => e) k.old
    (((isOrdinal_toZFSet _).notMem_iff_subset k.ord).mp h) fun _ e => e)

def fst (D n : Z) := ⋃₀ (omegaZ.sep fun i => ∃ j ∈ omegaZ, num D i j = n)
def snd (D n : Z) := ⋃₀ (omegaZ.sep fun j => ∃ i ∈ omegaZ, num D i j = n)

theorem decodes (m : ModelsZF D) (s : i ∈ omegaZ) (t : j ∈ omegaZ) :
    fst D (num D i j) = i ∧ snd D (num D i j) = j := by
  constructor
  · apply singleton_union s
    exact fun _ d => ⟨fun ⟨_,l,e⟩ => ((num_inj m d l s t).mp e).1,
      fun h => ⟨_,t,by rw [h]⟩⟩
  · apply singleton_union t
    exact fun _ d => ⟨fun ⟨_,l,e⟩ => ((num_inj m l d s t).mp e).2,
      fun h => ⟨_,s,by rw [h]⟩⟩

def boundAt (D t : Z) := ev t (num D (natZ 0) (natZ 0))
def rootAt (D t : Z) := ev t (num D (natZ 0) (natZ 1))
def levelAt (D t i : Z) := ev t (num D (natZ 1) i)
def replyAt (D t i j : Z) := ev t (num D (natZ 2) (num D i j))

def relation (D t : Z) := (prod omegaZ omegaZ).sep fun p =>
  replyAt D t (left p) (right p) ∈ omegaZ

def Valid (D K x y t : Z) :=
  boundAt D t ∈ K ∧ Ranks D x (boundAt D t) (levelAt D t) ∧
  Starts D x y (relation D t) (rootAt D t) ∧
  ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, replyAt D t i j ∈ omegaZ →
    Step D x y (relation D t) i j (replyAt D t i j)

theorem active (s : i ∈ omegaZ) (t' : j ∈ omegaZ) :
    pair i j ∈ relation D t ↔ replyAt D t i j ∈ omegaZ := by
  rw [relation,mem_sep,left_pair,right_pair]
  exact and_iff_right (pair_mem_prod.mpr ⟨s,t'⟩)

theorem sound (m : ModelsZF D) (k : OmegaOne D K) (a : x ∈ D) (b : y ∈ D)
    (h : t ∈ D) (v : Valid D K x y t) : height D K x ∈ height D K y := by
  have w := m.omega_mem
  have n := table_mem m
  have z := m.empty
  have one := natZ_mem m 1
  have two := natZ_mem m 2
  have r : relation D t ∈ D := by
    apply Rel.sep m (m.product w w)
    unfold replyAt num
    model
  have f : Fn D (levelAt D t) := by unfold levelAt num; model
  refine wins m k a b v.1 ⟨_,graph_mem m w f,?_⟩ r ?_ v.2.2.1
  · intro i d e
    rw [ev_graph d]
    exact ⟨(v.2.1 i d e).1,fun u s c => by rw [ev_graph s]; exact (v.2.1 i d e).2 u s c⟩
  · intro i s j d g
    have l := (active s d).mp g
    exact ⟨_,l,v.2.2.2 i s j d l⟩

end Heights
end
end UniversalDet.Literature
