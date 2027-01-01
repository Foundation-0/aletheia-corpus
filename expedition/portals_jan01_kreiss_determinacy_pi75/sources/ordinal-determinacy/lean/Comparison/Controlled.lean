import Comparison.OrdJob

/-! The generated set consists exactly of the named elements,
the new index and the range of the old witness sequence. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Control
variable {R S P n k j x y p q r l G : Z}


def values (Y f : Z) := Y.sep fun y => ∃ n ∈ omegaZ, pair n y ∈ f
def hull (Y H b f : Z) := insert b ((H ∩ Y) ∪ values Y f)

theorem mem_hull : z ∈ hull Y H b f ↔
    z = b ∨ (z ∈ H ∧ z ∈ Y) ∨ (z ∈ Y ∧ ∃ n ∈ omegaZ, pair n z ∈ f) := by
  rw [hull,mem_insert_iff,mem_union,mem_inter,values,mem_sep]

theorem values_small (m : ModelsZF D) (hy : Y ∈ D) (hf : f ∈ sequences D Y) :
    values Y f ∈ CountableIn D Y := by
  obtain ⟨x,hx,rfl⟩ := as_play hf
  have eq : values Y (playZ x) = ZFSet.range (fun n => (x n).val) := by
    ext z
    rw [values,mem_sep,mem_range]
    constructor
    · rintro ⟨_,i,hi,e⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      exact ⟨_,(seqZ_apply _ _ _).mp e⟩
    rintro ⟨n,rfl⟩
    exact ⟨(x n).property,_,natZ_in_omega n,(seqZ_apply _ _ _).mpr rfl⟩
  rw [eq]
  exact range_small m hy hx (fun n => (x n).property)

theorem hull_small (c : Arena D I Y U) (sub : I ⊆ Y) (v : Witness D I Y U H A b f)
    (h : H ∈ CountableIn D M) : hull Y H b f ∈ CountableIn D Y :=
  adjoin_countable c.zf c.domain (combine_small c.zf c.dc c.domain (trace_small c.zf c.domain h)
    (values_small c.zf c.domain v.play)) (sub v.index)

def constant (I G z : Z) := filterPairs (prod I G) (fun _ k => k = z)
def identity (I : Z) := filterPairs (prod I I) (fun i k => k = i)

theorem constant_fn (hz : z ∈ G) : IsFunc I G (constant I G z) := by
  refine ⟨by unfold constant filterPairs; exact sep_subset,?_⟩
  intro i hi
  exact ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hz⟩,rfl⟩,fun _ k =>
    (pair_filterPairs.mp k).2⟩

theorem identity_fn : IsFunc I I (identity I) := by
  refine ⟨by unfold identity filterPairs; exact sep_subset,?_⟩
  intro i hi
  exact ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hi⟩,rfl⟩,fun _ k =>
    (pair_filterPairs.mp k).2⟩

theorem basic (m : ModelsZF D) (dc : DC D) (hi : I ∈ D) (hg : G ∈ D) :
    Prepare D (fun _ H => identity I ∈ H ∧ ∀ z ∈ G, z ∈ H → constant I G z ∈ H) := by
  have p : Definable (α := Fin 0) (fun _ _ i k => k = i) := by intro β g i k; firstOrder
  have q : Formula3 (k := 0) (fun _ _ a _ k => k = a) := by intro β g a i k; firstOrder
  have v : InModel D (Fin.elim0 : Fin 0 → Z) := fun i => Fin.elim0 i
  exact Prepare.both m dc (Prepare.named m (internal_pairs m (m.product hi hi) (@p) v))
    (Prepare.graphs m hg (m.product hi hg) (@q) v)

theorem control (c : Arena D I Y U) (o : I.IsOrdinal) :
    Prepare D (fun _ H => ∀ A b f, Witness D I Y U H A b f →
      Controlled I H (hull Y H b f) b) := by
  obtain ⟨G,g⟩ := bound c.zf c.domain
  apply (Prepare.both c.zf c.dc (basic c.zf c.dc c.index g.old)
    (Prepare.both c.zf c.dc (lock_ready c g) (minima_ready c g))).refine_of
  rintro _ _ _ H _ _ ⟨⟨id,con⟩,reads⟩ A b f w z h hz
  rcases mem_hull.mp h with rfl|⟨a,k⟩|⟨k,n,hn,e⟩
  · exact ⟨_,id,I,o,identity_fn,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w.index,w.index⟩,rfl⟩⟩
  · have p := g.above _ k hz
    exact ⟨_,con z p a,G,g.ord,constant_fn p,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w.index,p⟩,rfl⟩⟩
  · obtain ⟨F,t,j,r⟩ := read_coord c g w reads hn (g.above _ k hz) e
    exact ⟨_,t,G,g.ord,j,r⟩
end Control

end
end UniversalDet.TA
