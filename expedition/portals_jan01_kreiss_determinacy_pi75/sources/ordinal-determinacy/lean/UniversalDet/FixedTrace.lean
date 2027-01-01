import UniversalDet.FixedTest

/-!
# Traces of a club

A trace contains the empty set. It contains the members of each of
its countable subsets of U, and can extend each such subset to include
any given point of U on the trace. The club meets these countably many
requests one at a time. DC then produces a chain covering the trace.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

def Included (a b : Z) := ∀ x ∈ a, x ∈ b

def Suitable (U V w z : Z) :=
  w ∈ z ∧ (∀ a ∈ z, a ∈ V → Included a z) ∧
    ∀ a ∈ z, a ∈ V → ∀ x ∈ z, x ∈ U →
      ∃ b ∈ z, b ∈ V ∧ x ∈ b ∧ Included a b

def Reaches (V z C : Z) :=
  ∀ a ∈ z, a ∈ V → ∃ b ∈ z, b ∈ V ∧ Included a b ∧ b ∈ C

theorem empty_count (m : ModelsZF M) : (∅ : Z) ∈ CountableIn M U :=
  mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => (notMem_empty _ k).elim),m.empty⟩,
    .inl (fun ⟨_,h,_⟩ => notMem_empty _ h)⟩

theorem Reaches.trace (m : ModelsZFC M) (hu : U ∈ M) (hv : V = CountableIn M U)
    (cl : ClosedUnbounded M U C) (hz : z ∈ CountableIn M X)
    (ok : Suitable U V ∅ z) (r : Reaches V z C) : z ∩ U ∈ C := by
  have em : (∅ : Z) ∈ V := hv.symm ▸ empty_count m.1
  obtain ⟨a0,h0,_,_,h⟩ := r _ ok.1 em
  have iz := (countable_parts hz).1
  let B := C ∩ z
  have hb : B ∈ M := m.1.intersection cl.member iz
  let O := (prod B z).sep fun e =>
    ∃ a ∈ B, ∃ x ∈ z, e = pair a x ∧ (x ∈ U → x ∈ a)
  have ho : O ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
        ∃ a ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair a x ∧
          (x ∈ v (some 2) → x ∈ a)) := by firstOrder
    exact code.sep m.1 (m.1.product hb iz) ![B,z,U]
      (by intro i; fin_cases i; exact hb; exact iz; exact hu)
  have add (a) (ha : a ∈ B) (x) (hx : x ∈ z) :
      ∃ b ∈ B, relates (refinement B) b a ∧ pair b x ∈ O := by
    by_cases k : x ∈ U
    · obtain ⟨ca,za⟩ := mem_inter.mp ha
      have av : a ∈ V := hv.symm ▸ cl.domain ca
      obtain ⟨b,zb,bv,xb,hb'⟩ := ok.2.2 a za av x hx k
      obtain ⟨d,zd,_,bd,cd⟩ := r b zb bv
      have mem : d ∈ B := mem_inter.mpr ⟨cd,zd⟩
      exact ⟨d,mem,(refines mem ha).mpr (fun y hy => bd y (hb' y hy)),
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨mem,hx⟩,_,mem,_,hx,rfl,fun _ => bd x xb⟩⟩
    exact ⟨a,ha,(refines ha ha).mpr (fun _ u => u),
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,hx⟩,_,ha,_,hx,rfl,fun h' => (k h').elim⟩⟩
  obtain ⟨f,hf,desc,all⟩ := cover_countable (refinement_base m.1 hb) (dc_zfc m) ho hz
    ⟨_,ok.1⟩ ⟨_,mem_inter.mpr ⟨h,h0⟩⟩ add
  have inc (n) := (refines (f (n+1)).property (f n).property).mp (desc n)
  have result := cl.closed (fun n => (f n).val) hf
    (fun n => (mem_inter.mp (f n).property).1) inc
  have eq : z ∩ U = ⋃₀ ZFSet.range (fun n => (f n).val) := by
    ext x
    rw [mem_inter,mem_sUnion]
    constructor
    · rintro ⟨hx,k⟩
      obtain ⟨n,hn⟩ := all x hx
      obtain ⟨_,_,_,_,e,u⟩ := (mem_sep.mp hn).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨_,mem_range.mpr ⟨n,rfl⟩,u k⟩
    rintro ⟨a,ha,hx⟩
    obtain ⟨n,rfl⟩ := mem_range.mp ha
    obtain ⟨ca,za⟩ := mem_inter.mp (f n).property
    exact ⟨ok.2.1 _ za (hv.symm ▸ cl.domain ca) x hx,(countable_parts (cl.domain ca)).2 hx⟩
  rwa [eq]

end
end UniversalDet.Fixed
