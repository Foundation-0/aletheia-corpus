import UniversalDet.SearchEncoding
import UniversalDet.GraphTools

/-!
# Decoding the table test

A trace is a literal subset of the support. Its elements at the seed are
images of individual letters. The two full sequences need not themselves
be images of any ground sequences.
-/
namespace UniversalDet.Search.Code
noncomputable section

structure Numbers (c : Parameters) : Prop where
  omega : c 12 = omegaZ
  zero : c 13 = natZ 0

variable {c : Parameters} {a : Z} {sub : c 1 ⊆ c 0}
  {r t : El (c 0)} {s : Bool} {x : Play (El (c 1))} {p : Play (El (c 0))}

theorem at_nat {D : Z} (z : Play (El D)) (n : ℕ) {y : Z} :
    ZFSet.pair (natZ n) y ∈ playZ z ↔ (z n).val = y :=
  seqZ_apply _ _ _

theorem index_lt {n : ℕ} {i : Z} (hi : i ∈ natZ n) : ∃ m < n, natZ m = i := by
  obtain ⟨o,ho,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp (ho.trans (Ordinal.natCast_lt_omega0 n))
  exact ⟨m,Nat.cast_lt.mp ho,rfl⟩

theorem test_of_local (num : Numbers c) (ha : a ⊆ c 0) (h : Local (tables c sub) (trace c a) r t s x p) :
    test c a r.val t.val (playZ x) (playZ p) s := by
  refine ⟨h.valid,?_,?_,?_⟩
  · intro n hn
    rw [num.omega] at hn
    obtain ⟨k,rfl⟩ := omegaZ_cases hn
    refine ⟨(p k).val,h.cond_mem k,(at_nat p k).mpr rfl,h.cond k,
      ⟨(x k).val,h.input_mem k,(at_nat x k).mpr rfl,h.reads k⟩,?_⟩
    intro i hi
    obtain ⟨m,hm,rfl⟩ := index_lt hi
    exact ⟨(p m).val,h.cond_mem m,(at_nat p m).mpr rfl,h.descending m k hm⟩
  · intro d hd hrd
    have hsub : d ∈ c 0 := by
      exact ha hd
    obtain ⟨k,hk⟩ := h.meet ⟨d,hsub⟩ hd hrd
    rw [num.omega]
    exact ⟨natZ k,natZ_in_omega k,(p k).val,h.cond_mem k,(at_nat p k).mpr rfl,hk⟩
  · rw [num.zero]
    exact ⟨(p 0).val,h.cond_mem 0,(at_nat p 0).mpr rfl,h.verdict⟩

theorem local_of_test (num : Numbers c) (hr : r.val ∈ a) (ht : t.val ∈ a)
    (h : test c a r.val t.val (playZ x) (playZ p) s) :
    Local (tables c sub) (trace c a) r t s x p := by
  obtain ⟨hv,hc,hm,hv0⟩ := h
  rw [num.omega] at hc hm
  rw [num.zero] at hv0
  let T := tables c sub
  have fixed (k : ℕ) : (p k).val ∈ a ∧ T.condition r (p k) ∧ (x k).val ∈ a ∧
      T.reads r t (p k) k (x k) ∧ ∀ i < k, T.below r (p k) (p i) := by
    obtain ⟨q,hq,hqp,hcq,⟨y,hy,hyx,hyc⟩,hdesc⟩ := hc _ (natZ_in_omega k)
    obtain rfl := (at_nat p k).mp hqp
    obtain rfl := (at_nat x k).mp hyx
    refine ⟨hq,hcq,hy,hyc,?_⟩
    intro i hi
    have hi' : natZ i ∈ natZ k := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hi)
    obtain ⟨z,_,he,hle⟩ := hdesc (natZ i) hi'
    obtain rfl := (at_nat p i).mp he
    exact hle
  refine ⟨hr,ht,hv,fun i => (fixed i).2.1,fun i => (fixed i).1,fun i => (fixed i).2.2.1,
    fun i k hik => (fixed k).2.2.2.2 i hik,?_,?_,fun i => (fixed i).2.2.2.1⟩
  · intro d hd hrd
    obtain ⟨n,hn,q,_,hqp,hD⟩ := hm d.val hd hrd
    obtain ⟨k,rfl⟩ := omegaZ_cases hn
    obtain rfl := (at_nat p k).mp hqp
    exact ⟨k,hD⟩
  · obtain ⟨q,_,hq,hv'⟩ := hv0
    obtain rfl := (at_nat p 0).mp hq
    exact hv'

def inputs (c : Parameters) (x : Play (El (c 1))) := playZ x ∈ c 10
def conditions (c : Parameters) (p : Play (El (c 0))) := playZ p ∈ c 11

theorem failure_of_bad (num : Numbers c) (ha : a ⊆ c 0)
    (hn : ¬CorrectIn (tables c sub) (payoff c) (inputs c) (conditions c) (trace c a)) :
    failure c a true ∨ failure c a false := by
  unfold CorrectIn at hn
  simp only [not_forall] at hn
  obtain ⟨i,j,b,y,q,hy,hq,l,bad⟩ := hn
  have fail : failure c a b :=
    ⟨i.val,l.order_mem,j.val,l.name_mem,playZ y,hy,playZ q,hq,
      test_of_local num ha l,bad⟩
  cases b
  · exact Or.inr fail
  · exact Or.inl fail

/-- The elementary image of a set of sequence graphs still consists of
sequence graphs. The proof uses the shape of the rows inside those graphs. -/
def SequenceSet (ω X P : Z) :=
  ∀ p ∈ P, UniqueValues p ∧ (∀ i ∈ ω, ∃ y ∈ X, ZFSet.pair i y ∈ p) ∧
    ∀ z ∈ p, ∃ i ∈ ω, ∃ y ∈ X, z = ZFSet.pair i y

theorem shape_of_playZ {X P : Z}
    (h : ∀ p ∈ P, ∃ x : Play (El X), playZ x = p) : SequenceSet omegaZ X P := by
  intro p hp
  obtain ⟨y,rfl⟩ := h p hp
  refine ⟨?_,?_,?_⟩
  · intro i a b ha hb
    obtain ⟨n,e⟩ := ZFSet.mem_range.mp ha
    obtain ⟨m,d⟩ := ZFSet.mem_range.mp hb
    obtain ⟨e1,e2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨d1,d2⟩ := ZFSet.pair_inj.mp d
    obtain rfl := natZ_inj.mp (e1.trans d1.symm)
    exact e2.symm.trans d2
  · intro i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨_,(y n).property,(at_nat y n).mpr rfl⟩
  · intro z hz
    obtain ⟨n,e⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,natZ_in_omega n,_,(y n).property,e.symm⟩

theorem playZ_of_shape {X P : Z} (h : SequenceSet omegaZ X P) {p : Z} (hp : p ∈ P) :
    ∃ z : Play (El X), playZ z = p := by
  obtain ⟨unique,total,rows⟩ := h p hp
  let hval := fun n => total _ (natZ_in_omega n)
  let z := fun n => (⟨(hval n).choose,(hval n).choose_spec.1⟩ : El X)
  have entry (n) : ZFSet.pair (natZ n) (z n).val ∈ p := (hval n).choose_spec.2
  refine ⟨z,?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hq
    exact entry n
  · intro hq
    obtain ⟨i,hi,y,_,rfl⟩ := rows q hq
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact (at_nat z n).mpr (unique (entry n) hq)

theorem bad_of_failure (num : Numbers c) (ha : a ⊆ c 0)
    (hX : SequenceSet omegaZ (c 1) (c 10)) (hP : SequenceSet omegaZ (c 0) (c 11))
    (bad : failure c a s) :
    ¬CorrectIn (tables c sub) (payoff c) (inputs c) (conditions c) (trace c a) := by
  obtain ⟨i,hi,j,hj,y,hy,q,hq,h,b⟩ := bad
  obtain ⟨x',rfl⟩ := playZ_of_shape hX hy
  obtain ⟨p',rfl⟩ := playZ_of_shape hP hq
  intro good
  let R : El (c 0) := ⟨i,ha hi⟩
  let t' : El (c 0) := ⟨j,ha hj⟩
  have l : Local (tables c sub) (trace c a) R t' s x' p' := local_of_test num hi hj h
  exact b (good _ _ _ _ _ hy hq l)

end
end UniversalDet.Search.Code
