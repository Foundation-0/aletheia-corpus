import Boundary.Fine
import Mathlib.Computability.TuringDegree

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Classical

def bit (x : Z) (n : ℕ) : ℕ := if natZ n ∈ x then 1 else 0
def oracle (x : Z) (n : ℕ) := Part.some (bit x n)
def Computes (x y : Z) := TuringReducible (oracle y) (oracle x)

def absDiff (n : ℕ) := (n.unpair.1 - n.unpair.2) + (n.unpair.2 - n.unpair.1)

theorem diff_recursive : Nat.Primrec absDiff :=
  (Nat.Primrec.add.comp (Nat.Primrec.sub.pair (Nat.Primrec.swap' Nat.Primrec.sub))).of_eq
    (fun n => by simp [Nat.unpaired,absDiff])

theorem bit_tail (m : ModelsZF D) (n i : ℕ) :
    bit (tailXor D (natZ n) x y) i = absDiff (Nat.pair (bit x (n+i)) (bit y (n+i))) := by
  unfold bit
  simp only [absDiff,Nat.unpair_pair,tail_iff m,diffBit]
  split_ifs <;> first | rfl | tauto

theorem computes_tail (m : ModelsZF D) (a : Computes z x) (b : Computes z y) (n : ℕ) :
    Computes z (tailXor D (natZ n) x y) := by
  have hx := RecursiveIn.iff_nat.mp a
  have hy := RecursiveIn.iff_nat.mp b
  have s : Nat.Primrec (fun i => n + i) :=
    (Nat.Primrec.add.comp ((Nat.Primrec.const n).pair Nat.Primrec.id)).of_eq
      (fun i => by simp [Nat.unpaired])
  apply RecursiveIn.iff_nat.mpr
  apply (diff_recursive.recursiveIn.comp ((hx.comp s.recursiveIn).pair (hy.comp s.recursiveIn))).of_eq
  intro i
  simp [oracle,bit_tail m,Seq.seq]

/-- A degree is coded by the set of reals computable from it. -/
def degree (D x : Z) := (Cantor D).sep (Computes x)
def degrees (D : Z) := im (Cantor D) (degree D)
def martin (D : Z) := (powers D (degrees D)).sep fun A =>
  ∃ x ∈ Cantor D, ∀ d ∈ degrees D, x ∈ d → d ∈ A

theorem degree_refl (a : x ∈ Cantor D) : x ∈ degree D x :=
  mem_sep.mpr ⟨a,TuringReducible.rfl⟩

theorem degree_le (a : x ∈ Cantor D) :
    degree D x ⊆ degree D y ↔ Computes y x := by
  refine ⟨fun k => (mem_sep.mp (k (degree_refl a))).2,?_⟩
  intro k z b
  exact mem_sep.mpr ⟨(mem_sep.mp b).1,TuringReducible.trans (mem_sep.mp b).2 k⟩

theorem degree_equiv (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    degree D x = degree D y ↔ TuringEquivalent (oracle x) (oracle y) := by
  constructor
  · intro e
    exact ⟨(degree_le a).mp (fun _ h => e ▸ h),(degree_le b).mp (fun _ h => e.symm ▸ h)⟩
  · intro e
    exact ZFSet.ext fun _ => ⟨fun h => (degree_le a).mpr e.1 h,fun h => (degree_le b).mpr e.2 h⟩

theorem degree_span (m : ModelsZF D) (h : s ∈ degrees D) (a : x ∈ s) (b : y ∈ s)
    (k : i ∈ omegaZ) : tailXor D i x y ∈ s := by
  obtain ⟨z,_,rfl⟩ := im_iff.mp h
  obtain ⟨n,rfl⟩ := omegaZ_cases k
  have c := cantor_mem m
  exact mem_sep.mpr ⟨tail_real m k (m.trans _ c (mem_sep.mp a).1) (m.trans _ c (mem_sep.mp b).1),
    computes_tail m (mem_sep.mp a).2 (mem_sep.mp b).2 n⟩


end
end UniversalDet.Boundary

