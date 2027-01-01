import SieveInventory
import TransportExecute

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}


open Boundary
namespace RM
open Sieve (Instr Run)

def init (n : ℕ) := Nat.pair 0 (put 0 n 0)
def steps (y : Z) (e : List Instr) (s : ℕ) :=
  (step y e)^[s.unpair.2] (init s.unpair.1)
theorem stepsR (y : Z) (e : List Instr) : R y (steps y e) :=
  R.iterate (tickR y e).right ((R.const y 0).pair (putR (R.const y 0) (R.identity y) 0))

theorem represents (n : ℕ) : Represents (fun i => if i = 0 then n else 0) (put 0 n 0) := by
  intro i
  rw [get_put,get_zero]

theorem from_run (h : Sieve.reducible (Real.stream x) (Real.stream y)) : Computes y x := by
  obtain ⟨e,h⟩ := h
  have a := stepsR y e
  have b := (tickR y e).left.comp a
  have c := (tickR y e).right.comp a
  have p := Nat.RecursiveIn.rfind b
  have q := Nat.RecursiveIn.pair (R.identity y) p
  apply RecursiveIn.iff_nat.mpr
  apply (Nat.RecursiveIn.comp c q).of_eq_tot
  intro n
  obtain ⟨t,u,r⟩ := h n
  obtain ⟨i,w,l⟩ := execute r (represents n)
  have k : tick y e (steps y e (Nat.pair n i)) = Nat.pair 0 t := by
    simpa [steps,init] using w
  refine Part.mem_bind_iff.mpr ⟨Nat.pair n i,?_,?_⟩
  · refine Part.mem_bind_iff.mpr ⟨Nat.pair n,?_,?_⟩
    · exact Part.mem_map _ (Part.mem_some _)
    apply Part.mem_map
    apply Nat.mem_rfind.mpr
    constructor
    · change true ∈ Part.map (fun a => decide (a = 0))
        (Part.some (tick y e (steps y e (Nat.pair n i))).unpair.1)
      simp [k]
    · intro j hj
      have z : tag y e (steps y e (Nat.pair n j)) = 1 := by simpa [steps,init] using l j hj
      change false ∈ Part.map (fun a => decide (a = 0))
        (Part.some (tag y e (steps y e (Nat.pair n j))))
      simp [z]
  · change bit x n ∈ Part.some (tick y e (steps y e (Nat.pair n i))).unpair.2
    rw [k,Nat.unpair_pair,(Real.query _ _ _).mp u]
    exact Part.mem_some _

theorem correct : Real.Correct := fun _ _ => ⟨from_run,to_run⟩
end RM

/-- Revised E, frozen identifier D. Both oracle simulations are proved above. -/
theorem martincrit (W : Z) : Sieve.D (Sieve.inside W) := Real.transfer RM.correct W


end
end SieveTransport
