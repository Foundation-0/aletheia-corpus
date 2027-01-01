import SieveInventory
import TransportIter

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace RM
open Sieve (Instr Run)

open Cmd
variable {r i j k t a b n : ℕ} {v w z : State}

variable {ι τ : Type} {E : ι → State} {f g : ι →. ℕ}

abbrev Total (x : Z) (k : ℕ) (E : ι → State) (F : ι → ℕ) :=
  Calc x k E (fun a => Part.some (F a))
variable {u y d e : ι → ℕ}
theorem earlier (h : Calc x k E f) (l : k ≤ r) :
    Calc x (r+3) (stage E k r) (fun a => f a.1) := by
  apply h.lift Prod.fst (by omega)
  intro a i t
  simp [stage,set,show i ≠ r by omega,show i ≠ r+2 by omega,t]

theorem index (x : Z) (k r : ℕ) (E : ι → State) :
    Total x (r+3) (stage E k r) (fun a => a.2.2.1) := by
  simpa only [stage,here] using read x (r+2) (show r+2 < r+3 by omega) (stage E k r)

theorem last (x : Z) (k r : ℕ) (E : ι → State) :
    Total x (r+3) (stage E k r) (fun a => a.2.2.2) := by
  simpa only [stage,other _ _ (show r ≠ r+2 by omega),here] using
    read x r (show r < r+3 by omega) (stage E k r)

theorem repeatOp (h : Total x k E u) (l : Total x k E y)
    (s : ι → ℕ → ℕ → ℕ)
    (step : ∀ r ≥ k, Total x (r+3) (stage E k r) (fun a => s a.1 a.2.2.1 a.2.2.2))
    (z : ι → ℕ → ℕ) (z0 : ∀ a, z a 0 = u a)
    (zs : ∀ a i, z a (i+1) = s a i (z a i)) :
    Total x k E (fun a => z a (y a)) := by
  have g := Calc.iterate h l (s := fun a i b => Part.some (s a i b)) step
  apply g.refine
  intro a n t
  obtain rfl := Part.mem_some_iff.mp t
  apply Part.mem_bind_iff.mpr
  refine ⟨_,Part.mem_some _,?_⟩
  dsimp only
  generalize y a = b
  induction b with
  | zero => rw [z0]; exact Part.mem_some _
  | succ b ih => exact Part.mem_bind_iff.mpr ⟨_,ih,Part.mem_some_iff.mpr (zs a b)⟩

theorem Total.addT (h : Total x k E u) (l : Total x k E y) :
    Total x k E (fun a => u a + y a) := by
  simpa [Total,Seq.seq] using h.plus l

theorem Total.subT (h : Total x k E u) (l : Total x k E y) :
    Total x k E (fun a => u a - y a) := by
  simpa [Total,Seq.seq] using h.sub l

theorem Total.mul (h : Total x k E u) (l : Total x k E y) :
    Total x k E (fun a => u a * y a) :=
  repeatOp (zero x k E) l (fun a _ i => i + u a)
    (fun r t => Total.addT (last x k r E) (earlier h t)) (fun a i => u a * i)
    (by simp) (fun _ _ => Nat.mul_succ _ _)

theorem Total.cond (h : Total x k E u) (l : Total x k E y)
    (a : Total x k E d) (b : Total x k E e) :
    Total x k E (fun i => if u i < y i then d i else e i) := by
  have t : Total x k E (fun i => if y i - u i = 0 then e i else d i) :=
    repeatOp b (l.subT h) (fun i _ _ => d i) (fun _ r => earlier a r)
      (fun i n => if n = 0 then e i else d i) (by simp) (by simp)
  simpa only [Nat.sub_eq_zero_iff_le,←not_lt,ite_not] using t

theorem Total.pair (h : Total x k E u) (l : Total x k E y) :
    Total x k E (fun a => Nat.pair (u a) (y a)) :=
  h.cond l ((l.mul l).addT h) (((h.mul h).addT h).addT l)

theorem Total.sqrt (h : Total x k E u) :
    Total x k E (fun a => Nat.sqrt (u a)) := by
  refine repeatOp (zero x k E) h
    (fun _ i n => if i+1 < (n+1)*(n+1) then n else n+1) ?_ (fun _ n => Nat.sqrt n)
    (fun _ => rfl) ?_
  · intro r _
    have b : Total x (r+3) (stage E k r) (fun a => a.2.2.2+1) := (last x k r E).succ
    exact Total.cond (index x k r E).succ (b.mul b) (last x k r E) b
  · intro a i
    split
    · rename_i y
      exact (Nat.eq_sqrt.mpr ⟨(Nat.sqrt_le i).trans (Nat.le_succ _),y⟩).symm
    · rename_i y
      apply Eq.symm
      apply Nat.eq_sqrt.mpr
      refine ⟨le_of_not_gt y,?_⟩
      have s := Nat.lt_succ_sqrt i
      exact (Nat.succ_le_of_lt s).trans_lt (Nat.mul_self_lt_mul_self (Nat.lt_succ_self _))

theorem Total.left (h : Total x k E u) : Total x k E (fun a => (u a).unpair.1) :=
  let s := h.sqrt
  let c : Total x k E (fun a => u a - Nat.sqrt (u a) * Nat.sqrt (u a)) := h.subT (s.mul s)
  by simpa [Nat.unpair,apply_ite] using c.cond s c s

theorem Total.right (h : Total x k E u) : Total x k E (fun a => (u a).unpair.2) :=
  let s := h.sqrt
  let c : Total x k E (fun a => u a - Nat.sqrt (u a) * Nat.sqrt (u a)) := h.subT (s.mul s)
  by simpa [Nat.unpair,apply_ite] using c.cond s s (c.subT s)
end RM


end
end SieveTransport
