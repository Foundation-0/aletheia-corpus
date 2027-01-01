import SieveInventory
import TransportCompiled

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H L G F : Z}


namespace RM
open Sieve (Instr Run)

open Cmd
variable {r i j k t a b n : ℕ}

def R (y : Z) (f : ℕ → ℕ) := Nat.RecursiveIn {oracle y} (fun i => Part.some (f i))
namespace R
variable {u v w : ℕ → ℕ}

theorem const (x : Z) (c : ℕ) : R x (fun _ => c) := (Nat.Primrec.const c).recursiveIn
theorem identity (x : Z) : R x id := Nat.Primrec.id.recursiveIn
theorem comp (hu : R x u) (hv : R x v) : R x (fun i => u (v i)) := by
  exact (Nat.RecursiveIn.comp hu hv).of_eq_tot (fun _ =>
    Part.mem_bind_iff.mpr ⟨_,Part.mem_some _,Part.mem_some _⟩)
theorem left (h : R x u) : R x (fun i => (u i).unpair.1) :=
  R.comp (u := fun n => n.unpair.1) Nat.RecursiveIn.left h
theorem right (h : R x u) : R x (fun i => (u i).unpair.2) :=
  R.comp (u := fun n => n.unpair.2) Nat.RecursiveIn.right h
theorem succ (h : R x u) : R x (fun i => u i + 1) := R.comp (u := Nat.succ) Nat.RecursiveIn.succ h
theorem pred (h : R x u) : R x (fun i => (u i).pred) :=
  R.comp (u := Nat.pred) Nat.Primrec.pred.recursiveIn h
theorem pair (hu : R x u) (hv : R x v) : R x (fun i => Nat.pair (u i) (v i)) := by
  apply (Nat.RecursiveIn.pair hu hv).of_eq_tot
  intro i
  simp [Seq.seq]
theorem ask (h : R x u) : R x (fun i => bit x (u i)) :=
  R.comp (u := bit x) (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) h
theorem cond (c : ℕ) (hu : R x u) (hv : R x v) (hw : R x w) :
    R x (fun i => if u i = c then v i else w i) := by
  let f (n : ℕ) := if n.unpair.1 = c then n.unpair.2.unpair.1 else n.unpair.2.unpair.2
  have a : Primrec (fun n : ℕ => n.unpair.1) := Primrec.nat_iff.mpr .left
  have b : Primrec (fun n : ℕ => n.unpair.2) := Primrec.nat_iff.mpr .right
  have p : Primrec f := Primrec.ite (Primrec.eq.comp a (Primrec.const c)) (a.comp b) (b.comp b)
  have t : R x f := (Primrec.nat_iff.mp p).recursiveIn
  simpa [f] using t.comp (hu.pair (hv.pair hw))

theorem iterate (hu : R x u) (hv : R x v) :
    R x (fun i => u^[i.unpair.2] (v i.unpair.1)) := by
  have s : R x (fun i => u (i.unpair.2.unpair.2)) := hu.comp (identity x).right.right
  apply (Nat.RecursiveIn.prec hv s).of_eq_tot
  intro i
  obtain ⟨a,n,rfl⟩ : ∃ a n, Nat.pair a n = i := ⟨_,_,Nat.pair_unpair _⟩
  simp only [Nat.unpair_pair]
  induction n with
  | zero => exact Part.mem_some _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine Part.mem_bind_iff.mpr ⟨_,ih,?_⟩
    exact Part.mem_some _
end R

def get : ℕ → ℕ → ℕ
  | 0, m => m.unpair.1
  | i+1, m => get i m.unpair.2

def put : ℕ → ℕ → ℕ → ℕ
  | 0, n, m => Nat.pair n m.unpair.2
  | i+1, n, m => Nat.pair m.unpair.1 (put i n m.unpair.2)

variable {u d : ℕ → ℕ}
theorem getR (h : R x u) (i : ℕ) : R x (fun n => get i (u n)) := by
  induction i generalizing u with
  | zero => exact h.left
  | succ i ih => exact ih h.right

theorem putR (h : R x u) (hd : R x d) (i : ℕ) : R x (fun n => put i (d n) (u n)) := by
  induction i generalizing u with
  | zero => exact hd.pair h.right
  | succ i ih => exact h.left.pair (ih h.right)

theorem get_put (i j m a : ℕ) : get i (put j a m) = if i = j then a else get i m := by
  induction j generalizing i m with
  | zero => cases i <;> simp [get,put]
  | succ j ih => cases i <;> simp [get,put,ih]

theorem get_zero (i : ℕ) : get i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih
end RM


end
end SieveTransport
