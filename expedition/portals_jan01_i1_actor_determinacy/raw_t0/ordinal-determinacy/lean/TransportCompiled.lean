import SieveInventory
import TransportSearch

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

def Implements (x : Z) (f : ℕ →. ℕ) := ∀ {ι : Type} {k : ℕ} {E : ι → State}
    {h : ι → ℕ}, Total x k E h → Calc x k E (fun a => f (h a))

theorem Calc.thenDo (c : Calc x k E f) {t : ℕ →. ℕ} (b : Implements x t) :
    Calc x k E (fun a => f a >>= t) := by
  intro r l
  obtain ⟨p,h⟩ := c r l
  have z := b (read x r (show r < r+1 by omega) (id : State → State))
  obtain ⟨q,y⟩ := z (r+1) le_rfl
  refine ⟨p ;; q ;; mov (r+1) r,?_⟩
  intro a v n w u
  obtain ⟨i,m,e⟩ := Part.mem_bind_iff.mp u
  obtain ⟨s,d,ks,rfl⟩ := h a v i w m
  obtain ⟨s',d',ks',t'⟩ := y s s n (Keep.refl _ _) e
  refine ⟨_,d.cat (d'.cat (moved x s' (show r+1 ≠ r by omega))),?_,(here _ _ _).trans t'⟩
  intro j hj
  rw [other _ _ hj.ne,other _ _ (show j ≠ r+1 by omega),ks' _ (by omega),ks _ hj]

theorem Calc.paired (h : Calc x k E f) (l : Calc x k E g) :
    Calc x k E (fun a => Nat.pair <$> f a <*> g a) := by
  apply h.pairOp l
  intro r
  have p := Total.pair (read x r (show r < r+2 by omega) (id : State → State))
    (read x (r+1) (by omega) id)
  obtain ⟨c,b⟩ := p (r+2) le_rfl
  refine ⟨c ;; mov (r+2) r,?_⟩
  intro v
  obtain ⟨w,d,s,t⟩ := b v v _ (Keep.refl _ _) (Part.mem_some _)
  refine ⟨_,d.cat (moved x w (show r+2 ≠ r by omega)),?_,(here _ _ _).trans t⟩
  intro i hi
  rw [other _ _ hi.ne,other _ _ (show i ≠ r+2 by omega),s _ (by omega)]

theorem asks (x : Z) : Implements x (oracle x) := by
  intro ι k E h c r l
  obtain ⟨p,a⟩ := c r l
  refine ⟨p ;; test r (clear r ;; add r) (clear r),?_⟩
  intro i v n hv b
  obtain rfl := Part.mem_some_iff.mp b
  obtain ⟨w,e,s,y⟩ := a i v _ hv (Part.mem_some _)
  have q : bit x (w r) = bit x (h i) := by rw [y]
  by_cases t : bit x (h i) = 1
  · refine ⟨up (set w r 0) r,e.cat (.test ?_),?_,?_⟩
    · rw [ite_eq_left (q.trans t)]; exact (clean x w r).cat (.add _ r)
    · intro j hj; simp [up,set,hj.ne,s _ hj]
    · simp [up,t]
  · have p : bit x (h i) = 0 := by unfold bit at *; split_ifs <;> simp_all
    refine ⟨set w r 0,e.cat (.test ?_),?_,?_⟩
    · rw [ite_eq_right (fun e => t (q.symm.trans e))]; exact clean x w r
    · intro j hj; rw [other _ _ hj.ne,s _ hj]
    · rw [here,p]

theorem implements {f : ℕ →. ℕ} (u : Nat.RecursiveIn {oracle x} f) : Implements x f := by
  induction u with
  | zero => exact fun _ => zero _ _ _
  | succ => exact fun h => h.succ
  | left => exact fun h => h.left
  | right => exact fun h => h.right
  | oracle g e => obtain rfl : g = oracle x := e; exact asks x
  | pair _ _ ih jh => exact fun h => (ih h).paired (jh h)
  | comp _ _ ih jh => exact fun h => (jh h).thenDo (@ih)
  | @prec f g _ _ ih jh =>
    intro ι k E h c
    have step (r : ℕ) (l : r ≥ k) :
        Calc x (r+3) (stage E k r) (fun a =>
          g (Nat.pair (h a.1).unpair.1 (Nat.pair a.2.2.1 a.2.2.2))) :=
      jh (Total.pair (earlier c.left l) ((index x k r E).pair (last x k r E)))
    have u := Calc.iterate (ih c.left) c.right
      (s := fun a i n => g (Nat.pair (h a).unpair.1 (Nat.pair i n))) step
    apply u.refine
    intro a n t
    exact Part.mem_bind_iff.mpr ⟨_,Part.mem_some _,t⟩
  | @rfind f _ ih =>
    intro ι k E h c
    exact minimize (fun a n => f (Nat.pair (h a) n)) (fun r l =>
      ih (Total.pair (earlier c l) (last x k r E)))

theorem to_run (h : Computes y x) : Sieve.reducible (Real.stream x) (Real.stream y) := by
  have c := implements (RecursiveIn.iff_nat.mp h) (read y 0 (show 0 < 1 by decide)
    (fun n : ℕ => fun i => if i = 0 then n else 0))
  obtain ⟨t,k⟩ := c 1 le_rfl
  let p := t ;; mov 1 0
  let e := code p 0 (size p) ++ [Instr.halt]
  refine ⟨e,?_⟩
  intro n
  let v (i : ℕ) := if i = 0 then n else 0
  obtain ⟨w,r,_,a⟩ := k n v (bit x n) (Keep.refl _ _) (Part.mem_some _)
  have run := r.cat (moved y w (show 1 ≠ 0 by decide))
  have endRun : Run (Real.stream y) e (size p) (set (set w 1 0) 0 (w 1)) (bit x n) := by
    have endH : e[size p]? = some Instr.halt := by
      unfold e
      rw [List.getElem?_append_right (by rw [length]),length,Nat.sub_self]
      rfl
    exact (show set (set w 1 0) 0 (w 1) 0 = bit x n by rw [here,a]) ▸ Run.halt endH
  refine ⟨_,(Real.query _ _ _).mpr rfl,compile (p := 0) run ?_ endRun⟩
  intro i u l
  rw [Nat.zero_add]
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp l).choose).trans l
end RM


end
end SieveTransport
