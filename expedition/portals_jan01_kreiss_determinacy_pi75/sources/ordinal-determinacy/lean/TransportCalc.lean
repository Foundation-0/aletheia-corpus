import SieveInventory
import TransportRegisters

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
def Keep (r : ℕ) (v w : State) := ∀ i < r, w i = v i
def Calc (x : Z) (k : ℕ) (E : ι → State) (f : ι →. ℕ) :=
  ∀ r ≥ k, ∃ c : Cmd, ∀ a v n, Keep k (E a) v → n ∈ f a →
    ∃ w, Exec x c v w ∧ Keep r v w ∧ w r = n

theorem Keep.refl (r : ℕ) (v : State) : Keep r v v := fun _ _ => rfl
theorem Keep.cut (h : Keep r v w) (l : k ≤ r) : Keep k v w :=
  fun _ t => h _ (t.trans_le l)
theorem Keep.trans (h : Keep r v w) (l : Keep r w z) : Keep r v z :=
  fun _ t => (l _ t).trans (h _ t)

theorem Calc.lift (h : Calc x k E f) {D : τ → State} (a : τ → ι) (l : k ≤ r)
    (t : ∀ b, Keep k (E (a b)) (D b)) : Calc x r D (fun b => f (a b)) := by
  intro j u
  obtain ⟨c,p⟩ := h j (l.trans u)
  exact ⟨c,fun b v n y => p _ v n ((t b).trans (y.cut l))⟩

theorem Calc.refine (h : Calc x k E f) (t : ∀ a n, n ∈ g a → n ∈ f a) :
    Calc x k E g := by
  intro j u
  obtain ⟨c,p⟩ := h j u
  exact ⟨c,fun b v n y z => p _ v n y (t b n z)⟩

theorem read (x : Z) (i : ℕ) (l : i < k) (E : ι → State) :
    Calc x k E (fun a => Part.some (E a i)) := by
  intro r u
  refine ⟨copy i r (r+1),?_⟩
  intro a v n h e
  obtain rfl := Part.mem_some_iff.mp e
  refine ⟨_,copied x v (by omega) (by omega) (by omega),?_,?_⟩
  · intro j t
    rw [other _ _ (show j ≠ r+1 by omega),other _ _ (show j ≠ r by omega)]
  · rw [other _ _ (show r ≠ r+1 by omega),here,h i l]

theorem zero (x : Z) (k : ℕ) (E : ι → State) : Calc x k E (fun _ => Part.some 0) := by
  intro r _
  refine ⟨clear r,?_⟩
  intro a v n _ e
  obtain rfl := Part.mem_some_iff.mp e
  exact ⟨_,clean x v r,fun _ t => other _ _ t.ne,here _ _ _⟩

theorem Calc.succ (h : Calc x k E f) :
    Calc x k E (fun a => Nat.succ <$> f a) := by
  intro r l
  obtain ⟨c,b⟩ := h r l
  refine ⟨c ;; add r,?_⟩
  intro a v n t u
  obtain ⟨i,y,rfl⟩ := (Part.mem_map_iff _).mp u
  obtain ⟨w,p,q,e⟩ := b a v i t y
  exact ⟨_,p.cat (.add w r),fun _ j => (ite_eq_right j.ne).trans (q _ j),by simp [up,e]⟩

theorem Calc.pairOp {op : ℕ → ℕ → ℕ} (h : Calc x k E f) (l : Calc x k E g)
    (run : ∀ r : ℕ, ∃ c : Cmd, ∀ v : State, ∃ w,
      Exec x c v w ∧ Keep r v w ∧ w r = op (v r) (v (r+1))) :
    Calc x k E (fun a => op <$> f a <*> g a) := by
  intro r t
  obtain ⟨c,b⟩ := h r t
  obtain ⟨d,s⟩ := l (r+1) (by omega)
  obtain ⟨e,y⟩ := run r
  refine ⟨c ;; d ;; e,?_⟩
  intro a v n z u
  change n ∈ Part.bind (Part.map _ _) (fun f => Part.map f (g a)) at u
  obtain ⟨p,hp,hq⟩ := Part.mem_bind_iff.mp u
  obtain ⟨i,b1,rfl⟩ := (Part.mem_map_iff _).mp hp
  obtain ⟨j,b2,rfl⟩ := (Part.mem_map_iff _).mp hq
  obtain ⟨v1,r1,k1,m1⟩ := b a v i z b1
  obtain ⟨v2,r2,k2,m2⟩ := s a v1 j (z.trans (k1.cut t)) b2
  obtain ⟨v3,r3,k3,m3⟩ := y v2
  exact ⟨_,r1.cat (r2.cat r3),k1.trans ((k2.cut (by omega)).trans k3),
    by rw [m3,k2 r (by omega),m1,m2]⟩

theorem Calc.plus (h : Calc x k E f) (l : Calc x k E g) :
    Calc x k E (fun a => Nat.add <$> f a <*> g a) := by
  apply h.pairOp l
  intro r
  refine ⟨drain (r+1) r,fun v => ⟨_,transfer x v (by omega),?_,here _ _ _⟩⟩
  intro i t
  rw [other _ _ t.ne,other _ _ (show i ≠ r+1 by omega)]

theorem Calc.sub (h : Calc x k E f) (l : Calc x k E g) :
    Calc x k E (fun a => Nat.sub <$> f a <*> g a) := by
  apply h.pairOp l
  intro r
  refine ⟨minus r (r+1),fun v => ⟨_,subtract x v (by omega),?_,here _ _ _⟩⟩
  intro i t
  rw [other _ _ t.ne,other _ _ (show i ≠ r+1 by omega)]

end RM


end
end SieveTransport
