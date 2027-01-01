import SieveInventory
import TransportCalc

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

def stage (E : ι → State) (k r : ℕ) (a : ι × State × ℕ × ℕ) : State :=
  set (set (fun j => if j < k then E a.1 j else a.2.1 j) r a.2.2.2) (r+2) a.2.2.1
def iter (y : Part ℕ) (s : ℕ → ℕ →. ℕ) (n : ℕ) : Part ℕ :=
  Nat.rec y (fun i t => t >>= s i) n

theorem stepRun (x : Z) (v : State) (r : ℕ) :
    ∃ w, Exec x (mov (r+3) r ;; add (r+2)) v w ∧ Keep r v w ∧
      w r = v (r+3) ∧ w (r+1) = v (r+1) ∧ w (r+2) = v (r+2)+1 := by
  refine ⟨_,(moved x v (show r+3 ≠ r by omega)).cat (.add _ (r+2)),?_,?_,?_,?_⟩
  · intro i l
    simp only [up,set]; split_ifs <;> omega
  all_goals simp only [up,set]; split_ifs <;> omega

theorem Calc.iterate (base : Calc x k E f) (cnt : Calc x k E g) {s : ι → ℕ → ℕ →. ℕ}
    (step : ∀ r ≥ k, Calc x (r+3) (stage E k r) (fun a => s a.1 a.2.2.1 a.2.2.2)) :
    Calc x k E (fun a => g a >>= iter (f a) (s a)) := by
  intro r l
  obtain ⟨b,hb⟩ := base r l
  obtain ⟨p,hp⟩ := cnt (r+1) (by omega)
  obtain ⟨d,hd⟩ := step r l (r+3) le_rfl
  let c := d ;; mov (r+3) r ;; add (r+2)
  let L := loop (r+1) c
  refine ⟨b ;; p ;; clear (r+2) ;; L,?_⟩
  intro a v n hv hn
  obtain ⟨m,hm,hn⟩ := Part.mem_bind_iff.mp hn
  have path (i y : ℕ) (li : i ≤ m) (ey : y ∈ iter (f a) (s a) i) :
      ∃ w, (∀ z, Exec x L w z → Exec x (b ;; p ;; clear (r+2) ;; L) v z) ∧
        Keep r v w ∧ w r = y ∧ w (r+1) = m-i ∧ w (r+2) = i := by
    induction i generalizing y with
    | zero =>
      obtain ⟨u,d1,k1,e1⟩ := hb a v y hv ey
      obtain ⟨w,d2,k2,e2⟩ := hp a u m (hv.trans (k1.cut l)) hm
      refine ⟨_,fun _ z => d1.cat (d2.cat ((clean x w (r+2)).cat z)),?_,?_,?_,here _ _ _⟩
      · intro i t
        rw [other _ _ (show i ≠ r+2 by omega),k2 i (by omega),k1 i t]
      · rw [other _ _ (show r ≠ r+2 by omega),k2 r (by omega),e1]
      · rw [other _ _ (show r+1 ≠ r+2 by omega),e2,Nat.sub_zero]
    | succ i ih =>
      change y ∈ Part.bind (iter (f a) (s a) i) (s a i) at ey
      obtain ⟨j,u,t⟩ := Part.mem_bind_iff.mp ey
      obtain ⟨w,bw,kw,e1,e2,e3⟩ := ih j (by omega) u
      have hw : Keep (r+3) (stage E k r (a,down w (r+1),i,j)) (down w (r+1)) := by
        intro z hz
        rcases lt_or_ge z r with q|q
        · simp only [stage,set,ite_eq_right (show z ≠ r+2 by omega),ite_eq_right q.ne]
          split
          · rename_i hj; simp [down,show z ≠ r+1 by omega,kw z q,hv z hj]
          · rfl
        · have : z = r ∨ z = r+1 ∨ z = r+2 := by omega
          have notlt : ¬ r+1 < k := by omega
          rcases this with rfl|rfl|rfl <;> simp [stage,set,down,e1,e2,e3,notlt]
      obtain ⟨v1,g1,t1,u1⟩ := hd (a,down w (r+1),i,j) _ y hw t
      obtain ⟨v2,g2,t2,u2,u3,u4⟩ := stepRun x v1 r
      refine ⟨v2,fun z pz => bw z (.more (by omega) (g1.cat g2) pz),?_,u2.trans u1,?_,?_⟩
      · intro j a
        rw [t2 _ a,t1 _ (by omega)]
        simp [down,show j ≠ r+1 by omega,kw j a]
      · rw [u3,t1 _ (by omega)]
        simp [down,e2]; omega
      · rw [u4,t1 _ (by omega)]
        simp [down,e3]
  obtain ⟨w,z,k1,g1,g2,_⟩ := path m n le_rfl hn
  exact ⟨w,z w (.stop (by omega)),k1,g1⟩

end RM


end
end SieveTransport
