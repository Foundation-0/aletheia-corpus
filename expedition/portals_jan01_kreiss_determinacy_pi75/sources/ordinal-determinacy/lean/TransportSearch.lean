import SieveInventory
import TransportArithmetic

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

def least (f : ℕ →. ℕ) := Nat.rfind (fun i => (fun n => decide (n = 0)) <$> f i)

theorem minimize (F : ι → ℕ →. ℕ)
    (step : ∀ r ≥ k, Calc x (r+3) (stage E k r) (fun a => F a.1 a.2.2.2)) :
    Calc x k E (fun a => least (F a)) := by
  intro r l
  obtain ⟨c,t⟩ := step r l (r+3) le_rfl
  let b := branch (r+3) (add r ;; add (r+1)) skip
  let L := loop (r+1) (c ;; b)
  refine ⟨clear r ;; clear (r+1) ;; add (r+1) ;; L,?_⟩
  intro a v n h hn
  obtain ⟨e,j⟩ := Nat.mem_rfind.mp hn
  have test (w : State) (i : ℕ) (s : Keep r v w) (eq : w r = i) (y : ℕ)
      (u : y ∈ F a i) : ∃ z, Exec x c (down w (r+1)) z ∧ Keep (r+3) (down w (r+1)) z ∧ z (r+3) = y := by
    let d := down w (r+1)
    apply t (a,d,d (r+2),i) d y _ u
    intro i hi
    simp only [stage,set]
    split_ifs <;> first | rfl | (subst_vars; simp_all [d,down]) 
    rw [ite_eq_right (by omega),s i (by omega),h i (by omega)]
  have path (i : ℕ) (li : i ≤ n) : ∃ w, (∀ z, Exec x L w z →
      Exec x (clear r ;; clear (r+1) ;; add (r+1) ;; L) v z) ∧ Keep r v w ∧ w r = i ∧ w (r+1) = 1 := by
    induction i with
    | zero =>
      refine ⟨_,fun _ z => (clean x v r).cat ((clean x _ (r+1)).cat ((Exec.add _ _).cat z)),
        ?_,?_,?_⟩
      · intro j hj
        simp only [up,set]; split_ifs <;> omega
      all_goals simp [up,set]
    | succ i ih =>
      obtain ⟨w,p,s,eq,hw⟩ := ih (by omega)
      obtain ⟨y,u,ne⟩ := (Part.mem_map_iff _).mp (j (show i < n by omega))
      have pos : 0 < y := by simp at ne; omega
      obtain ⟨z,g,kz,yz⟩ := test w i s eq y u
      refine ⟨_,fun _ t => p _ (.more (by omega)
        (g.cat (.pos (by omega) ((Exec.add _ r).cat (.add _ (r+1))))) t),?_,?_,?_⟩
      · intro j hj
        simp only [up,down]
        split_ifs <;> try omega
        rw [kz _ (by omega)]
        simp [down,show j ≠ r+1 by omega,s _ hj]
      · simp [up,down,kz r (by omega),eq]
      · simp [up,down,kz (r+1) (by omega),hw]
  obtain ⟨w,p,s,eq,hw⟩ := path n le_rfl
  obtain ⟨y,u,zero⟩ := (Part.mem_map_iff _).mp e
  have yy : y = 0 := by simpa using zero
  obtain ⟨z,g,kz,yz⟩ := test w n s eq y u
  have lz : z (r+1) = 0 := by simp [kz (r+1) (by omega),down,hw]
  refine ⟨z,p _ (.more (by omega) (g.cat (.zero (by omega) (.skip _))) (.stop lz)),?_,?_⟩
  · intro j hj
    simp [kz j (by omega),down,show j ≠ r+1 by omega,s j hj]
  · simp [kz r (by omega),down,eq]

end RM


end
end SieveTransport
