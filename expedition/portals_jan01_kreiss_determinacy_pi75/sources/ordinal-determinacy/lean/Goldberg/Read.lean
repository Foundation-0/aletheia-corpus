import Goldberg.FinitePath

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
open CodesAD
variable {n : Z}

theorem read_route (m : ModelsZF D) (o : I ∈ D) (p : P ∈ D) (j : i ∈ I) (v : x ∈ Cantor D) :
    i ∈ CodesAD.read D I P x ↔ Reachable D P i x := by
  constructor
  · intro t
    have h : covers D (graphOn (Cantor D) (terminals D P))
        (graphOn (Cantor D) (edges D P)) i ((Cantor D).sep (Reachable D P i)) := by
      intro z k e
      unfold CodesAD.step at e
      rw [ev_graph k,ev_graph k] at e
      refine mem_sep.mpr ⟨k,?_⟩
      rcases e with u|⟨y,w,r⟩
      · exact stop_reached m k u
      exact reached_step m k w (mem_sep.mp r).2
    unfold CodesAD.read CodesAD.decode sources at t
    exact (mem_sep.mp ((mem_sep.mp (mem_sep.mp t).2).2 _
      (reached_old m p (m.trans _ o j)) h)).2
  rintro ⟨q,a,n,b,e,g,h⟩
  obtain ⟨k,rfl⟩ := omegaZ_cases b
  subst x
  clear b v
  induction k with
  | zero => exact (read_iff m o p j (col_mem m 0 a)).mpr (.inl g)
  | succ k ih =>
    have l := h _ (natZ_in_omega k) (natZ_lt.mpr (Nat.lt_succ_self k))
    rw [← natZ_step] at l
    exact (read_iff m o p j (col_mem m (k+1) a)).mpr
      (.inr ⟨_,l,ih fun _ w t => h _ w (by rw [natZ_step]; exact mem_insert_of_mem _ t)⟩)

def RealCover (D I P : Z) :=
  P ∈ D ∧ IsFunc (Cantor D) I P ∧ I ⊆ im (Cantor D) (ev P)

def RankedCover (D I P : Z) := RealCover D I P ∧ Cross D (fun x y => ev P x ∈ ev P y)

def cutMap (D I P : Z) := graphOn (Cantor D) (CodesAD.read D I P)

theorem decoder_onto (m : ModelsZF D) (ad : AD D) (h : I ∈ D) (o : I.IsOrdinal)
    (v : RealCover D I P) : Cuts.CodesCuts D I (cutMap D I P) := by
  obtain ⟨hp,f,g⟩ := v
  have q (i) (j : i ∈ I) : ∃ x ∈ Cantor D, ev P x = i := im_iff.mp (g j)
  have d := read_fn m h hp
  refine ⟨graph_mem m (cantor_mem m) d,graph_fn (fun _ t =>
    mem_powers.mpr ⟨d.val (mem_powers.mp t).1,fun _ e => read_sub e⟩),?_⟩
  intro A a
  obtain ⟨ha,s⟩ := mem_powers.mp a
  have z : ∃ x ∈ Cantor D, CodesAD.read D I P x = A := by
    rcases determines m ad (CodesAD.pred m ha d) with ⟨σ,t,l⟩|⟨σ,t,l⟩
    · exact left_win m h o hp q s t l
    exact right_win m h o hp f q s t fun _ e => not_not.mp (l _ e)
  obtain ⟨x,b,r⟩ := z
  exact im_iff.mpr ⟨x,b,(ev_graph b).trans r⟩

end
end VerificationMaster.Goldberg
