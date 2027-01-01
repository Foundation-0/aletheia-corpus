import Goldberg.Pipeline

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def logBook (D A K S H : Z) := graphOn A (notes D A K S H)

theorem witness (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (d : K ∈ D) (k : K.IsOrdinal) (a : A ∈ D) (h : Assign D A K H)
    (s : Dense D S) (b : x ∈ Cantor D) (t' : t ∈ D)
    (r : Accumulates A (logBook D A K S H) x t) (q : z ∈ Cantor D) :
    ∃ X Y, Flow D A H x z X Y := by
  obtain ⟨I,i,f,c⟩ := tune_all m dc s q
  have e : logBook D A K S H ∈ D := graph_mem m a (notes_fn m d a s.1 h.1)
  obtain ⟨X,y,u,v⟩ := requests m dc a e b t' r i f
  refine ⟨X,connect m dc h.1 q y u (fun _ p => (v _ p).1) ?_⟩
  intro n p
  obtain ⟨j,rfl⟩ := omegaZ_cases p
  have z' := natZ_in_omega (j+1)
  have e' := (v _ p).2 _ (mem_insert _ _)
  have e'' := (v _ z').2 _ (mem_insert_iff.mpr (.inr (natZ_lt.mpr (Nat.lt_succ_self j))))
  have value' := value f p
  have g := e''.symm.trans e'
  rw [logBook,ev_graph (value u z'),ev_graph (value u p),notes,notes,ev_graph value',ev_graph value'] at g
  obtain ⟨F,hf,l⟩ := reply_at m dc ad d k a h s p (value u z') (value u p)
    (c _ p).1 (c _ p).2 g
  exact ⟨_,hf,_,z',(succ_iff _ _).mpr rfl,l⟩

def packet (H X Y i : Z) := ev H (pair (ev X i) (ev Y i))

theorem flow_steady (k : K.IsOrdinal) (h : Assign D A K H) (r : Flow D A H x z X Y) :
    ∀ j ∈ omegaZ, ∃ u ∈ K, Soon (fun i => ev (packet H X Y (natZ i)) j = u) := by
  obtain ⟨_,_,f,g,_,a⟩ := r
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  let b := fun i => packet H X Y (natZ i)
  have w (n : ℕ) : b n ∈ sequences D K :=
    h.2 _ (value f (natZ_in_omega _)) _ (value g (natZ_in_omega _))
  have e (j) (t : j ∈ omegaZ) : Shrinks b j := by
    obtain ⟨j,rfl⟩ := omegaZ_cases t
    exact ⟨j+1,fun i p l y => a _ (natZ_in_omega i) _ (natZ_in_omega (i+1))
      ((succ_iff _ _).mpr rfl) ⟨_,natZ_lt.mpr p,l,y⟩⟩
  intro j q
  induction j using ZFSet.mem_wf.induction with
  | h j ih =>
    obtain ⟨v,l⟩ := steady k w q (e j q) (by
      intro i s
      obtain ⟨_,_,z⟩ := ih _ s (o.mem_trans s q)
      exact ⟨_,z⟩)
    obtain ⟨n,p⟩ := l.some
    exact ⟨_,p ▸ value (stream.mp (w n)).2 q,l⟩

end
end VerificationMaster.Goldberg
