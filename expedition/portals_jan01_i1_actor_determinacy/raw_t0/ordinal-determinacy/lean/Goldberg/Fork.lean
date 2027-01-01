import Goldberg.Defeat

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

theorem index_delay (m : ModelsZF D) (t : i ∈ omegaZ) (v : j ∈ omegaZ) (w : i ≠ natZ 0) :
    j ∈ num D i j := by
  obtain ⟨n,rfl⟩ := omegaZ_cases t
  obtain ⟨k,rfl⟩ := omegaZ_cases v
  rw [num_eq m,natZ_lt]
  have h : n ≠ 0 := fun e => w (congrArg natZ e)
  have a := Nat.le_mul_self k
  unfold Nat.pair
  split <;> omega

theorem fork_mono {x' y' : Z} (m : ModelsZF D) (u : Prefix x x' i) (v : Prefix y y' i)
    (h : i ∈ CodesAD.triple D z x y) : i ∈ CodesAD.triple D z x' y' := by
  unfold CodesAD.triple joinReal at h ⊢
  obtain ⟨e,l,a,k,b,rfl,t⟩ := mem_sep.mp h
  rw [ev_graph a] at t
  apply mem_sep.mpr
  refine ⟨e,l,a,k,b,rfl,?_⟩
  rw [ev_graph a]
  by_cases p : l = natZ 0
  · simpa only [ite_eq_left p] using t
  have q := index_delay m a b p
  by_cases r : l = natZ 1
  · rw [ite_eq_right p,ite_eq_left r] at t ⊢
    exact (u _ q).mp t
  rw [ite_eq_right p,ite_eq_right r] at t ⊢
  exact (v _ q).mp t

theorem fork_agree {x' y' : Z} (m : ModelsZF D) (u : Prefix x x' i) (v : Prefix y y' i) :
    i ∈ CodesAD.triple D z x y ↔ i ∈ CodesAD.triple D z x' y' :=
  ⟨fork_mono m u v,fork_mono m (fun _ t => (u _ t).symm) (fun _ t => (v _ t).symm)⟩

def forked (D z G : Z) (r : Prop) (x : Z) :=
  if r then CodesAD.triple D z x (ev G x) else CodesAD.triple D z (ev G x) x

theorem fork_fn (m : ModelsZF D) (h : z ∈ Cantor D) (g : G ∈ D) (r : Prop) :
    Fn D (forked D z G r) := by
  have a := (mem_powers.mp h).1
  have b := table_mem m
  have c := m.omega_mem
  have u := m.empty
  have v := natZ_mem m 1
  have w := natZ_mem m 0
  unfold forked CodesAD.triple joinReal num
  by_cases t : r
  · simp only [ite_eq_left t]; model
  simp only [ite_eq_right t]; model

theorem fork_valid (m : ModelsZF D) (h : z ∈ Cantor D) (g : Lip D G)
    (r : Prop) (t : x ∈ Cantor D) :
    forked D z G r x ∈ Cantor D ∧ root D (forked D z G r x) = z ∧
    kid D (forked D z G r x) r = x := by
  have a := value g.1 t
  have b := (mem_powers.mp a).1
  have u := (mem_powers.mp t).1
  have w := (mem_powers.mp h).1
  by_cases p : r
  · simp only [forked,kid,root,ite_eq_left p]
    exact ⟨triple_old m w u b,(find_cols m h t a).1,(find_cols m h t a).2.1⟩
  simp only [forked,kid,root,ite_eq_right p]
  exact ⟨triple_old m w b u,(find_cols m h a t).1,(find_cols m h a t).2.2⟩

theorem fork_lip (m : ModelsZF D) (h : z ∈ Cantor D) (g : Lip D G) (r : Prop) :
    Lip D (graphOn (Cantor D) (forked D z G r)) ∧
    Delayed D (graphOn (Cantor D) (forked D z G r)) := by
  have d : Delayed D (graphOn (Cantor D) (forked D z G r)) := by
    intro x a y b i t p
    rw [ev_graph a,ev_graph b]
    have l := g.2 _ a _ b _ t p
    unfold forked
    by_cases e : r
    · rw [ite_eq_left e,ite_eq_left e]; exact fork_agree m p l
    rw [ite_eq_right e,ite_eq_right e]; exact fork_agree m l p
  refine ⟨⟨graph_fn fun _ v => (fork_valid m h g r v).1,?_⟩,d⟩
  intro x a y b i t p j l
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  obtain ⟨k,rfl⟩ := omegaZ_cases t
  exact d _ a _ b _ (o.mem_trans l t) (fun _ u => p _ ((show (natZ k).IsOrdinal from isOrdinal_toZFSet _).mem_trans u l))

end
end VerificationMaster.Goldberg
