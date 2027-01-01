import Goldberg.Cascade

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


theorem choices (m : ModelsZF D) (dc : DC D) (a : A ∈ D)
    {E : Z → Z → Prop} (p : Pred₂ D E) (h : ∀ i ∈ omegaZ, ∃ x ∈ A, E i x) :
    ∃ F ∈ D, IsFunc omegaZ A F ∧ ∀ i ∈ omegaZ, E i (ev F i) := by
  have o := m.omega_mem
  have z := m.empty
  obtain ⟨X,u,b,r⟩ := Pullback.coded m o a p
  let R := (prod X X).sep fun w => Succ (left (left w)) (left (right w))
  have l : Fn D left := by unfold left; model
  have g : Fn D right := by unfold right; model
  have q : R ∈ D := by
    apply Rel.sep m (m.product u u)
    unfold Succ
    model
  have t (x) (d : x ∈ X) : ∃ y ∈ X, pair x y ∈ R := by
    obtain ⟨i,w,y,_,rfl⟩ := mem_prod.mp (b d)
    obtain ⟨n,rfl⟩ := omegaZ_cases w
    obtain ⟨j,e,f⟩ := h _ (natZ_in_omega (n+1))
    have v := (r _ _).mpr ⟨natZ_in_omega _,e,f⟩
    refine ⟨_,v,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨d,v⟩,?_⟩⟩
    simp only [left_pair,right_pair]
    exact (succ_iff _ _).mpr rfl
  obtain ⟨x,d,c⟩ := h _ (natZ_in_omega 0)
  obtain ⟨Y,v,y₀,y⟩ := dc X u R q t ⟨_,(r _ _).mpr ⟨natZ_in_omega _,d,c⟩⟩
  have sub (n) := b (Y n).property
  have first (n : ℕ) : left (Y n).val = natZ n := by
    induction n with
    | zero => rw [y₀]; exact left_pair
    | succ n ih =>
      have e := (mem_sep.mp (y n)).2
      rw [left_pair,right_pair,ih] at e
      exact ((succ_iff _ _).mp e).symm
  let f := fun i => right (ev (playZ Y) i)
  have fn : Fn D f := by unfold f; model
  have test (i) (e : i ∈ omegaZ) : f i ∈ A ∧ E i (f i) := by
    obtain ⟨n,rfl⟩ := omegaZ_cases e
    have eq : ev (playZ Y) (natZ n) = (Y n).val :=
      ev_eq (isFunc_iff.mp (play_isFunc _)).2.1 ((seqZ_apply _ _ _).mpr rfl)
    suffices pair (natZ n) (f (natZ n)) ∈ X from ((r _ _).mp this).2
    have l' := first n
    have h' := (Y n).property
    obtain ⟨i',_,j,_,s⟩ := mem_prod.mp (sub n)
    unfold f
    rw [eq,s,right_pair]
    rw [s,left_pair] at l'
    rwa [s,l'] at h'
  refine ⟨_,graph_mem m o fn,graph_fn (fun _ e => (test _ e).1),?_⟩
  intro i e
  rw [ev_graph e]
  exact (test i e).2

end
end VerificationMaster.Goldberg
