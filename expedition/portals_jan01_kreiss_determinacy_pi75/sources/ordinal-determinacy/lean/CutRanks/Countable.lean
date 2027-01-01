import CutRanks.Terminal

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

def step (D : Z) :=
  (prod (Cantor D) (Cantor D)).sep fun p => ∀ x ∈ right p, ∃ y ∈ left p, y ∈ x

def kept (D : Z) :=
  (prod (Cantor D) omegaZ).sep fun p => right p ∈ left p

theorem step_iff (a : s ∈ Cantor D) (b : t ∈ Cantor D) :
    pair s t ∈ step D ↔ ∀ x ∈ t, ∃ y ∈ s, y ∈ x := by
  simp only [step,mem_sep,pair_mem_prod,left_pair,right_pair,a,b,true_and]

theorem kept_iff (a : s ∈ Cantor D) (b : i ∈ omegaZ) :
    pair s i ∈ kept D ↔ i ∈ s := by
  simp only [kept,mem_sep,pair_mem_prod,left_pair,right_pair,a,b,true_and]

theorem cuts (m : ModelsZF D) :
    moves omegaZ (Cantor D) (powers D omegaZ) (step D) (kept D) := by
  intro s a A b
  obtain ⟨x,h⟩ := mem_powers.mp a
  obtain ⟨z,_⟩ := mem_powers.mp b
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  by_cases c : ∃ y ∈ s, y ∈ A ∧ ∀ w ∈ s, w ∉ y
  · obtain ⟨y,r,g,k⟩ := c
    have d : s \ A ∈ Cantor D := mem_powers.mpr
      ⟨m.difference x z,fun _ t => h (mem_sdiff.mp t).1⟩
    refine ⟨_,d,(step_iff a d).mpr ?_,.inr ?_⟩
    · intro i e
      obtain ⟨p,q⟩ := mem_sdiff.mp e
      rcases (o.mem (h p)).mem_trichotomous (o.mem (h r)) with w|w|w
      · exact (k _ p w).elim
      · exact (q (w.symm ▸ g)).elim
      exact ⟨_,r,w⟩
    intro i t
    rw [kept_iff d t,kept_iff a t,mem_sdiff]
  have d : s ∩ A ∈ Cantor D := mem_powers.mpr
    ⟨m.intersection x z,fun _ t => h (mem_inter.mp t).1⟩
  refine ⟨_,d,(step_iff a d).mpr ?_,.inl ?_⟩
  · intro i e
    obtain ⟨p,q⟩ := mem_inter.mp e
    exact byContradiction fun n => c ⟨i,p,q,fun j v w => n ⟨j,v,w⟩⟩
  intro i t
  rw [kept_iff d t,kept_iff a t,mem_inter]

/-- At each move keep the side omitting the least surviving number.
The full set of surviving numbers is the next real position. -/
theorem countable (m : ModelsZF D) : Available D omegaZ := by
  have c := cantor_mem m
  have l : Fn D left := by unfold left; model
  have r : Fn D right := by unfold right; model
  have p : step D ∈ D := Rel.sep m (m.product c c) (by model)
  have b : kept D ∈ D := Rel.sep m (m.product c m.omega_mem) (by model)
  have a : omegaZ ∈ Cantor D := mem_powers.mpr ⟨m.omega_mem,fun _ t => t⟩
  refine ⟨_,p,_,b,⟨_,a,fun _ t => (kept_iff a t).mpr t⟩,cuts m,?_⟩
  intro x z q _ f v
  have h (n : ℕ) := value f (natZ_in_omega n)
  have w (n : ℕ) := v _ (natZ_in_omega n) _ (natZ_in_omega (n+1))
    ((succ_iff n _).mpr rfl) _ (h n) _ (h (n+1)) (entry f (natZ_in_omega n))
      (entry f (natZ_in_omega (n+1)))
  have ge (n : ℕ) : ∀ k : ℕ, natZ k ∈ ev q (natZ n) → n ≤ k := by
    induction n with
    | zero => exact fun k _ => Nat.zero_le k
    | succ n ih =>
      intro k y
      obtain ⟨j,t,d⟩ := (step_iff (h n) (h (n+1))).mp (w n).1 _ y
      obtain ⟨j,rfl⟩ := omegaZ_cases ((mem_powers.mp (h n)).2 t)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih j t) (natZ_lt.mp d))
  obtain ⟨k,rfl⟩ := omegaZ_cases z
  exact Nat.not_succ_le_self k (ge _ k ((kept_iff (h (k+1)) z).mp (w (k+1)).2))

end
end VerificationMaster.CutRanks
