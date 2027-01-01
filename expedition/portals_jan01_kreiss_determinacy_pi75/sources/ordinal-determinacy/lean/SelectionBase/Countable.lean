import SelectionBase.Result

namespace VerificationMaster.SelectionBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback SuslinSelect Classical
variable {W D T X Y I J H K L F G A B C E M R U P s i j k x y z d a b u r w v g : Z}
set_option maxHeartbeats 1400000

/-- A state is a real set of currently active natural indices.
All occurrences of an old index value must survive for its value
to be in the displayed set. -/
def live (D I F : Z) := (prod (Cantor D) I).sep fun z =>
  ∀ i ∈ omegaZ, ev F i = right z → i ∈ left z

def progress (D : Z) := (prod (Cantor D) (Cantor D)).sep fun z =>
  ∀ i ∈ right z, ∃ j ∈ left z, j ∈ i

theorem active (s : x ∈ Cantor D) (h : a ∈ I) :
    pair x a ∈ live D I F ↔ ∀ i ∈ omegaZ, ev F i = a → i ∈ x := by
  simp only [live,mem_sep,pair_mem_prod,s,h,left_pair,right_pair,true_and]

theorem grows (s : x ∈ Cantor D) (h : y ∈ Cantor D) :
    pair x y ∈ progress D ↔ ∀ i ∈ y, ∃ j ∈ x, j ∈ i := by
  simp only [progress,mem_sep,pair_mem_prod,s,h,left_pair,right_pair,true_and]

theorem reduce {p : Z → Prop} (m : ModelsZF D) (r : Pred D p)
    (i : F ∈ D) (s : x ∈ Cantor D) (kills : x.Nonempty → ¬ p (ev F (firstIn x)))
    (onto : ∀ a ∈ I, ∃ j ∈ omegaZ, ev F j = a) :
    ∃ y ∈ Cantor D, pair x y ∈ progress D ∧ ∀ a ∈ I,
      pair y a ∈ live D I F ↔ pair x a ∈ live D I F ∧ p a := by
  let y := x.sep fun j => p (ev F j)
  obtain ⟨v,k⟩ := mem_powers.mp s
  have h : y ∈ Cantor D := mem_powers.mpr ⟨Rel.sep m v (r.use (by model)),
    fun _ t => k (mem_sep.mp t).1⟩
  refine ⟨_,h,(grows s h).mpr ?_,?_⟩
  · intro j b
    obtain ⟨z,c⟩ := mem_sep.mp b
    by_contra e
    have w : firstIn x = j := by
      apply singleton_union z
      intro l a
      have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
      rcases (o.mem (k a)).mem_trichotomous (o.mem (k z)) with r|r|r
      · exact (e ⟨_,a,r⟩).elim
      · subst l
        exact iff_of_true (fun q u w => e ⟨_,w,u⟩) rfl
      exact ⟨fun b => (b _ r z).elim,fun t => (mem_irrefl _ (t ▸ r)).elim⟩
    exact kills ⟨_,z⟩ (by rwa [w])
  intro a t
  rw [active h t,active s t]
  constructor
  · intro q
    obtain ⟨j,g,rfl⟩ := onto _ t
    exact ⟨fun _ u e => (mem_sep.mp (q _ u e)).1,(mem_sep.mp (q _ g rfl)).2⟩
  exact fun ⟨q,b⟩ j e f => mem_sep.mpr ⟨q _ e f,f.symm ▸ b⟩

theorem cut_moves (m : ModelsZF D) (i : F ∈ D) (onto : ∀ a ∈ I, ∃ j ∈ omegaZ, ev F j = a) :
    CutTree.moves I (Cantor D) (powers D I) (progress D) (live D I F) := by
  intro x s A b
  have v := (mem_powers.mp b).1
  by_cases z : ev F (firstIn x) ∈ A
  · obtain ⟨y,t,j,q⟩ := reduce (p := fun a => a ∉ A) m (by model) i s (fun _ e => e z) onto
    exact ⟨_,t,j,.inr q⟩
  obtain ⟨y,t,j,q⟩ := reduce (p := fun a => a ∈ A) m (by model) i s (fun _ => z) onto
  exact ⟨_,t,j,.inl q⟩

theorem step_num (n : ℕ) : Search.Code.Succ (natZ n) (natZ (n+1)) := by
  rw [natZ_step]
  exact ⟨mem_insert _ _,fun _ g => mem_insert_of_mem _ g,
    fun _ g => (mem_insert_iff.mp g).symm⟩

theorem cut_wins (onto : ∀ a ∈ I, ∃ j ∈ omegaZ, ev F j = a) :
    CutTree.wins D I (Cantor D) omegaZ (progress D) (live D I F) := by
  intro a t q _ f h
  have v (n : ℕ) := value f (natZ_in_omega n)
  have step (n : ℕ) := h _ (natZ_in_omega n) _ (natZ_in_omega (n+1)) (step_num n) _
    (v n) _ (v (n+1)) (entry f (natZ_in_omega _)) (entry f (natZ_in_omega _))
  have large (n b : ℕ) (e : natZ b ∈ ev q (natZ n)) : n ≤ b := by
    induction n generalizing b with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨j,z,p⟩ := (grows (v n) (v _)).mp (step n).1 _ e
      obtain ⟨k,rfl⟩ := omegaZ_cases ((mem_powers.mp (v n)).2 z)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ z) (natZ_lt.mp p))
  obtain ⟨j,b,e⟩ := onto _ t
  obtain ⟨k,rfl⟩ := omegaZ_cases b
  exact (Nat.not_succ_le_self k) (large (k+1) k ((active (v _) t).mp (step (k+1)).2 _ b e))

theorem of_enumeration (m : ModelsZF D) (h : I ∈ D) (i : F ∈ D)
    (onto : ∀ a ∈ I, ∃ j ∈ omegaZ, ev F j = a) : CutTree.Available D I := by
  have w := m.omega_mem
  have c := cantor_mem m
  have old : live D I F ∈ D := by
    apply Rel.sep m (m.product c h)
    unfold left right
    model
  have good : progress D ∈ D := by
    apply Rel.sep m (m.product c c)
    unfold left right
    model
  have r : omegaZ ∈ Cantor D := mem_powers.mpr ⟨w,fun _ e => e⟩
  exact ⟨_,good,_,old,⟨_,r,fun _ j => (active r j).mpr fun _ b _ => b⟩,
    cut_moves m i onto,cut_wins onto⟩

theorem countable (m : ModelsZF D) (e : I ∈ CountableIn D I) : CutTree.Available D I := by
  have h := (countable_parts e).1
  rcases (mem_sep.mp e).2 with t|⟨F,i,f,s⟩
  · exact of_enumeration m h m.empty fun _ a => (t ⟨_,a,rfl⟩).elim
  apply of_enumeration m h i
  intro a t
  obtain ⟨j,p,q⟩ := s _ t
  exact ⟨_,p,ev_eq (isFunc_iff.mp f).2.1 q⟩

end
end VerificationMaster.SelectionBase
