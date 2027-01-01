import Boundary.Instruction
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace Machine
open Classical

def index (t i j : ℕ) := Nat.pair t (Nat.pair i j) + 1

def Good (D x n F : Z) :=
  ev F (natZ 0) = ∅ ∧ ∀ k ∈ n, ∀ t ∈ omegaZ, ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
    k = num D t (num D i j) → ev F (insert k k) = compute D x t (ev F i) (ev F j)

def Valid (D x n y : Z) := n ∈ omegaZ ∧ ∃ F ∈ D, Good D x n F ∧ y = ev F n

def decode (D x n : Z) := pickValue D (Valid D x n)

theorem index_cases (n : ℕ) : ∃ t i j, n + 1 = index t i j :=
  ⟨n.unpair.1,n.unpair.2.unpair.1,n.unpair.2.unpair.2,by simp [index]⟩

theorem below (t i j : ℕ) : i < index t i j ∧ j < index t i j :=
  ⟨Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _)),
    Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))⟩

theorem Good.step (m : ModelsZF D) {t' i' j' : ℕ} (a : Good D x (natZ (index t' i' j')) F) :
    ev F (natZ (index t' i' j')) =
      compute D x (natZ t') (ev F (natZ i')) (ev F (natZ j')) := by
  have k := a.2 _ (natZ_lt.mpr (Nat.lt_succ_self _)) _ (natZ_in_omega t')
    _ (natZ_in_omega i') _ (natZ_in_omega j') (by rw [num_eq m,num_eq m])
  rwa [← natZ_step] at k

theorem Good.down {n k : ℕ} (a : Good D x (natZ n) F) (h : k < n) :
    Good D x (natZ k) F :=
  ⟨a.1,fun _ t => a.2 _ ((isOrdinal_toZFSet _).mem_trans t (natZ_lt.mpr h))⟩

theorem Good.unique (m : ModelsZF D) {n : ℕ}
    (a : Good D x (natZ n) F) (b : Good D x (natZ n) G) : ev F (natZ n) = ev G (natZ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact a.1.trans b.1.symm
    | succ n =>
      obtain ⟨t,i,j,e⟩ := index_cases n
      rw [e] at a b ih ⊢
      obtain ⟨u,v⟩ := below t i j
      rw [a.step m,b.step m,ih i u (a.down u) (b.down u),ih j v (a.down v) (b.down v)]

theorem Valid.unique (m : ModelsZF D) (a : Valid D x i y) (b : Valid D x i z) : y = z := by
  obtain ⟨e,F,_,p,rfl⟩ := a
  obtain ⟨_,G,_,q,rfl⟩ := b
  obtain ⟨n,rfl⟩ := omegaZ_cases e
  exact p.unique m q

theorem decode_fn (m : ModelsZF D) (hx : x ∈ D) : Fn D (decode D x) := by
  have o := m.omega_mem
  have e := m.empty
  have tab := table_mem m
  have z := natZ_mem m 0
  apply Tm.pickValueOf (p := fun v y => Valid D x (v ()) y) m
  · unfold Valid Good num
    repeat' first | apply compute_tm m (Tm.const hx) | apply Tm.adjoin m | modelStep
  · exact fun _ _ _ _ _ _ a b => a.unique m b

theorem decode_tm {α : Type} [Fintype α] (m : ModelsZF D) (i j : α) :
    Tm D (fun v => decode D (v i) (v j)) := by
  have o := m.omega_mem
  have e := m.empty
  have tab := table_mem m
  have z := natZ_mem m 0
  apply Tm.pickValueOf (p := fun v y => Valid D (v i) (v j) y) m
  · unfold Valid Good num
    repeat' first | apply compute_tm m | apply Tm.adjoin m | modelStep
  · exact fun _ _ _ _ _ _ a b => a.unique m b

theorem decode_zero (m : ModelsZF D) : decode D x (natZ 0) = ∅ := by
  have a : ev (∅ : Z) (natZ 0) = ∅ := by simp [ev]
  exact pickValue_eq (p := Valid D x (natZ 0)) (fun _ _ _ _ p q => p.unique m q)
    m.empty ⟨natZ_in_omega 0,_,m.empty,⟨a,by simp [natZ]⟩,a.symm⟩

theorem decode_eq (m : ModelsZF D) (hx : x ∈ D) (t i j : ℕ) :
    decode D x (natZ (index t i j)) =
      compute D x (natZ t) (decode D x (natZ i)) (decode D x (natZ j)) := by
  suffices h : ∀ n : ℕ, Good D x (natZ n) (graphOn omegaZ (decode D x)) by
    simpa only [ev_graph (natZ_in_omega _)] using (h (index t i j)).step m
  have old := decode_fn m hx
  let E := graphOn omegaZ (decode D x)
  have he : E ∈ D := graph_mem m m.omega_mem old
  have u (n : ℕ) : ev E (natZ n) = decode D x (natZ n) := ev_graph (natZ_in_omega _)
  have zero : ev E (natZ 0) = ∅ := by
    rw [u,decode_zero m]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨zero,?_⟩
    intro k hk r hr l hl p hp e
    obtain ⟨a,s,rfl⟩ := natZ_cases hk
    obtain ⟨r,rfl⟩ := omegaZ_cases hr
    obtain ⟨l,rfl⟩ := omegaZ_cases hl
    obtain ⟨p,rfl⟩ := omegaZ_cases hp
    rw [num_eq m,num_eq m,natZ_inj] at e
    subst a
    rw [← natZ_step]
    let y := compute D x (natZ r) (ev E (natZ l)) (ev E (natZ p))
    have oldY : y ∈ D := by
      unfold y
      rw [u,u]
      exact compute_old m hx (natZ_mem m _) (old.val (natZ_mem m _)) (old.val (natZ_mem m _))
    let n' := index r l p
    have w := natZ_mem m n'
    let f := fun i => if i ∈ natZ n' then ev E i else y
    let H := graphOn omegaZ f
    have hH : H ∈ D := graph_mem m m.omega_mem (by unfold f; model)
    have eq (i : ℕ) (h : i < n') : ev H (natZ i) = ev E (natZ i) :=
      (ev_graph (natZ_in_omega i)).trans (ite_eq_left (natZ_lt.mpr h))
    have last : ev H (natZ n') = y :=
      (ev_graph (natZ_in_omega _)).trans (ite_eq_right (mem_irrefl _))
    change ev E (natZ n') = y
    rw [u]
    apply pickValue_eq (p := Valid D x (natZ n')) (fun _ _ _ _ a b => a.unique m b) oldY
    refine ⟨natZ_in_omega _,_,hH,⟨(eq 0 (Nat.succ_pos _)).trans zero,?_⟩,last.symm⟩
    intro k hk b hb c hc d hd t
    obtain ⟨j,hj,rfl⟩ := natZ_cases hk
    obtain ⟨b,rfl⟩ := omegaZ_cases hb
    obtain ⟨c,rfl⟩ := omegaZ_cases hc
    obtain ⟨d,rfl⟩ := omegaZ_cases hd
    rw [num_eq m,num_eq m,natZ_inj] at t
    subst j
    rw [← natZ_step]
    have le : index b c d ≤ n' := hj
    obtain ⟨v,z⟩ := below b c d
    rw [eq c (v.trans_le le),eq d (z.trans_le le)]
    rcases Nat.eq_or_lt_of_le le with e|h
    · have g := Nat.pair_eq_pair.mp (Nat.succ.inj e)
      obtain ⟨rfl,tailEq⟩ := g
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp tailEq
      exact last
    · exact (eq _ h).trans ((ih _ (h.trans_le s)).step m)

end Machine


end
end UniversalDet.Boundary

