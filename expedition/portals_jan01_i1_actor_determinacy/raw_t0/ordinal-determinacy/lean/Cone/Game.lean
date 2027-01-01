import Cone.Compute

namespace UniversalDet.Stronger.Cone
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Boundary.ChoiceGame
open Classical Companion
variable {D A x y z H : Z}

/-- The opponent writes one bit per round on either seat. -/
def reply (D x p : Z) := if
    ∃ i ∈ x, ∃ j ∈ omegaZ, plus D i i j ∧ (IsFunc j omegaZ p ∨ IsFunc (insert j j) omegaZ p)
  then natZ 1 else natZ 0

def send (D x : Z) : Strat := fun l => ⟨reply D x (posZ l),by
  unfold reply
  split <;> exact natZ_in_omega _⟩

theorem send_old (m : ModelsZF D) (hx : x ∈ Cantor D) : strategyZ (send D x) ∈ D := by
  have a := (mem_powers.mp hx).1
  have b := m.empty
  have o := m.omega_mem
  have z := natZ_mem m 0
  have u := natZ_mem m 1
  rw [graph_of m _ (reply D x) fun _ => rfl]
  apply graph_mem m (positions_in m o)
  unfold reply plus
  uniform

theorem len_eq {l : Pos} {j : ℕ} (h : IsFunc (natZ j) omegaZ (posZ l)) :
    l.length = j := by
  obtain ⟨r,k,e⟩ := posZ_onto h
  rwa [← posZ_injective e]

theorem send_val (m : ModelsZF D) (hx : x ∈ Cantor D) (l : Pos) :
    val (send D x l) = bit x (l.length / 2) := by
  apply natZ_inj.mp
  rw [val_spec]
  change reply D x (posZ l) = _
  unfold reply bit
  split
  · rename_i h
    obtain ⟨i,hi,j,_,p,t⟩ := h
    obtain ⟨i,rfl⟩ := omegaZ_cases ((mem_powers.mp hx).2 hi)
    rw [(plus_nat m _ _).mp p,← natZ_step] at t
    have e : l.length / 2 = i := by
      rcases t with a|b
      · rw [len_eq a]
        omega
      · rw [len_eq b]
        omega
    rw [e,ite_eq_left hi]
  · rename_i h
    apply Eq.symm
    rw [ite_eq_right]
    intro e
    apply h
    refine ⟨_,e,_,natZ_in_omega _,(plus_nat m _ _).mpr rfl,?_⟩
    rw [← natZ_step]
    rcases Nat.mod_two_eq_zero_or_one l.length with a|b
    · left
      rw [show l.length / 2 + l.length / 2 = l.length by omega]
      exact posZ_isFunc l
    · right
      rw [show l.length / 2 + l.length / 2 + 1 = l.length by omega]
      exact posZ_isFunc l

theorem extracts (p : PlayNat) (a : ℕ)
    (h : ∀ i, val (p (i+i+a)) = bit x i) : Computes (digits (playZ p)) x := by
  have u : Nat.Primrec (fun i => i+i+a) :=
    Primrec.nat_iff.mp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id Primrec.id)
      (Primrec.const a))
  have o : Nat.RecursiveIn {oracle (digits (playZ p))} (oracle (digits (playZ p))) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply (o.comp u.recursiveIn).of_eq
  intro n
  simp [oracle,digits_bit,h]
  unfold bit
  split <;> rfl

theorem digits_real (m : ModelsZF D) (h : H ∈ D) : digits H ∈ Cantor D := by
  have n := natZ_mem m 1
  exact mem_powers.mpr ⟨Rel.sep m m.omega_mem (by model),sep_subset⟩

def arena (D A : Z) := (sequences D omegaZ).sep fun p =>
  ev (graphOn (Cantor D) (degree D)) (digits p) ∈ A

theorem legal (m : ModelsZF D) (h : A ∈ D) : IsPayoff D omegaZ (arena D A) := by
  have o := m.omega_mem
  have b := m.empty
  have u := natZ_mem m 1
  have t := (oracle_coding D m).1
  refine ⟨Rel.sep m (sequences_in m o) ?_, fun _ v =>
    isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp v).1).2⟩
  unfold digits
  model

theorem arena_iff (m : ModelsZF D) (p : PlayNat) (hp : playZ p ∈ D) :
    playZ p ∈ arena D A ↔ degree D (digits (playZ p)) ∈ A := by
  have t : playZ p ∈ sequences D omegaZ :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (play_isFunc p).1,hp⟩,play_isFunc p⟩
  rw [arena,mem_sep,and_iff_right t,ev_graph (digits_real m hp)]

end
end UniversalDet.Stronger.Cone
