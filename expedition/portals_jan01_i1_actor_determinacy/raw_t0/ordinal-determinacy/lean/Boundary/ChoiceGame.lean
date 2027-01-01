import Boundary.OracleProof
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace ChoiceGame
open Classical Companion

def RealFamily (D F : Z) :=
  F ∈ D ∧ IsFunc omegaZ (powers D (Cantor D)) F ∧ ∀ i ∈ omegaZ, (ev F i).Nonempty

abbrev PlayNat := Play (Letter omegaZ)
abbrev Strat := Strategy (Letter omegaZ)

def odd (D i k : Z) := ∃ j ∈ omegaZ, plus D i i j ∧ k = insert j j

theorem odd_eq (m : ModelsZF D) (n : ℕ) :
    odd D (natZ n) i ↔ i = natZ (n+n+1) := by
  rw [natZ_step]
  exact ⟨by rintro ⟨j,_,h,rfl⟩; rw [(plus_nat m _ _).mp h],
    fun h => ⟨_,natZ_in_omega _,(plus_nat m _ _).mpr rfl,h⟩⟩

def answer (D p : Z) := omegaZ.sep fun i =>
  ∃ k ∈ omegaZ, odd D i k ∧ pair k (natZ 1) ∈ p

theorem answer_iff (m : ModelsZF D) (p : PlayNat) (n : ℕ) :
    natZ n ∈ answer D (playZ p) ↔ (p (n+n+1)).val = natZ 1 := by
  rw [answer,mem_sep,and_iff_right (natZ_in_omega n)]
  simp_rw [odd_eq m]
  exact ⟨by rintro ⟨_,_,rfl,h⟩; exact (seqZ_apply _ _ _).mp h,
    fun h => ⟨_,natZ_in_omega _,rfl,(seqZ_apply _ _ _).mpr h⟩⟩

theorem answer_real (m : ModelsZF D) (h : s ∈ D) : answer D s ∈ Cantor D := by
  have a0 := m.empty
  have w := m.omega_mem
  have z := natZ_mem m 0
  have r := natZ_mem m 1
  refine mem_powers.mpr ⟨Rel.sep m w ?_,sep_subset⟩
  unfold odd plus
  uniform

def test (D F : Z) := (sequences D omegaZ).sep fun p =>
  answer D p ∉ ev F (ev p (natZ 0))

theorem payoff (m : ModelsZF D) (h : F ∈ D) : IsPayoff D omegaZ (test D F) := by
  have a0 := m.empty
  have w := m.omega_mem
  have z := natZ_mem m 0
  have r := natZ_mem m 1
  refine ⟨Rel.sep m (sequences_in m w) ?_,fun _ t =>
    isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp t).1).2⟩
  unfold answer odd plus
  uniform

theorem outcome (F : Z) (p : PlayNat) (k : playZ p ∈ D) :
    playZ p ∉ test D F ↔ answer D (playZ p) ∈ ev F (p 0).val := by
  have e : ev (playZ p) (natZ 0) = (p 0).val :=
    ev_eq (isFunc_iff.mp (play_isFunc p)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  have t : playZ p ∈ sequences D omegaZ :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (play_isFunc p).1,k⟩,play_isFunc p⟩
  rw [test,mem_sep,and_iff_right t,not_not,e]

theorem graph_of (m : ModelsZF D) (s : Strat) (q : Z → Z)
    (h : ∀ l, (s l).val = q (posZ l)) :
    strategyZ s = graphOn (Positions D omegaZ) q := by
  ext z
  constructor
  · intro a
    obtain ⟨l,rfl⟩ := mem_range.mp a
    exact pair_graphOn.mpr ⟨Companion.position m m.omega_mem l,h l⟩
  · intro a
    obtain ⟨p,t,rfl⟩ := mem_graphOn.mp a
    obtain ⟨l,rfl⟩ := as_list t
    exact (strategyZ_at _ _ _).mpr (h l)

def say (D x p : Z) :=
  if ∃ i ∈ x, ∃ k ∈ omegaZ, odd D i k ∧ IsFunc k omegaZ p then natZ 1 else natZ 0

def write (D x : Z) : Strat := fun l => ⟨say D x (posZ l),by
  unfold say; split <;> exact natZ_in_omega _⟩

theorem internal (m : ModelsZF D) (hx : x ∈ Cantor D) : strategyZ (write D x) ∈ D := by
  have a0 := m.empty
  have w := m.omega_mem
  have z := natZ_mem m 0
  have r := natZ_mem m 1
  have a := (mem_powers.mp hx).1
  rw [graph_of m _ (say D x) (fun _ => rfl)]
  apply graph_mem m (positions_in m w)
  unfold say odd plus
  uniform

theorem writes (m : ModelsZF D) (hx : x ∈ Cantor D) (s : Strat)
    (hs : strategyZ s ∈ D) : answer D (playZ (against s (write D x))) = x := by
  apply real_ext (answer_real m (Match.internal m m.omega_mem hs (internal m hx))) hx
  intro n
  have e : turn (n+n+1) = .second := by unfold turn; split <;> first | rfl | omega
  rw [answer_iff m,against_second _ _ _ e]
  let l := prefixAt (against s (write D x)) (n+n+1)
  have b : l.length = n+n+1 := Search.prefix_length _ _
  change say D x (posZ l) = _ ↔ _
  unfold say
  split
  · rename_i h
    obtain ⟨i,a,k,_,o,p⟩ := h
    obtain ⟨j,rfl⟩ := omegaZ_cases ((mem_powers.mp hx).2 a)
    rw [(odd_eq m _).mp o] at p
    obtain ⟨l',d,v⟩ := posZ_onto p
    obtain rfl := posZ_injective v
    have u : j = n := by omega
    rw [u] at a
    exact iff_of_true rfl a
  · rename_i h
    have t := posZ_isFunc l
    rw [b] at t
    exact iff_of_false (by simp [natZ_inj])
      fun a => h ⟨_,a,_,natZ_in_omega _,(odd_eq m _).mpr rfl,t⟩

end ChoiceGame


end
end UniversalDet.Boundary

