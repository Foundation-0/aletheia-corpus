import Revised.Extras.Ordinary

/-! Internal implementation of the first-illegal-move convention on
fixed alphabets, retaining an arbitrary internal payoff on legal plays. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

variable {x : Play (Letter X)} {n : ℕ}

def row (S X C B p i : Z) : Prop :=
  ∀ z ∈ X, pair i z ∈ p → (i ∈ S → z ∈ C) ∧ (i ∉ S → z ∈ B)

def accepts (ω S F X C B A p : Z) : Prop :=
  ((∀ i ∈ ω, row S X C B p i) ∧ p ∈ A) ∨
  ∃ i ∈ ω, (∀ j ∈ i, row S X C B p j) ∧ ¬ row S X C B p i ∧ i ∉ F

def payoff (D X A : Z) (b : Seat) (C B : Z) :=
  (sequences D X).sep (accepts omegaZ (Device.rounds b D) (Device.rounds .first D) X C B A)

theorem payoff_mem (m : ModelsZF D) (hx : X ∈ D) (hc : C ∈ D) (hb : B ∈ D)
    (ha : A ∈ D) (b : Seat) : IsPayoff D X (payoff D X A b C B) := by
  have p : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      accepts (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v none)) := by
    unfold accepts row
    firstOrder
  have v : InModel D ![omegaZ,Device.rounds b D,Device.rounds .first D,X,C,B,A] := by
    intro i; fin_cases i
    exact m.omega_mem
    exact Device.rounds_mem m _
    exact Device.rounds_mem m _
    exact hx
    exact hc
    exact hb
    exact ha
  exact ⟨p.sep m (sequences_in m hx) _ v,
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩

theorem row_iff (m : ModelsZF D) :
    row (Device.rounds b D) X C B (playZ x) (natZ n) ↔ Legal b C B n (x n).val := by
  constructor
  · intro u
    have h := u _ (x n).property ((seqZ_apply _ _ _).mpr rfl)
    rw [Device.round_iff m] at h
    exact h
  rintro h z _ k
  obtain rfl := (seqZ_apply _ _ _).mp k
  rw [Device.round_iff m]
  exact h

theorem payoff_legal (m : ModelsZF D) (h : playZ x ∈ D)
    (l : ∀ i, Legal b C B i (x i).val) :
    playZ x ∈ payoff D X A b C B ↔ playZ x ∈ A := by
  have e : ∀ i ∈ omegaZ, row (Device.rounds b D) X C B (playZ x) i := by
    intro i k
    obtain ⟨j,rfl⟩ := omegaZ_cases k
    exact (row_iff m).mpr (l j)
  rw [payoff,mem_sep,and_iff_right (all_sequences x h)]
  constructor
  · rintro (k|⟨i,u,_,p,_⟩)
    · exact k.2
    exact (p (e i u)).elim
  exact fun a => .inl ⟨e,a⟩

theorem first_illegal (m : ModelsZF D) :
    FirstIllegal D X (payoff D X A b C B) b C B := by
  intro x h n l bad
  let test := row (Device.rounds b D) X C B (playZ x)
  have earlier (j) (k : j ∈ natZ n) : test j := by
    obtain ⟨i,t,rfl⟩ := natZ_cases k
    exact (row_iff m).mpr (l i t)
  have miss : ¬ test (natZ n) := fun p => bad ((row_iff m).mp p)
  have hit : playZ x ∈ payoff D X A b C B ↔ turn n ≠ .first := by
    rw [payoff,mem_sep,and_iff_right (all_sequences x h)]
    constructor
    · rintro (⟨f,_⟩|⟨j,hj,e,q,a⟩)
      · exact (miss (f _ (natZ_in_omega n))).elim
      obtain ⟨i,rfl⟩ := omegaZ_cases hj
      rcases lt_trichotomy i n with u|rfl|u
      · exact (q (earlier _ (natZ_lt.mpr u))).elim
      · exact fun k => a ((Device.round_iff m i).mpr k)
      exact (miss (e _ (natZ_lt.mpr u))).elim
    intro off
    exact .inr ⟨_,natZ_in_omega n,earlier,miss,fun p => off ((Device.round_iff m n).mp p)⟩
  cases b with
  | first => exact hit
  | second =>
    change playZ x ∉ _ ↔ _
    exact (not_congr hit).trans (by cases turn n <;> decide)

end
end UniversalDet.Revised.Extras
