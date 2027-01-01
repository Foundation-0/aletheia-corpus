import Comparison.Follow

/-! Read the visible position and the current state from a finite tape
of actual answers. Retain the full tape for history-dependent rules. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Iteration Companion

namespace Tape
variable {P p r l n q : Z}
abbrev Stream (B X : Z) := Play (Letter (prod B X))

def visible (y : Stream B X) : Play (Letter X) := fun n => (Companion.unpack (y n)).2
def state (q : Z) (y : Stream B X) : ℕ → Z
  | 0 => q
  | i+1 => (Companion.unpack (y i)).1.val

theorem entry (y : Stream B X) (q : Z) (i : ℕ) :
    (y i).val = pair (state q y (i+1)) (visible y i).val := parts _

theorem state_mem (hq : q ∈ B) (y : Stream B X) (i : ℕ) : state q y i ∈ B := by
  cases i with
  | zero => exact hq
  | succ i => exact (Companion.unpack (y i)).1.property

theorem visible_mem (m : ModelsZF D) (hb : B ∈ D) (hx : X ∈ D)
    (y : Stream B X) (hy : playZ y ∈ D) : playZ (visible y) ∈ D := by
  let T := fun (_ : Z) (v : Fin 3 → Z) i x => ∃ z ∈ v 0, ∃ r ∈ v 1,
    pair i z ∈ v 2 ∧ z = pair r x
  have c : Definable T := by intro β g a b; unfold T; firstOrder
  have v : InModel D ![prod B X,B,playZ y] := by
    intro i; fin_cases i; exact m.product hb hx; exact hb; exact hy
  have e : playZ (visible y) =
      filterPairs (prod omegaZ X) (T D ![prod B X,B,playZ y]) := by
    ext z
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := mem_range.mp h
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,(visible y i).property⟩,
        _,(y i).property,_,(Companion.unpack (y i)).1.property,(seqZ_apply _ _ _).mpr rfl,parts _⟩
    · intro h
      unfold filterPairs at h
      obtain ⟨k,i,x,rfl,a,_,b,_,e,t⟩ := mem_sep.mp h
      obtain ⟨j,rfl⟩ := omegaZ_cases (pair_mem_prod.mp k).1
      obtain rfl := (seqZ_apply _ _ _).mp e
      exact (seqZ_apply _ _ _).mpr (pair_inj.mp ((parts (y j)).symm.trans t)).2
  rw [e]
  exact internal_pairs m (m.product m.omega_mem hx) (@c) v

def View (z P B X q p n l r : Z) :=
  IsFunc n P p ∧ IsFunc n X l ∧
  (∀ i ∈ n, ∀ a ∈ P, pair i a ∈ p → ∃ b ∈ B, ∃ x ∈ X, a = pair b x ∧ pair i x ∈ l) ∧
  ((n = z ∧ r = q) ∨ ∃ j ∈ n, ∃ a ∈ P, ∃ x ∈ X, Succ j n ∧ pair j a ∈ p ∧ a = pair r x)

theorem history_at (x : Play (Letter X)) {i n : ℕ} (h : i < n) :
    pair (natZ i) (x i).val ∈ posZ (prefixAt x n) :=
  (Match.history_mem _ _ _).mpr ⟨i,h,rfl⟩

theorem view_iff (y : Stream B X) (i : ℕ) :
    View (natZ 0) (prod B X) B X q (posZ (prefixAt y i)) n l r ↔
      n = natZ i ∧ l = posZ (prefixAt (visible y) i) ∧ r = state q y i := by
  constructor
  · rintro ⟨a,b,h,k⟩
    obtain rfl := equal_length a (Match.history y i)
    refine ⟨rfl,?_,?_⟩
    · refine Match.agree b (Match.history _ _) (isFunc_iff.mp b).2.1
        (fun _ z => z) ?_
      intro z hz
      obtain ⟨j,hj,rfl⟩ := (Match.history_mem _ _ _).mp hz
      obtain ⟨b,_,x,_,e,t⟩ := h _ (natZ_lt.mpr hj) _ (y j).property (history_at y hj)
      rw [← (pair_inj.mp ((parts (y j)).symm.trans e)).2] at t
      exact t
    · rcases k with ⟨e,rfl⟩|⟨j,hj,a,_,x,_,s,k,e⟩
      · obtain rfl := natZ_inj.mp e
        rfl
      · obtain ⟨j,lt,rfl⟩ := natZ_cases hj
        obtain rfl := natZ_inj.mp ((succ_iff _ _).mp s)
        obtain rfl := (isFunc_iff.mp (Match.history y _)).2.1 k (history_at y lt)
        exact (pair_inj.mp (e.symm.trans (parts (y j)))).1
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨Match.history _ _,Match.history _ _,?_,?_⟩
    · intro j hj a _ k
      obtain ⟨j,lt,rfl⟩ := natZ_cases hj
      obtain rfl := (isFunc_iff.mp (Match.history y i)).2.1 k (history_at y lt)
      exact ⟨_,(Companion.unpack (y j)).1.property,_,(visible y j).property,parts _,history_at _ lt⟩
    · cases i with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ i =>
        have hi := Nat.lt_succ_self i
        exact .inr ⟨_,natZ_lt.mpr hi,_,(y i).property,_,(visible y i).property,
          (succ_iff _ _).mpr rfl,history_at y hi,parts _⟩

end Tape

end
end UniversalDet.TA
