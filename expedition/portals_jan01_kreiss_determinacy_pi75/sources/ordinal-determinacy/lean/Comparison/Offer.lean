import Comparison.Choose
import Comparison.Operations

/-! Append an offered cut to the visible history and ask Choose
at the unchanged state. The answer is a full token. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C} {cut : Weak.Program D (Sets D I)}

variable {h n₀ : ℕ}

def Offer (D ω X E l r A z : Z) :=
  ∃ n ∈ ω, IsFunc n X l ∧ ∃ a ∈ D, a = pair n A ∧
    ∃ p ∈ D, Adjoins a l p ∧ ∃ k ∈ D, k = pair p r ∧ pair k z ∈ E

theorem wider (s : C ⊆ X) (x : Play (Letter C)) (n : ℕ) :
    IsFunc (natZ n) X (posZ (prefixAt x n)) := by
  have k := Match.history x n
  refine ⟨?_,k.2⟩
  intro z hz
  obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (k.1 hz)
  exact pair_mem_prod.mpr ⟨a,s b⟩

theorem prolong (x : Play (Letter C)) (n : ℕ) :
    posZ (prefixAt x (n+1)) = insert (pair (natZ n) (x n).val) (posZ (prefixAt x n)) := by
  ext z
  rw [Match.history_mem,mem_insert_iff,Match.history_mem]
  constructor
  · rintro ⟨i,k,rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp k with l|rfl
    · exact .inr ⟨i,l,rfl⟩
    exact .inl rfl
  · rintro (rfl|⟨i,k,rfl⟩)
    · exact ⟨_,Nat.lt_succ_self _,rfl⟩
    · exact ⟨_,Nat.lt_succ_of_lt k,rfl⟩

theorem offer_iff (m : ModelsZF D) (hx : X ∈ D) (he : E ∈ D) (hl : IsFunc (natZ h) X l)
    (ha : A ∈ X) :
    Offer D omegaZ X E l r A z ↔ pair (pair (Tuples.appendAt (natZ h) l A) r) z ∈ E := by
  constructor
  · rintro ⟨n,_,f,_,_,rfl,p,_,a,_,_,rfl,k⟩
    obtain rfl := Iteration.equal_length f hl
    rw [adjoins_iff.mp a] at k
    exact k
  · intro k
    have e := fst_in m.trans (m.trans _ he k)
    exact ⟨_,natZ_in_omega h,hl,_,m.ordered (natZ_mem m _) (m.trans _ hx ha),rfl,
      _,fst_in m.trans e,adjoins_iff.mpr rfl,_,e,rfl,k⟩

theorem offer_next (m : ModelsZF D) (hx : X ∈ D) (s : C ⊆ X) (x : Play (Letter C)) (i : ℕ) :
    Offer D omegaZ X w.rule (posZ (prefixAt x i)) r (x i).val z ↔
      Allows w (posZ (prefixAt x (i+1))) r z := by
  rw [offer_iff m hx w.instructions (wider s x i) (s (x i).property),Allows,prolong]
  rfl

def CanKeep (D ω X B C E I a l r A : Z) :=
  ∃ q ∈ B, ∃ y ∈ C, ∃ z ∈ D, z = pair q y ∧ Offer D ω X E l r A z ∧ (a ∈ A ↔ y = I)

def continueCut : Rule 8 := fun W v n _ l r z =>
  (n ∈ v 0 → ∃ A ∈ v 1, z = pair r A ∧
    CanKeep W (v 2) (v 3) (v 4) (v 1) (v 5) (v 6) (v 7) l r A) ∧
  (n ∉ v 0 → ∃ j ∈ n, ∃ A ∈ v 1, ∃ q ∈ v 4, ∃ y ∈ v 1, ∃ k ∈ W, Succ j n ∧ pair j A ∈ l ∧
    z = pair q y ∧ k = pair l r ∧ pair k z ∈ v 5 ∧ (v 7 ∈ A ↔ y = v 6))

theorem continue_code : Coded continueCut := by
  intro β g n p l r z
  unfold continueCut CanKeep Offer Succ Adjoins
  firstOrder

def Alive (D I B C E q a : Z) (y : Tape.Stream B C) (n : ℕ) :=
  (turn n = .first → state q y (n+1) = state q y n ∧ CanKeep D omegaZ (Sets D I)
    B C E I a (posZ (prefixAt (visible y) n)) (state q y n) (visible y n).val) ∧
  (turn n ≠ .first → pair (pair (posZ (prefixAt (visible y) n)) (state q y n)) (y n).val ∈ E ∧
    (∀ j, n = j+1 → (a ∈ (visible y j).val ↔ (visible y n).val = I)))

def params (D I B C E a : Z) :=
  ![Weak.Device.rounds .first D,C,omegaZ,Sets D I,B,E,I,a]

theorem alive_of_step (m : ModelsZF D)
    (h : step continueCut D (params D I B C E a) q u n₀ (u n₀).val) :
    Alive D I B C E q a u n₀ := by
  constructor
  · intro e
    obtain ⟨_,_,k,t⟩ := h.1 ((Weak.Device.round_iff m n₀).mpr e)
    obtain ⟨l,rfl⟩ := pair_inj.mp ((entry u q n₀).symm.trans k)
    exact ⟨l,t⟩
  · intro e
    obtain ⟨j,hj,A,_,_,_,_,_,_,_,s,k,t,rfl,v,b⟩ :=
      h.2 (fun t => e ((Weak.Device.round_iff m n₀).mp t))
    refine ⟨v,?_⟩
    rintro i rfl
    obtain rfl := Tuples.prior (visible u) hj s k
    obtain rfl := (pair_inj.mp ((entry u q (i+1)).symm.trans t)).2
    exact b
end Cut

end
end UniversalDet.TA
