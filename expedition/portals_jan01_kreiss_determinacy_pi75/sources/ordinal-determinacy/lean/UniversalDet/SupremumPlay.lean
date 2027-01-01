import UniversalDet.ClubEnumerate
import UniversalDet.ResponseClub

/-!
# Forcing the supremum of a play from either seat

At a closure point α of the strategy, the opponent can follow a
cofinal sequence in α. The enumerator and the resulting play both
belong to W. The sequence need not be strictly increasing.
-/
namespace UniversalDet.Supremum
noncomputable section
open ZFSet Companion ClubGame
variable {W K A : Z} {α κ : Ord} {i : Seat}

def IsSup (w K p a : Z) :=
  (∀ z ∈ a, ∃ n ∈ w, ∃ y ∈ K, pair n y ∈ p ∧ z ∈ y) ∧
    ∀ n ∈ w, ∀ y ∈ K, pair n y ∈ p → ∀ z ∈ y, z ∈ a

theorem unique {w p a c : Z} (u : IsSup w K p a) (v : IsSup w K p c) : a = c := by
  ext z
  constructor
  · intro h
    obtain ⟨n,hn,y,hy,k,l⟩ := u.1 z h
    exact v.2 n hn y hy k z l
  · intro h
    obtain ⟨n,hn,y,hy,k,l⟩ := v.1 z h
    exact u.2 n hn y hy k z l

def Preserves (σ : Strategy (Letter K)) (a : Z) :=
  ∀ l : List (Letter K), (∀ y ∈ l, y.val ∈ a) → (σ l).val ∈ a

theorem stays {σ : Strategy (Letter K)} {x y : Play (Letter K)}
    (closed : Preserves σ A) (small : ∀ n, (x n).val ∈ A)
    (one : Follows i σ y) (two : Follows (opposite i) (enumerator x) y) :
    ∀ n, (y n).val ∈ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases own : turn n = i
    · rw [one n own]
      apply closed
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact ih j.val j.isLt
    · have other : turn n = opposite i := by
        cases i <;> cases t : turn n <;> simp [t,opposite] at *
      rw [two n other]
      exact small _

theorem cofinal_input (h : α < κ) (c : Omega.CofOmega W α) :
    ∃ x : Play (Letter κ.toZFSet), playZ x ∈ W ∧
      (∀ n, (x n).val ∈ α.toZFSet) ∧ ∀ z ∈ α.toZFSet, ∃ n, z ∈ (x n).val := by
  obtain ⟨_,f,hf,k,t⟩ := c
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp k
  refine ⟨incl (Limit.Packing.sub h.le) ∘ x,hf,fun n => (x n).property,?_⟩
  intro z hz
  obtain ⟨i,hi,y,_,link,a⟩ := t z hz
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain rfl := (seqZ_apply _ _ _).mp link
  exact ⟨n,a⟩

theorem captures {σ : Strategy (Letter K)} {x y : Play (Letter K)}
    (closed : Preserves σ α.toZFSet) (small : ∀ n, (x n).val ∈ α.toZFSet)
    (cof : ∀ z ∈ α.toZFSet, ∃ n, z ∈ (x n).val)
    (one : Follows i σ y) (two : Follows (opposite i) (enumerator x) y) :
    IsSup omegaZ K (playZ y) α.toZFSet := by
  constructor
  · intro z hz
    obtain ⟨n,hn⟩ := cof z hz
    let j := opposite i
    refine ⟨_,natZ_in_omega (playerIndex j n),_,(x n).property,(seqZ_apply _ _ _).mpr ?_,hn⟩
    rw [two _ (player_turn j n),enumerator]
    have len : (prefixAt y (playerIndex j n)).length / 2 = n := by
      rw [Search.prefix_length]
      cases j <;> simp only [playerIndex] <;> omega
    rw [len]
  · intro k hk v _ hv z hz
    obtain ⟨n,rfl⟩ := omegaZ_cases hk
    obtain rfl := (seqZ_apply _ _ _).mp hv
    exact (isOrdinal_toZFSet α).isTransitive _ (stays closed small one two n) hz

theorem play (m : ModelsZF W) (hk : κ.toZFSet ∈ W) (h : α < κ)
    (c : Omega.CofOmega W α) (σ : Strategy (Letter κ.toZFSet))
    (hs : strategyZ σ ∈ W) (closed : Preserves σ α.toZFSet) (i : Seat) :
    ∃ y : Play (Letter κ.toZFSet), playZ y ∈ W ∧ Follows i σ y ∧
      IsSup omegaZ κ.toZFSet (playZ y) α.toZFSet := by
  obtain ⟨x,hx,small,cof⟩ := cofinal_input h c
  have ht := enum_mem m hk x hx
  cases i with
  | first =>
    exact ⟨_,Match.internal m hk hs ht,against_first _ _,
      captures closed small cof (against_first _ _) (against_second _ _)⟩
  | second =>
    exact ⟨_,Match.internal m hk ht hs,against_second _ _,
      captures closed small cof (against_second _ _) (against_first _ _)⟩

end
end UniversalDet.Supremum
