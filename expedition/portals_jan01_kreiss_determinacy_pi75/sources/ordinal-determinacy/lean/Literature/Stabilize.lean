import Literature.Labels
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
namespace Labels

def stable (F z i v : Z) :=
  ∃ n ∈ omegaZ, ∀ k ∈ omegaZ, n ∈ k ∨ n = k → ev (ev F i) (ev z k) = v

theorem stable_iff (F z i v : Z) :
    stable F z i v ↔ ∃ n : ℕ, ∀ k : ℕ, n ≤ k → ev (ev F i) (ev z (natZ k)) = v := by
  constructor
  · rintro ⟨n,a,h⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    exact ⟨n,fun k b => h _ (natZ_in_omega k)
      ((Nat.lt_or_eq_of_le b).imp natZ_lt.mpr (congrArg natZ))⟩
  rintro ⟨n,h⟩
  refine ⟨_,natZ_in_omega n,fun k a b => ?_⟩
  obtain ⟨k,rfl⟩ := omegaZ_cases a
  exact h k (b.elim (fun t => Nat.le_of_lt (natZ_lt.mp t)) (fun t => (natZ_inj.mp t).le))

theorem sequence (m : ModelsZF D) (f : F ∈ D) (d : z ∈ D) (l : L ∈ D)
    (a : ∀ i ∈ omegaZ, ∃ v ∈ L, stable F z i v) :
    ∃ t ∈ sequences D L, ∀ i ∈ omegaZ, stable F z i (ev t i) := by
  have zero := m.empty
  have o := m.omega_mem
  let t := (prod omegaZ L).sep fun p =>
    ∃ i ∈ omegaZ, ∃ v ∈ L, p = pair i v ∧ stable F z i v
  have b : t ∈ D := by
    apply Rel.sep m (m.product o l)
    unfold stable
    uniform
  have e (i v) : pair i v ∈ t ↔ i ∈ omegaZ ∧ v ∈ L ∧ stable F z i v := by
    simp only [t,mem_sep,pair_mem_prod,pair_inj]
    constructor
    · rintro ⟨⟨q,r⟩,_,_,_,_,⟨rfl,rfl⟩,y⟩
      exact ⟨q,r,y⟩
    exact fun ⟨q,r,y⟩ => ⟨⟨q,r⟩,_,q,_,r,⟨rfl,rfl⟩,y⟩
  have g : IsFunc omegaZ L t := by
    refine ⟨sep_subset,fun i k => ?_⟩
    obtain ⟨v,y,u⟩ := a _ k
    refine ⟨v,(e i v).mpr ⟨k,y,u⟩,fun w h => ?_⟩
    obtain ⟨n,r⟩ := (stable_iff _ _ _ _).mp u
    obtain ⟨j,p⟩ := (stable_iff _ _ _ _).mp ((e i w).mp h).2.2
    exact (p _ (Nat.le_max_left j n)).symm.trans (r _ (Nat.le_max_right j n))
  exact ⟨_,stream.mpr ⟨b,g⟩,fun _ h => ((e _ _).mp (pair_at g h)).2.2⟩

theorem prefix_bound (n : ℕ) (q : Z → ℕ → Prop)
    (h : ∀ i ∈ omegaZ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → q i k) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ i ∈ natZ n, q i k := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ t => (by simp [natZ] at t : False).elim⟩
  | succ n ih =>
    obtain ⟨l,a⟩ := ih
    obtain ⟨r,b⟩ := h _ (natZ_in_omega n)
    refine ⟨max l r,fun k t i e => ?_⟩
    rw [natZ_step,mem_insert_iff] at e
    rcases e with rfl|e
    · exact b _ (le_trans (Nat.le_max_right _ _) t)
    exact a _ (le_trans (Nat.le_max_left _ _) t) _ e

end Labels

end Fusion

end
end UniversalDet.Literature
