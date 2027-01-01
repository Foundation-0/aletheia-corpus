import Cutoffs.Finite

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem finite_arithmetic (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (h : Two X)
    (c : ImageOf D X (sequences D X)) (k : Cutoff D X δ.toZFSet)
    (n : ℕ) (chain : FiniteNext D δ n β) :
    CardinalIn D β ∧ Ordinal.omega0 < β ∧ UncountableCofinality D β.toZFSet ∧
      NoSmallWords D β.toZFSet ∧
      ∀ ν : Ord, Next D β ν → ¬ ImageOf D (sequences D β.toZFSet) ν.toZFSet := by
  induction n generalizing β with
  | zero =>
    rw [FiniteNext] at chain
    subst β
    have card := k.initial m hx
    have big := k.big m hx h c
    have co := cutoff_cof m dc hx h c k
    have small := cutoff_small m dc hx c k
    exact ⟨card,big,co,small,fun _ => no_next_image m card.1 big.le co small⟩
  | succ n ih =>
    obtain ⟨κ,t,j⟩ := chain
    obtain ⟨a,b,_,_,no⟩ := ih t
    have big := b.trans (j.above m a.1)
    have co := next_cof m dc a.1 b.le j
    have small := successor_small m a.1 j (no _ j)
    exact ⟨j.initial m a.1,big,co,small,fun _ => no_next_image m j.mem big.le co small⟩

theorem finite_cutoff (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (h : Two X) (c : ImageOf D X (sequences D X))
    (k : Cutoff D X δ.toZFSet) (n : ℕ) (chain : FiniteNext D δ n β)
    (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ := by
  obtain ⟨card,big,_,_,no⟩ := finite_arithmetic m dc hx h c k n chain
  obtain ⟨ν,a⟩ := next_exists m card.1
  have u := quasi_ultra m dc ta card.1
  exact exclude m dc ta card.1 a (fun t => no ν a (nextcount m card big a u t)) ct lt

theorem finite_theta (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (k : Theta D δ.toZFSet) (n : ℕ) (chain : FiniteNext D δ n β)
    (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ :=
  finite_cutoff m dc ta (sequences_in m (two_mem m))
    (two_words m (two_mem m) (ordinal_two le_rfl)) (arrays m (two_mem m))
    (binary_cutoff m k) n chain ct lt

theorem theta_ordinal (m : ModelsZF D) : ∃! δ : Ord, Theta D δ.toZFSet :=
  cutoff_ord m (cantor_mem m)

theorem finite_index (m : ModelsZF D) (hd : δ.toZFSet ∈ D) (t : i ∈ omegaZ) :
    ∃! β : Ord, SuccessorGraph D δ i β := by
  obtain ⟨n,rfl⟩ := omegaZ_cases t
  obtain ⟨β,b,k⟩ := finite_exists m hd n
  exact ⟨β,(successor_graph m hd n).mp b,fun _ e => k _ ((successor_graph m hd n).mpr e)⟩

theorem at_finite_ordinal (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (h : Two X) (c : ImageOf D X (sequences D X))
    (k : Cutoff D X δ.toZFSet) (chain : SuccessorGraph D δ i β)
    (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ := by
  obtain ⟨n,rfl⟩ := omegaZ_cases chain.1
  exact finite_cutoff m dc ta hx h c k n ((successor_graph m k.1 n).mpr chain) ct lt

theorem theta_at_finite_ordinal (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (k : Theta D δ.toZFSet) (chain : SuccessorGraph D δ i β)
    (ct : CardinalIn D τ) (lt : β < τ) : Excluded D β τ := by
  obtain ⟨n,rfl⟩ := omegaZ_cases chain.1
  exact finite_theta m dc ta k n ((successor_graph m k.1 n).mpr chain) ct lt

end
end UniversalDet.Cutoffs
