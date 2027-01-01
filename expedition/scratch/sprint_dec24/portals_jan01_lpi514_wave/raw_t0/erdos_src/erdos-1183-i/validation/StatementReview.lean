import Erdos1183.Universal

/-!
Check the mathematical type independently of the local definition of f.
Reference: google-deepmind/formal-conjectures,
FormalConjectures/ErdosProblems/1183.lean, blob
e87493b9ed36f3a3714b05d06126318ce05ddc1a.
The proposed answer is replaced here by the explicit function n ↦ n.
-/
open Filter Asymptotics

namespace StatementReview

noncomputable def original (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ c : Finset (Fin n) → Bool,
    ∃ L : Finset (Finset (Fin n)), m ≤ L.card ∧
      (∃ b : Bool, ∀ A ∈ L, c A = b) ∧ IsSublattice (L : Set (Finset (Fin n)))}

theorem same_function : original = Erdos1183.f := rfl

theorem same_answer :
    Erdos1183.erdos_1183.parts.i.answer = (fun n : ℕ => (n : ℝ)) := rfl

theorem direct : (fun n : ℕ => (original n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  Erdos1183.erdos_1183.parts.i

theorem literal :
    (fun n : ℕ => (↑(sSup {m : ℕ | ∀ c : Finset (Fin n) → Bool,
      ∃ L : Finset (Finset (Fin n)), m ≤ L.card ∧
        (∃ b : Bool, ∀ A ∈ L, c A = b) ∧
        ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L}) : ℝ))
    =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  Erdos1183.explicit_order

#check Erdos1183.erdos_1183.parts.i
#check Erdos1183.one_rank_colouring
#print Erdos1183.erdos_1183.parts.i.answer
#print axioms direct
#print axioms literal
#print axioms Erdos1183.World.Trial.extra
#print axioms Erdos1183.World.Trial.far
#print axioms Erdos1183.World.Trial.full_checks
#print axioms Erdos1183.World.Trial.short_checks
#print axioms Erdos1183.World.Trial.grid
#print axioms Erdos1183.World.Trial.tests
#print axioms Erdos1183.World.row_ready
#print axioms Erdos1183.World.all_trials
#print axioms Erdos1183.World.ready_for_trials
#print axioms Erdos1183.linear_words
#print axioms Erdos1183.linear_upper
#print axioms Erdos1183.double_f
#print axioms Erdos1183.erdos_1183.parts.i
#print axioms Erdos1183.explicit_order
#print axioms Erdos1183.Explicit.agrees
#print axioms Erdos1183.Explicit.zero
#print axioms Erdos1183.World.certified_words_of_price
#print axioms Erdos1183.Tree.balanced_origin
#print axioms Erdos1183.Tree.Certified.prefix
#print axioms Erdos1183.uniform_prefixes
#print axioms Erdos1183.Tree.one_word
#print axioms Erdos1183.universal_words
#print axioms Erdos1183.one_rank_colouring
end StatementReview

