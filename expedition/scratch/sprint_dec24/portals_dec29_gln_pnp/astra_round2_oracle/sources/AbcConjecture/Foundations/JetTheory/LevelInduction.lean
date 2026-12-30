module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting
public import AbcConjecture.Foundations.JetTheory.MeetLift

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {η l : ℝ}

def IsStep (D : Digits W) (η l : ℝ) {j : ℕ} (G : UniformVariablePoint W j) (G' q : UniformVariablePoint W (j + 1)) : Prop :=
  ∃ O : InvMember D η l G, O.Lift 1 (windowIndicator η l) G' ∧ O.Lift (WindowUpperEndNNReal η l) (psi η l) q ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Unif L →
    dist (meet W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
theorem exists_step (h : Par p η l) {j : ℕ} {G : UniformVariablePoint W j} (hG : Good D η l j G) :
    ∃ G' q, Good D η l (j + 1) G' ∧ IsStep D η l G G' q := by
  obtain ⟨O⟩ := exists_invMember h hG
  have hf : O.Lift l.toNNReal (Set.univ.indicator fun _ => l.toNNReal) fun E => l.toNNReal • fOf G E := by
    have := (O.lift_f h hG).smul h hG l.toNNReal
    convert this using 1
    · simp
    · funext μ; simp
  obtain ⟨q, hq, -⟩ := O.exists_cut_lift h hG MeasurableSet.univ (Set.subset_univ _) hf
  obtain ⟨G', hG', hρ⟩ := O.exists_next h hG hq
  exact ⟨G', q, hG'.good h hG, O, hG', hq, hρ⟩

structure Levels (D : Digits W) (η l : ℝ) where
  G : ∀ j, UniformVariablePoint W j
  q : ∀ j, UniformVariablePoint W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, Good D η l j (G j)
  step : ∀ j, IsStep D η l (G j) (G (j + 1)) (q j)

theorem exists_levels (h : Par p η l) : Nonempty (Levels D η l) := by
  choose nx q hg hs using fun (j : ℕ) (G : {G : UniformVariablePoint W j // Good D η l j G}) => exists_step h G.2
  let S : ∀ j, {G : UniformVariablePoint W j // Good D η l j G} := fun j =>
    Nat.rec ⟨fun _ => 0, good_zero h⟩ (fun j G => ⟨nx j G, hg j G⟩) j
  exact ⟨⟨fun j => (S j).1, fun j => q j (S j), rfl, fun j => (S j).2, fun j => hs j (S j)⟩⟩

end AbcFoundations.JetTheory
