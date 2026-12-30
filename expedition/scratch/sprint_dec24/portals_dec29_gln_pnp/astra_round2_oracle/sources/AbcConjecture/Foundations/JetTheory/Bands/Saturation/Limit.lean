module

public import AbcConjecture.Foundations.JetTheory.Bands.Saturation.SuccessorStage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.BandSaturation
open HCone Hadamard Member

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem exists_limit (S : ∀ n, CommutingMemberStage K p n) (d : ∀ n, EDegen (S n).O.a (S (n + 1)).O.a)
    (car : ∀ n, ∀ i ≤ n, (d n).Carries ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : Obj K (FinitaryGL p)) (l : ∀ n, EDegen (S n).O.a Ω.a) (Y : ℕ → Member Ω.a),
      ∀ n, ∀ i ≤ n, (l n).Carries ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := exists_chain (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, nrm (((S n).G i).f 0) = nrm (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(car n i hn).1, EDegen.fil, degen_nrm, ih]
  have keeps : ∀ i, (l i).Keeps ((S i).G i) := fun i =>
    keeps_of_inner_eq_neg_norm_sq _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(car n i hn).1, (car n i hn).2, by rw [← norm i n hn]; exact (opp_nrm ((S n).G i).opp).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (keeps i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact carries_map _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (car n i hn).1, comm], by rw [ih.2, (car n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem Done.carries {n : ℕ} {S : CommutingMemberStage K p (n + 1)} {t : Task} (h : Done S.G n t) {Ω : Obj K (FinitaryGL p)}
    {l : EDegen S.O.a Ω.a} {Y : ℕ → Member Ω.a} (hl : ∀ i ≤ n + 1, l.Carries (S.G i) (Y i)) : Done Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => isSum_carries (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).carries S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem exists_done (O : Obj K (FinitaryGL p)) (X : Member O.a) (τ : ℕ → Task) :
    ∃ (Ω : Obj K (FinitaryGL p)) (d : EDegen O.a Ω.a) (Y : ℕ → Member Ω.a), d.Carries X (Y 0) ∧
      (∀ i j, Compat (Y i) (Y j)) ∧ ∀ n, Done Y n (τ n) := by
  choose next d car done using fun n (S : CommutingMemberStage K p n) => S.step (τ n)
  let S : ∀ n, CommutingMemberStage K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.compatible_self⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := exists_limit S (fun n => d n (S n)) fun n => car n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).carries (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).compat (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end AbcFoundations.JetTheory.BandSaturation
