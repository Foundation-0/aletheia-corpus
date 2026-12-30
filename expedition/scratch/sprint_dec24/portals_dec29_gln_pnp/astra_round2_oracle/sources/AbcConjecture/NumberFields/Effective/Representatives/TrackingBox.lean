import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.TrackingBox
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem trkBox (hT : Transfer) : TrackingBox := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP hPB E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at hPB
    obtain ⟨⟨hP1, hP2⟩, hP3⟩ := hPB
    have t := (hc P hP hP3).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have bx := AbcFoundations.HCone.dist_box (A.reduceFiltration P y) (A.reduceFiltration P y') (w P E) (w' P E)
    have tri := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (w P E ⊞₂ w' P E)
    linarith

theorem trkExistsPrime (hT : Transfer) : TrackingExistsPrime := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, hPB⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hne
    push_neg at hne
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hne P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at hPB
  obtain ⟨⟨⟨hP1, hP2⟩, hP3⟩, hP4⟩ := hPB
  obtain ⟨E, hE⟩ := hf P hP hP3
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP hP4).2.2.1
  have lip : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (AbcFoundations.Arith.lipschitz_reduceFil (A := A) P).dist_le_mul y y'
  have tr0 : 0 ≤ S.tr := Real.sqrt_nonneg _
  have tri1 := dist_triangle4 (w P E) (A.reduceFiltration P y) (A.reduceFiltration P y') (w' P E)
  have tri2 := dist_triangle4 (A.reduceFiltration P y) (w P E) (w' P E) (A.reduceFiltration P y')
  rw [dist_comm (w P E) (A.reduceFiltration P y)] at tri1
  rw [dist_comm (w' P E) (A.reduceFiltration P y')] at tri2
  rw [abs_le]
  constructor <;> linarith

theorem trkBox_of : TrackingBoxOf := fun _ _ hT => trkBox hT

theorem trkExistsPrime_of : TrackingExistsPrimeOf := fun _ _ hT => trkExistsPrime hT

end AbcNumberFields.E.Rep.RepresentativeProofs.TrackingBox
