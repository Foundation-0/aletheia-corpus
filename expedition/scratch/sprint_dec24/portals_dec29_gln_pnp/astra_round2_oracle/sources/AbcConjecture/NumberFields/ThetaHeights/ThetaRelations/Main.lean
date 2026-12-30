module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Forms
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Family

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

variable {g M : ℕ}

theorem relationsAt_of_siegelVanishingWithSlope {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : SiegelVanishingWithSlope level slope)
    (hM : 0 < M) (hdvd : relationsLevel level g ∣ M) : RelationsAt g M (levelSize slope g M) := by
  obtain ⟨hpos, h4, hvan⟩ := h g
  obtain ⟨hpos', -, hvan'⟩ := h (g + 1)
  have hdM : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hdM' : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hv : SlopeVanishing g M (max 1 (slope g M)) := (hvan M hM hdM).mono (le_max_right _ _)
  have hv' : SlopeVanishing (g + 1) M (max 1 (slope (g + 1) M)) :=
    (hvan' M hM hdM').mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h1' : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have h4M : 4 ∣ M := h4.trans hdM
  unfold levelSize
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (formRelated_thetaConstant hM hv h1 a).mono (by omega)
  · have hJ := formRelated_frameJacobian hM hv h1 f
    exact hJ.mono (by omega)
  · exact (formRelated_gradientDeterminant hM hv h1 E).mono (by omega)
  · exact (related_family hM h4M (fun a => formRelated_thetaConstant hM hv' h1' a) f c).mono (by omega)

theorem relationsWith_of_siegelVanishingWithSlope {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : SiegelVanishingWithSlope level slope) :
    RelationsWith (relationsLevel level) (relationsSize slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : levelSize slope g M ≤ relationsSize slope (g + M) := by
    unfold relationsSize
    calc levelSize slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), levelSize slope g M' :=
          Finset.single_le_sum (f := fun M' => levelSize slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), levelSize slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), levelSize slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, c3, c4⟩ := relationsAt_of_siegelVanishingWithSlope h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (c3 E).mono hle,
    fun f c => (c4 f c).mono hle⟩

end AbcNumberFields.ThetaHeights.Relations
