import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.AlgebraicStatements

namespace AbcNumberFields.Extra.Towers.Gate
open AbcNumberFields.TorusTowers
open Fintype (card)

namespace LegalCharts

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def fields (κ : Chart σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem fields_injective : Function.Injective (fields : Chart σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [fields, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def fieldBox (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem fields_mem_fieldBox {W : ℕ} {κ : Chart σ s s' r} (h : κ.Legal W) : fields κ ∈ fieldBox σ s s' r W := by
  simp only [fieldBox, fields, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset, Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem card_equiv_le : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_fieldBox_le (W : ℕ) : (fieldBox σ s s' r W).card ≤ chartCount (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hIcc : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card = (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hIcc, Finset.prod_const, Finset.card_univ, hN]
  simp only [fieldBox, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_equiv_le (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold chartCount
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end LegalCharts

open LegalCharts in
theorem legalCharts : LegalCharts := by
  intro σ _ _ s s' r W
  have hsub : fields '' {κ : Chart σ s s' r | κ.Legal W} ⊆ ↑(fieldBox σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact fields_mem_fieldBox hκ
  have hinj : Set.InjOn fields {κ : Chart σ s s' r | κ.Legal W} := fields_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (fields '' {κ : Chart σ s s' r | κ.Legal W}).ncard ≤ (↑(fieldBox σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (fieldBox σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ chartCount (card σ + r) s' W := card_fieldBox_le W

end AbcNumberFields.Extra.Towers.Gate
