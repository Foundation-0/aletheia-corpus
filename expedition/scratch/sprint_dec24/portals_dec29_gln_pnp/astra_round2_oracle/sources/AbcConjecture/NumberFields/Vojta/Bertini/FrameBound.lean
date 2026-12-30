module
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

namespace AbcNumberFields.V.Bertini

theorem mem_span_of_annihilates (ext : DerivationExt) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K) (hT : IsTranscendenceBasis κ T) (hD : IsDual κ D T)
    (E : Derivation ℚ K K) (hE : Annihilates κ E) : E ∈ Submodule.span K (Set.range D) := by
  have hsum : E = ∑ j, E (T j) • D j := by
    refine sub_eq_zero.mp (ext K κ K (Fin s) T hT _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => hD.1 i x hx]
    · intro i
      simp [hD.2]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem exists_bound_of_isIntegral (root : RootBound) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} (y : ι → K) (ρ : K) (P : Prop) (h : P → IsIntegral (Algebra.adjoin κ (Set.range y)) ρ) :
    ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A)
      (hρ : ρ ∈ A) (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) → P →
      w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m) := by
  by_cases hP : P
  · obtain ⟨S, N, hS, hb⟩ := root K κ ι y ρ (h hP)
    refine ⟨S, N, hS, ?_⟩
    intro A hA hy hρ F _ φ w m hm hc hw _
    exact hb A hA hy hρ F φ w m hm hc hw
  · refine ⟨∅, 0, by simp, ?_⟩
    intro A _ _ _ F _ φ w m _ _ _ hp
    exact absurd hp hP

theorem framesBoundOf : FramesBoundOf := by
  intro ext bertini minor contraction root K _ _ κ K₀ _ _ hK₀ hκ hK ι n s der T D hT hD β _ u
  classical
  have := Fintype.ofFinite β
  obtain ⟨c, e, δ, ψ, hψ, hδ, hcon⟩ := contraction K κ K₀ hK₀ hκ ι n s der T D hT hD
  have hspan : ∀ E, Annihilates κ E → E ∈ Submodule.span K (Set.range D) :=
    fun E hE => mem_span_of_annihilates ext κ (ι ∘ T) D hT hD E hE
  obtain ⟨ξ, hξ⟩ : ∃ ξ : β → Fin c ⊕ Fin s → K, ∀ a, ξ a = ι ∘ u a ∘ e := ⟨_, fun _ => rfl⟩
  have hcon' : ∀ a, logJacobian (Sum.elim δ D) (ξ a) = ψ * ι (logJacobian der (u a)) := fun a => by
    rw [hξ]; exact hcon (u a)
  choose Sf Nf hSκ hSb using fun p : β × (Fin s → Fin c ⊕ Fin s) =>
    exists_bound_of_isIntegral root κ (fun B => logJacobian D (ξ p.1 ∘ B) / logJacobian D (ξ p.1 ∘ p.2))
      (logJacobian (Sum.elim δ D) (ξ p.1) / logJacobian D (ξ p.1 ∘ p.2)) (logJacobian D (ξ p.1 ∘ p.2) ≠ 0)
      (bertini K κ hK c s δ D hδ hspan (ξ p.1) p.2)
  refine ⟨ψ, Finset.univ.biUnion Sf,
    Finset.univ.biUnion Sf ∪ (Finset.univ.image fun a => ψ * ι (logJacobian der (u a))) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => logJacobian D (ξ p.1 ∘ p.2)) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => (logJacobian D (ξ p.1 ∘ p.2))⁻¹),
    Finset.univ.sup Nf, hψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hSκ p x hp
  · intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  intro A hG F _ φ w m hm hS a ha
  have hSA : ∀ p, ∀ x ∈ Sf p, x ∈ A := fun p x hx => hG x (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩))))
  have hS' : ∀ p, ∀ x : A, (x : K) ∈ Sf p → w (φ x) ≤ m :=
    fun p x hx => hS x (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)
  have hx : ψ * ι (logJacobian der (u a)) ∈ A := hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
  have hy : ∀ B, logJacobian D (ξ a ∘ B) ∈ A := fun B => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩)))
  have hyi : ∀ B, (logJacobian D (ξ a ∘ B))⁻¹ ∈ A := fun B => hG _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩))
  have hne : logJacobian (Sum.elim δ D) (ξ a) ≠ 0 := by
    rw [hcon']; exact mul_ne_zero hψ ((map_ne_zero ι).mpr ha)
  obtain ⟨B₁, hB₁⟩ := minor K c s δ D (ξ a) hne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun B => logJacobian D (ξ a ∘ B) ≠ 0)
    (fun B => w (φ ⟨_, hy B⟩)) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hunit : (⟨_, hy B₀⟩ : A) * ⟨_, hyi B₀⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hB₀)
  have hφy : φ ⟨_, hy B₀⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg φ hunit
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hwy : 0 < w (φ ⟨_, hy B₀⟩) := w.pos hφy
  have hr : ∀ B, logJacobian D (ξ a ∘ B) / logJacobian D (ξ a ∘ B₀) ∈ A := fun B => by
    rw [div_eq_mul_inv]; exact A.mul_mem (hy B) (hyi B₀)
  have hρ : logJacobian (Sum.elim δ D) (ξ a) / logJacobian D (ξ a ∘ B₀) ∈ A := by
    rw [div_eq_mul_inv, hcon']; exact A.mul_mem hx (hyi B₀)
  have hw : ∀ B, w (φ ⟨_, hr B⟩) ≤ 1 := by
    intro B
    by_cases hB : logJacobian D (ξ a ∘ B) = 0
    · have h0 : (⟨_, hr B⟩ : A) = 0 := Subtype.ext (by simp [hB])
      rw [h0, map_zero, map_zero]
      exact zero_le_one
    · have hmul : (⟨_, hr B⟩ : A) * ⟨_, hy B₀⟩ = ⟨_, hy B⟩ := Subtype.ext (div_mul_cancel₀ _ hB₀)
      have h1 : w (φ ⟨_, hy B⟩) ≤ w (φ ⟨_, hy B₀⟩) := hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
      rw [← hmul, map_mul, map_mul] at h1
      exact (mul_le_iff_le_one_left hwy).mp h1
  obtain ⟨hb, hb'⟩ := hSb (a, B₀) A (hSA (a, B₀)) hr hρ F φ w m hm (hS' (a, B₀)) hw hB₀
  have hxy : (⟨_, hx⟩ : A) = ⟨_, hρ⟩ * ⟨_, hy B₀⟩ := Subtype.ext (by
    show _ = logJacobian (Sum.elim δ D) (ξ a) / logJacobian D (ξ a ∘ B₀) * logJacobian D (ξ a ∘ B₀)
    rw [div_mul_cancel₀ _ hB₀, hcon'])
  have hN : ((Nf (a, B₀) : ℕ) : ℝ) ≤ (Finset.univ.sup Nf : ℕ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _))
  refine ⟨e ∘ B₀, ⟨_, hx⟩, ⟨_, hy B₀⟩, rfl, ?_, hφy, ?_, ?_⟩
  · show logJacobian D (ξ a ∘ B₀) = _
    rw [hξ]; rfl
  · rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hN (by linarith))) (w.nonneg _)
  · intro hna
    rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb' hna) (w.nonneg _)

end AbcNumberFields.V.Bertini
