module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Directions
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.DerivationSlope

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four

namespace SpanningDirections

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem map_evalAt (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalAt c x f) = evalAt (φ ∘ c) (φ ∘ x) f := by
  unfold evalAt
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem map_evalRoot (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalRoot c x Θ a) = evalRoot (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold evalRoot
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (map_evalAt φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem map_logSlope (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.logSlope c t ϑ z l) = 𝒮.logSlope (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [Sheet.logSlope, Sheet.slope, map_sub, map_div₀, map_mul, map_sum, map_evalRoot, Function.comp_apply]

def slopeAt (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  evalRoot c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - evalRoot c t ϑ (Polynomial.derivative f) *
    evalRoot c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / evalRoot c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem slope_eq_sum (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.slope c t ϑ z f = ∑ k, z k * slopeAt 𝒮 c t ϑ k f := by
  simp only [Sheet.slope, slopeAt, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_eq_sum (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ z l = ∑ k, z k * (slopeAt 𝒮 c t ϑ k (𝒮.A l) / evalRoot c t ϑ (𝒮.A l) -
      slopeAt 𝒮 c t ϑ k 𝒮.B / evalRoot c t ϑ 𝒮.B) := by
  simp only [Sheet.logSlope, slope_eq_sum, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem logSlope_sum {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.logSlope c t ϑ (w b) l := by
  simp only [logSlope_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem logDeriv_coord (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.coord c t ϑ l) / 𝒮.coord c t ϑ l = 𝒮.logSlope c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalRoot c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [Sheet.coord, h0])
  have hA : evalRoot c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [Sheet.coord, h0])
  have hxl := hx l
  have key : 𝒮.coord c t ϑ l * evalRoot c t ϑ 𝒮.B = evalRoot c t ϑ (𝒮.A l) := by
    simp [Sheet.coord, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [Sheet.logSlope, ← derivationSlope γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end SpanningDirections

theorem spanningDirectionsOf : SpanningDirectionsOf := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hϑ : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let ϑ' : κ := ⟨ϑ, hϑ⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have hφϑ : φ ϑ' = ϑ := rfl
  have hval : ∀ f, φ (evalRoot c' t' ϑ' f) = evalRoot c t ϑ f := fun f => by
    rw [SpanningDirections.map_evalRoot]; rfl
  have hcoord : ∀ l, φ (𝒮.coord c' t' ϑ' l) = 𝒮.coord c t ϑ l := fun l => by
    simp only [Sheet.coord, map_div₀, hval]
  obtain ⟨h1, h2, h3⟩ := hreg
  have hreg' : 𝒮.Regular c' t' ϑ' := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [hval, h1, map_zero]
    · rw [← hval, h, map_zero]
    · rw [← hcoord, h, map_zero]
  let x : σ → κ := fun i => 𝒮.coord c' t' ϑ' (.inl i)
  have hxind : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact hcoord (.inl i))
  have hxind' : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := hxind.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset hxind'.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hreg'.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (hxind.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, SpanningDirections.logSlope_sum]
  have hone : ∀ b, 𝒮.logSlope c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← hφϑ, ← SpanningDirections.map_logSlope]
    have h := SpanningDirections.logDeriv_coord 𝒮 ((D b).restrictScalars ℤ) c' t' ϑ' hreg' (.inl i)
    change (D b) (x i) / x i = 𝒮.logSlope c' t' ϑ' (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [hone, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end AbcNumberFields.Extra.Towers.Normal
