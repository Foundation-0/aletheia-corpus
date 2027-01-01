import Ising.Shared.Strips.ConstantTerms.Repr

/-!
# The half-space indicator preserves representability (closure lemma R2)

If the state `Φ` is represented by `G ∈ K[s^{±1}, w^{±1}]⟦y, u⟧`, then for an additive form
`lam` of the positions the `u`-weighted indicator `hopCT_ind lam Φ`,
`s^x u^k ↦ [lam x ≥ 1] s^x u^(k + lam x)`, is represented by

`G(s_1 w'^{lam_1}, …, s_n w'^{lam_n}, w) · (u / w') / (1 - u / w')`

with one new Laurent variable `w'` (`hopCT_repr_ind`): the monomial substitution moves `s^x` to
`s^x w'^{lam x}`, and the geometric series `Σ_{j ≥ 1} u^j w'^{-j}` brings exactly the terms with
`lam x = j ≥ 1` back to the constant term in `w'`, with weight `u^{lam x}`.

Consequences: the weighted signs `hopCT_sgn`, `hopCT_sgnList` preserve representability.
-/

noncomputable section

open Finset

namespace Ising3D

section point

variable {n : ℕ} {ι : Type*}

/-- The exponent `s^x w'^j` (no other auxiliary variable) in the lattice with the new
variable `w' = none`. -/
def hopCT_pt (x : Fin n → ℤ) (j : ℤ) : Fin n ⊕ Option ι → ℤ :=
  Sum.elim x fun o ↦ o.elim j fun _ ↦ 0

/-- `hopCT_pt x 0` is the exponent `s^x`. -/
theorem hopCT_pt_zero (x : Fin n → ℤ) : (hopCT_pt x 0 : Fin n ⊕ Option ι → ℤ) = Sum.elim x 0 := by
  funext z
  rcases z with a | o
  · rfl
  · cases o <;> rfl

/-- Dividing by `w'⁻¹` raises the exponent of `w'` by one. -/
theorem hopCT_neg_pt_add (x : Fin n → ℤ) (j : ℤ) :
    -(hopCT_pt 0 (-1) : Fin n ⊕ Option ι → ℤ) + hopCT_pt x j = hopCT_pt x (j + 1) := by
  funext z
  rcases z with a | o
  · simp [hopCT_pt]
  · cases o with
    | none =>
      simp only [hopCT_pt, Pi.add_apply, Pi.neg_apply, Sum.elim_inr, Option.elim_none]
      ring
    | some i => simp [hopCT_pt]

/-- The shear sends `s^x` to `s^x w'^{lam x}`. -/
theorem hopCT_ext_id_elim (lam : (Fin n → ℤ) →+ ℤ) (x : Fin n → ℤ) :
    hopCT_ext (id : Option ι → Option ι) lam (Sum.elim x 0) = hopCT_pt x (lam x) := by
  funext z
  rcases z with a | o
  · rfl
  · cases o <;> rfl

/-- `s^x w'^j` is in the range of the shear only for `j = lam x`. -/
theorem hopCT_pt_mem_range (lam : (Fin n → ℤ) →+ ℤ) {x : Fin n → ℤ} {j : ℤ}
    (h : (hopCT_pt x j : Fin n ⊕ Option ι → ℤ) ∈
      Set.range (hopCT_ext (id : Option ι → Option ι) lam)) : j = lam x := by
  obtain ⟨m, hm⟩ := h
  have hx : (fun a ↦ m (Sum.inl a)) = x := funext fun a ↦ congrFun hm (Sum.inl a)
  have hj := congrFun hm (Sum.inr none)
  rw [hopCT_ext_inr, hx] at hj
  exact hj.symm

end point

section ind

variable {K : Type*} [CommRing K] {n : ℕ}

/-- **Indicator closure (R2).** If `Φ` is represented, so is its `u`-weighted indicator of the
half-space `lam x ≥ 1`, with one more auxiliary Laurent variable. -/
theorem hopCT_repr_ind (lam : (Fin n → ℤ) →+ ℤ) {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)}
    (hΦ : hopCT_repr Φ) : hopCT_repr fun h ↦ hopCT_ind lam (Φ h) := by
  classical
  obtain ⟨ι, _, G, hG, hΦ⟩ := hΦ
  have hinj : Function.Injective (hopCT_ext (id : Option ι → Option ι) lam) :=
    hopCT_ext_injective lam fun i ↦ ⟨some i, rfl⟩
  obtain ⟨Sh, hShdef⟩ : ∃ Sh : ctSeries K (Fin n ⊕ Option ι) (Fin 2),
      Sh = hopCT_map (hopCT_ext (id : Option ι → Option ι) lam) G := ⟨_, rfl⟩
  have hShr : ctRational Sh := hShdef ▸ hopCT_map_rational _ hG
  have hSh : ∀ (p : Fin 2 →₀ ℕ) (x : Fin n → ℤ) (j : ℤ),
      ctCoeff Sh p (hopCT_pt x j) = if j = lam x then ctCoeff G p (Sum.elim x 0) else 0 := by
    intro p x j
    by_cases hj : j = lam x
    · simp only [hj, ↓reduceIte]
      rw [hShdef, ← hopCT_ext_id_elim, hopCT_coeff_map_of_injective hinj]
    · simp only [hj, ↓reduceIte]
      rw [hShdef]
      exact hopCT_coeff_map_of_notMem_range G p fun hmem ↦ hj (hopCT_pt_mem_range lam hmem)
  obtain ⟨mon, hmon⟩ : ∃ mon : ctLaurent K (Fin n ⊕ Option ι),
      mon = AddMonoidAlgebra.single (hopCT_pt 0 (-1)) 1 := ⟨_, rfl⟩
  obtain ⟨T, hT, hTeq⟩ := hopCT_exists_inv (MvPolynomial.X (1 : Fin 2) * MvPolynomial.C mon)
    (by simp)
  have hPr : ctRational (MvPowerSeries.X (1 : Fin 2) * MvPowerSeries.C mon :
      ctSeries K (Fin n ⊕ Option ι) (Fin 2)) := by
    have h := ctRational_of_mvPolynomial (MvPolynomial.X (1 : Fin 2) * MvPolynomial.C mon)
    rwa [MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.coe_C] at h
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.coe_C] at hTeq
  obtain ⟨G', hG'⟩ : ∃ G' : ctSeries K (Fin n ⊕ Option ι) (Fin 2),
      G' = Sh * (MvPowerSeries.X 1 * MvPowerSeries.C mon * T) := ⟨_, rfl⟩
  have hG'r : ctRational G' := hG' ▸ ctRational_mul hShr (ctRational_mul hPr hT)
  have key : G' = MvPowerSeries.X 1 * (MvPowerSeries.C mon * (Sh + G')) := by
    rw [hG']
    linear_combination (Sh * (MvPowerSeries.X 1 * MvPowerSeries.C mon)) * hTeq
  have hzero : ∀ (h : ℕ) (m : Fin n ⊕ Option ι → ℤ), ctCoeff G' (ctPair h 0) m = 0 := by
    intro h m
    refine (congrArg (fun H ↦ ctCoeff H (ctPair h 0) m) key).trans ?_
    exact hopCT_coeff_X_one_mul_zero _ h m
  have hrec : ∀ (h k : ℕ) (x : Fin n → ℤ) (j : ℤ),
      ctCoeff G' (ctPair h (k + 1)) (hopCT_pt x j) =
        ctCoeff Sh (ctPair h k) (hopCT_pt x (j + 1)) +
          ctCoeff G' (ctPair h k) (hopCT_pt x (j + 1)) := by
    intro h k x j
    refine (congrArg (fun H ↦ ctCoeff H (ctPair h (k + 1)) (hopCT_pt x j)) key).trans ?_
    show ctCoeff (MvPowerSeries.X 1 * (MvPowerSeries.C mon * (Sh + G'))) _ _ = _
    rw [hopCT_coeff_X_one_mul_succ, hmon, ctCoeff_C_single_mul, ctCoeff_add, hopCT_neg_pt_add]
  have hmain : ∀ (h k : ℕ) (x : Fin n → ℤ) (j : ℤ),
      ctCoeff G' (ctPair h k) (hopCT_pt x j) =
        if 1 ≤ lam x - j ∧ lam x - j ≤ (k : ℤ) then Φ h (x, k - (lam x - j).toNat) else 0 := by
    intro h k
    induction k with
    | zero =>
      intro x j
      have hne : ¬ (1 ≤ lam x - j ∧ lam x - j ≤ ((0 : ℕ) : ℤ)) := by omega
      simp only [hne, ↓reduceIte]
      exact hzero h _
    | succ k ih =>
      intro x j
      rw [hrec, hSh, ih, ← hΦ]
      by_cases h1 : j + 1 = lam x
      · have hne : ¬ (1 ≤ lam x - (j + 1) ∧ lam x - (j + 1) ≤ (k : ℤ)) := by omega
        have hpos : 1 ≤ lam x - j ∧ lam x - j ≤ ((k + 1 : ℕ) : ℤ) := by
          constructor <;> push_cast <;> omega
        have hk : k + 1 - (lam x - j).toNat = k := by omega
        have e1 : (j + 1 = lam x) = True := eq_true h1
        simp only [e1, hne, hpos, ↓reduceIte, and_self, add_zero, hk]
      · by_cases h2 : 1 ≤ lam x - j ∧ lam x - j ≤ ((k + 1 : ℕ) : ℤ)
        · have hpos : 1 ≤ lam x - (j + 1) ∧ lam x - (j + 1) ≤ (k : ℤ) := by
            push_cast at h2
            constructor <;> omega
          have hk : k - (lam x - (j + 1)).toNat = k + 1 - (lam x - j).toNat := by
            push_cast at h2
            omega
          have e1 : (j + 1 = lam x) = False := eq_false h1
          simp only [e1, h2, hpos, ↓reduceIte, and_self, zero_add, hk]
        · have hne : ¬ (1 ≤ lam x - (j + 1) ∧ lam x - (j + 1) ≤ (k : ℤ)) := by
            push_cast at h2
            omega
          have e1 : (j + 1 = lam x) = False := eq_false h1
          simp only [e1, h2, hne, ↓reduceIte, add_zero]
  refine ⟨Option ι, inferInstance, G', hG'r, fun h k x ↦ ?_⟩
  have h0 := hmain h k x 0
  rw [hopCT_pt_zero, sub_zero] at h0
  rw [h0, hopCT_ind_apply]
  by_cases hc : 1 ≤ lam x ∧ lam x ≤ (k : ℤ)
  · have hc' : 1 ≤ lam x ∧ (lam x).toNat ≤ k := by omega
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (1 ≤ lam x ∧ (lam x).toNat ≤ k) := by omega
    simp only [hc, hc', ↓reduceIte]

/-- The `u`-weighted sign of a half-space preserves representability. -/
theorem hopCT_repr_sgn (lam : (Fin n → ℤ) →+ ℤ) {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)}
    (hΦ : hopCT_repr Φ) : hopCT_repr fun h ↦ hopCT_sgn (⇑lam) (Φ h) := by
  refine hopCT_repr_congr (fun h ↦ ?_)
    (hopCT_repr_add hΦ (hopCT_repr_smul (-2 : K) (hopCT_repr_ind lam hΦ)))
  rw [hopCT_sgn, neg_smul, sub_eq_add_neg]

/-- The iterated `u`-weighted signs of a list of half-spaces preserve representability. -/
theorem hopCT_repr_sgnList (lams : List ((Fin n → ℤ) →+ ℤ))
    {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)} (hΦ : hopCT_repr Φ) :
    hopCT_repr fun h ↦ hopCT_sgnList
      (lams.map fun l : (Fin n → ℤ) →+ ℤ ↦ (⇑l : (Fin n → ℤ) → ℤ)) (Φ h) := by
  induction lams with
  | nil => exact hΦ
  | cons l ls ih => exact hopCT_repr_congr (fun _ ↦ rfl) (hopCT_repr_sgn l ih)

end ind

end Ising3D
