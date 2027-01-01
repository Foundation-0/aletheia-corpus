import Ising.Shared.Strips.ConstantTerms.State

/-!
# States represented by constant terms of rational elements

A state `Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)` (levels indexed by the power of `y`, see
`HopCTState.lean`) is *represented* (`hopCT_repr Φ`) if there are finitely many auxiliary
Laurent variables `w_i`, `i ∈ ι`, and a rational element `G` of `K[s^{±1}, w^{±1}]⟦y, u⟧` such
that the coefficient of `y^h u^k s^x` in the constant term `CT_w G` is `Φ h (x, k)`.

Closure properties (first part): congruence, zero, sums, scalar multiples, the point state
`s^a` (`hopCT_repr_delta`), and the resolvent of the free horizontal motion
(`hopCT_repr_res`: multiplication by `1 / (1 - y Σ_i (s_i + s_i⁻¹))`).

The exponent maps `hopCT_ext q lam` embed the exponent lattice of `(s, w)` into that of
`(s, w')` for a larger family `w'`, optionally writing the value of a linear form `lam` of the
`s`-exponent into the new variables (a shear); they serve both for the sum of two represented
states (disjoint families of auxiliary variables) and for the half-space indicator of
`HopCTInd.lean`.
-/

noncomputable section

open Finset

namespace Ising3D

section ext

variable {n : ℕ} {ι ι' : Type*}

/-- The additive map of exponent lattices `ℤ^(Fin n ⊕ ι) → ℤ^(Fin n ⊕ ι')` that keeps the
`s`-exponents, sends the exponent of `w_i` to the variables `b` with `q b = some i`, and gives
the variables `b` with `q b = none` the exponent `lam (s-exponent)`. -/
def hopCT_ext (q : ι' → Option ι) (lam : (Fin n → ℤ) →+ ℤ) :
    (Fin n ⊕ ι → ℤ) →+ (Fin n ⊕ ι' → ℤ) :=
  AddMonoidHom.mk' (fun m ↦ Sum.elim (fun a ↦ m (Sum.inl a))
    (fun b ↦ (q b).elim (lam fun a ↦ m (Sum.inl a)) fun i ↦ m (Sum.inr i))) (by
    intro m₁ m₂
    funext z
    rcases z with a | b
    · rfl
    · simp only [Sum.elim_inr, Pi.add_apply]
      cases q b with
      | none => exact map_add lam (fun a ↦ m₁ (Sum.inl a)) (fun a ↦ m₂ (Sum.inl a))
      | some i => rfl)

/-- The `s`-components of `hopCT_ext`. -/
theorem hopCT_ext_inl (q : ι' → Option ι) (lam : (Fin n → ℤ) →+ ℤ) (m : Fin n ⊕ ι → ℤ)
    (a : Fin n) : hopCT_ext q lam m (Sum.inl a) = m (Sum.inl a) :=
  rfl

/-- The auxiliary components of `hopCT_ext`. -/
theorem hopCT_ext_inr (q : ι' → Option ι) (lam : (Fin n → ℤ) →+ ℤ) (m : Fin n ⊕ ι → ℤ)
    (b : ι') : hopCT_ext q lam m (Sum.inr b) =
      (q b).elim (lam fun a ↦ m (Sum.inl a)) fun i ↦ m (Sum.inr i) :=
  rfl

/-- `hopCT_ext` is injective when every old variable is the image of a new one. -/
theorem hopCT_ext_injective {q : ι' → Option ι} (lam : (Fin n → ℤ) →+ ℤ)
    (hq : ∀ i, ∃ b, q b = some i) : Function.Injective (hopCT_ext q lam) := by
  intro m₁ m₂ h
  funext z
  rcases z with a | i
  · exact congrFun h (Sum.inl a)
  · obtain ⟨b, hb⟩ := hq i
    have h' := congrFun h (Sum.inr b)
    rw [hopCT_ext_inr, hopCT_ext_inr, hb] at h'
    exact h'

/-- Without shear, `hopCT_ext` fixes the exponents with no auxiliary variable. -/
theorem hopCT_ext_elim_zero (q : ι' → Option ι) (x : Fin n → ℤ) :
    hopCT_ext q 0 (Sum.elim x 0 : Fin n ⊕ ι → ℤ) = Sum.elim x 0 := by
  funext z
  rcases z with a | b
  · rfl
  · rw [hopCT_ext_inr]
    cases q b <;> rfl

/-- Exponents without auxiliary variable: negation and addition. -/
theorem hopCT_neg_elim_add (a x : Fin n → ℤ) :
    -(Sum.elim a 0 : Fin n ⊕ ι → ℤ) + Sum.elim x 0 = Sum.elim (x - a) 0 := by
  funext z
  rcases z with i | b
  · simp only [Pi.add_apply, Pi.neg_apply, Sum.elim_inl, Pi.sub_apply]
    ring
  · simp

/-- Exponents without auxiliary variable are determined by their `s`-part. -/
theorem hopCT_elim_inj {a x : Fin n → ℤ} :
    (Sum.elim a 0 : Fin n ⊕ ι → ℤ) = Sum.elim x 0 ↔ a = x :=
  ⟨fun h ↦ funext fun i ↦ congrFun h (Sum.inl i), fun h ↦ by rw [h]⟩

end ext

section repr

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The state `Φ` is represented by the constant term of a rational element: there are
auxiliary Laurent variables indexed by a finite type `ι` and a rational
`G ∈ K[s^{±1}, w^{±1}]⟦y, u⟧` with `Φ h (x, k) = [y^h u^k s^x w^0] G`. -/
def hopCT_repr (Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ctSeries K (Fin n ⊕ ι) (Fin 2)), ctRational G ∧
    ∀ h k x, Φ h (x, k) = ctCoeff G (ctPair h k) (Sum.elim x 0)

/-- Representability only depends on the levels. -/
theorem hopCT_repr_congr {Φ Ψ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)} (h : ∀ h, Φ h = Ψ h)
    (hΦ : hopCT_repr Φ) : hopCT_repr Ψ := by
  have e : Φ = Ψ := funext h
  rwa [← e]

/-- The zero state is represented. -/
theorem hopCT_repr_zero : hopCT_repr (fun _ ↦ 0 : ℕ → ((Fin n → ℤ) × ℕ →₀ K)) :=
  ⟨PEmpty, inferInstance, 0, ctRational_zero, fun h k x ↦ by rw [ctCoeff_zero]; rfl⟩

/-- The sum of two represented states is represented (with the disjoint union of the two
families of auxiliary variables). -/
theorem hopCT_repr_add {Φ Ψ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)} (hΦ : hopCT_repr Φ)
    (hΨ : hopCT_repr Ψ) : hopCT_repr fun h ↦ Φ h + Ψ h := by
  obtain ⟨ι₁, _, G₁, hG₁, h₁⟩ := hΦ
  obtain ⟨ι₂, _, G₂, hG₂, h₂⟩ := hΨ
  have hqL : ∀ i : ι₁, ∃ b : ι₁ ⊕ ι₂, Sum.elim some (fun _ ↦ none) b = some i :=
    fun i ↦ ⟨Sum.inl i, rfl⟩
  have hqR : ∀ i : ι₂, ∃ b : ι₁ ⊕ ι₂, Sum.elim (fun _ ↦ none) some b = some i :=
    fun i ↦ ⟨Sum.inr i, rfl⟩
  refine ⟨ι₁ ⊕ ι₂, inferInstance,
    hopCT_map (hopCT_ext (Sum.elim some fun _ ↦ none) 0) G₁ +
      hopCT_map (hopCT_ext (Sum.elim (fun _ ↦ none) some) 0) G₂,
    ctRational_add (hopCT_map_rational _ hG₁) (hopCT_map_rational _ hG₂), fun h k x ↦ ?_⟩
  have e₁ := hopCT_coeff_map_of_injective (hopCT_ext_injective 0 hqL) G₁ (ctPair h k)
    (Sum.elim x 0)
  have e₂ := hopCT_coeff_map_of_injective (hopCT_ext_injective 0 hqR) G₂ (ctPair h k)
    (Sum.elim x 0)
  rw [hopCT_ext_elim_zero] at e₁ e₂
  rw [Finsupp.add_apply, ctCoeff_add, h₁, h₂, e₁, e₂]

/-- A scalar multiple of a represented state is represented. -/
theorem hopCT_repr_smul (c : K) {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)} (hΦ : hopCT_repr Φ) :
    hopCT_repr fun h ↦ c • Φ h := by
  obtain ⟨ι, _, G, hG, h⟩ := hΦ
  exact ⟨ι, inferInstance, c • G, ctRational_smul c hG, fun h' k x ↦ by
    rw [Finsupp.smul_apply, ctCoeff_smul, h, smul_eq_mul]⟩

/-- A finite sum of represented states is represented. -/
theorem hopCT_repr_sum {α : Type*} (t : Finset α) (Φ : α → ℕ → ((Fin n → ℤ) × ℕ →₀ K))
    (h : ∀ a ∈ t, hopCT_repr (Φ a)) : hopCT_repr fun h ↦ ∑ a ∈ t, Φ a h := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hopCT_repr_zero (K := K) (n := n)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact hopCT_repr_add (h a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- The point state `s^a` (at `y^0 u^0`) is represented. -/
theorem hopCT_repr_delta (a : Fin n → ℤ) :
    hopCT_repr fun h ↦ if h = 0 then Finsupp.single (a, 0) (1 : K) else 0 := by
  classical
  refine ⟨PEmpty, inferInstance,
    MvPowerSeries.C (AddMonoidAlgebra.single (Sum.elim a 0) 1), ?_, fun h k x ↦ ?_⟩
  · have h := ctRational_of_mvPolynomial (σ := Fin 2)
      (MvPolynomial.C (AddMonoidAlgebra.single (Sum.elim a 0 : Fin n ⊕ PEmpty → ℤ) (1 : K)))
    rwa [MvPolynomial.coe_C] at h
  · rw [hopCT_coeff_C_single]
    have e0 : ctPair h k = 0 ↔ h = 0 ∧ k = 0 := by
      constructor
      · intro e
        have h0 := DFunLike.congr_fun e 0
        have h1 := DFunLike.congr_fun e 1
        simp only [hopCT_ctPair_zero, hopCT_ctPair_one, Finsupp.coe_zero, Pi.zero_apply]
          at h0 h1
        exact ⟨h0, h1⟩
      · rintro ⟨rfl, rfl⟩
        simp [ctPair]
    by_cases hh : h = 0
    · subst hh
      simp only [↓reduceIte, Finsupp.single_apply, Prod.mk.injEq, e0, true_and,
        hopCT_elim_inj]
      by_cases hk : k = 0
      · subst hk
        simp
      · have hk' : ¬ (0 = k) := fun e ↦ hk e.symm
        simp [hk, hk']
    · simp [hh, e0]

/-- **Free horizontal motion.** If `Φ` is represented, so is its resolvent `hopCT_res Φ`
(multiplication by `1 / (1 - y Σ_i (s_i + s_i⁻¹))`). -/
theorem hopCT_repr_res {Φ : ℕ → ((Fin n → ℤ) × ℕ →₀ K)} (hΦ : hopCT_repr Φ) :
    hopCT_repr (hopCT_res Φ) := by
  classical
  obtain ⟨ι, _, G, hG, hΦ⟩ := hΦ
  obtain ⟨pol, hpol⟩ : ∃ pol : ctLaurent K (Fin n ⊕ ι), pol = ∑ i : Fin n,
      (AddMonoidAlgebra.single (Sum.elim (Pi.single i 1) 0) 1 +
        AddMonoidAlgebra.single (Sum.elim (-Pi.single i 1) 0) 1) := ⟨_, rfl⟩
  obtain ⟨T, hT, hTeq⟩ := hopCT_exists_inv (MvPolynomial.X (0 : Fin 2) * MvPolynomial.C pol)
    (by simp)
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPolynomial.coe_C] at hTeq
  have key : G * T = G + MvPowerSeries.X 0 * (MvPowerSeries.C pol * (G * T)) := by
    linear_combination G * hTeq
  have hC : ∀ (H : ctSeries K (Fin n ⊕ ι) (Fin 2)) (p : Fin 2 →₀ ℕ) (x : Fin n → ℤ),
      ctCoeff (MvPowerSeries.C pol * H) p (Sum.elim x 0) = ∑ i : Fin n,
        (ctCoeff H p (Sum.elim (x - Pi.single i 1) 0) +
          ctCoeff H p (Sum.elim (x + Pi.single i 1) 0)) := by
    intro H p x
    rw [hpol, map_sum, Finset.sum_mul, ctCoeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, add_mul, ctCoeff_add, ctCoeff_C_single_mul, ctCoeff_C_single_mul,
      hopCT_neg_elim_add, hopCT_neg_elim_add, sub_neg_eq_add]
  refine ⟨ι, inferInstance, G * T, ctRational_mul hG hT, fun h ↦ ?_⟩
  induction h with
  | zero =>
    intro k x
    rw [key, ctCoeff_add, hopCT_coeff_X_zero_mul_zero, add_zero, hopCT_res_zero, hΦ]
  | succ h ih =>
    intro k x
    rw [key, ctCoeff_add, hopCT_coeff_X_zero_mul_succ, hC, hopCT_res_succ_apply, hΦ]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [ih, ih]

end repr

end Ising3D
