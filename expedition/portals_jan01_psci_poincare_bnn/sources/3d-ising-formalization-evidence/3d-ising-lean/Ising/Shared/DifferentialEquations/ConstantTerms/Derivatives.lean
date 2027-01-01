import Ising.Shared.DifferentialEquations.ConstantTerms.Box

/-!
# Derivations of `K[v^{±1}]⟦x⟧`

The operators used in the elimination argument for constant terms:

* `ctDop β`, the iterated partial derivative `∂_v^β = ∏_i (∂/∂v_i)^{β_i}` of a Laurent
  polynomial, defined by its coefficient formula
  `[v^m] ∂_v^β f = (∏_i (m_i + 1) ⋯ (m_i + β_i)) [v^{m + β}] f`;
* `ctDv i`, the derivation `∂/∂v_i` of `E = K[v^{±1}]⟦x⟧` (coefficientwise);
* `ctTheta y`, the Euler derivation `θ_y = x_y ∂/∂x_y` of `E`, which multiplies the coefficient
  of `x^s` by `s_y`;
* `ctOp y b β = θ_y^b ∘ ∂_v^β`, with its coefficient formula `ctCoeff_ctOp`.
-/

noncomputable section

namespace Ising3D

section weight

variable {ι : Type*}

/-- The integer `(z + 1)(z + 2) ⋯ (z + k)`: the factor picked up by the coefficient of `v^z` when
differentiating `k` times. -/
def ctWeightOne (k : ℕ) (z : ℤ) : ℤ := ∏ j ∈ Finset.range k, (z + 1 + j)

/-- The weight of a sum of two orders of differentiation. -/
theorem ctWeightOne_add (k l : ℕ) (z : ℤ) :
    ctWeightOne (k + l) z = ctWeightOne l z * ctWeightOne k (z + l) := by
  rw [ctWeightOne, add_comm k l, Finset.prod_range_add, ctWeightOne, ctWeightOne]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The exponent vector `β`, as an integer vector. -/
def ctShift (β : ι → ℕ) : ι → ℤ := fun i ↦ (β i : ℤ)

/-- `ctShift` is additive. -/
theorem ctShift_add (β β' : ι → ℕ) : ctShift (β + β') = ctShift β + ctShift β' := by
  funext i
  simp [ctShift]

variable [Fintype ι]

/-- The integer `∏_i (m_i + 1) ⋯ (m_i + β_i)`. -/
def ctWeight (β : ι → ℕ) (m : ι → ℤ) : ℤ := ∏ i, ctWeightOne (β i) (m i)

/-- The weight of a sum of two multi-orders of differentiation. -/
theorem ctWeight_add (β β' : ι → ℕ) (m : ι → ℤ) :
    ctWeight (β + β') m = ctWeight β' m * ctWeight β (m + ctShift β') := by
  simp only [ctWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, ctShift]
  exact ctWeightOne_add _ _ _

/-- The weight vanishes at `m = -1 - β₀` unless `β ≤ β₀`. -/
theorem ctWeight_eq_zero {β β₀ : ι → ℕ} {i : ι} (hi : β₀ i < β i) :
    ctWeight β (fun i ↦ -1 - (β₀ i : ℤ)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
  change -1 - (β₀ i : ℤ) + 1 + ((β₀ i : ℕ) : ℤ) = 0
  ring

/-- The weight at `m = -1 - β₀` of `β₀` itself does not vanish. -/
theorem ctWeight_self_ne_zero (β₀ : ι → ℕ) : ctWeight β₀ (fun i ↦ -1 - (β₀ i : ℤ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  change -1 - (β₀ i : ℤ) + 1 + ((j : ℕ) : ℤ) ≠ 0
  omega

end weight

section laurent

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- The iterated partial derivative `∂_v^β` of a Laurent polynomial. -/
def ctDop (β : ι → ℕ) (f : ctLaurent K ι) : ctLaurent K ι :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
    (fun m ↦ (ctWeight β m : K) * f.coeff (m + ctShift β)) (by
      classical
      refine (f.coeff.support.image fun m ↦ m - ctShift β).finite_toSet.subset fun m hm ↦ ?_
      have h1 : f.coeff (m + ctShift β) ≠ 0 := fun h0 ↦ hm (by simp [h0])
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨m + ctShift β, Finsupp.mem_support_iff.mpr h1, by simp⟩)))

/-- The coefficient formula for `∂_v^β`. -/
theorem coeff_ctDop (β : ι → ℕ) (f : ctLaurent K ι) (m : ι → ℤ) :
    (ctDop β f).coeff m = (ctWeight β m : K) * f.coeff (m + ctShift β) :=
  rfl

/-- `∂_v^β` is additive. -/
theorem ctDop_add (β : ι → ℕ) (f g : ctLaurent K ι) :
    ctDop β (f + g) = ctDop β f + ctDop β g := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  simp [coeff_ctDop, mul_add]

/-- `∂_v^β` commutes with scalars. -/
theorem ctDop_smul (β : ι → ℕ) (c : K) (f : ctLaurent K ι) :
    ctDop β (c • f) = c • ctDop β f := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  simp [coeff_ctDop, mul_left_comm]

/-- Composition of iterated partial derivatives. -/
theorem ctDop_ctDop (β β' : ι → ℕ) (f : ctLaurent K ι) :
    ctDop β' (ctDop β f) = ctDop (β + β') f := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  rw [coeff_ctDop, coeff_ctDop, coeff_ctDop, ctWeight_add, ctShift_add]
  push_cast
  rw [mul_assoc, add_assoc, add_comm (ctShift β')]

/-- `∂_v^0` is the identity. -/
theorem ctDop_zero (f : ctLaurent K ι) : ctDop 0 f = f := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
  have h0 : ctShift (0 : ι → ℕ) = 0 := by
    funext i
    simp [ctShift]
  simp [coeff_ctDop, ctWeight, ctWeightOne, h0]

/-- The partial derivative `∂/∂v_i` of a monomial. -/
theorem ctDop_single_single [DecidableEq ι] (i : ι) (m : ι → ℤ) (c : K) :
    ctDop (Pi.single i 1) (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (m - Pi.single i 1) ((m i : K) * c) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m' ↦ ?_)
  have hs : ctShift (Pi.single i 1 : ι → ℕ) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [ctShift]
    · simp [ctShift, hj]
  have hw : ctWeight (Pi.single i 1 : ι → ℕ) m' = m' i + 1 := by
    rw [ctWeight, Finset.prod_eq_single i]
    · simp [ctWeightOne]
    · intro j _ hj
      simp [ctWeightOne, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [coeff_ctDop, hs, hw, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : m = m' + Pi.single i 1
  · subst h
    simp
  · have h' : ¬ m - Pi.single i 1 = m' := fun h2 ↦ h (by rw [← h2]; simp)
    simp [h, h']

/-- The Leibniz rule for `∂/∂v_i` on Laurent polynomials. -/
theorem ctDop_single_mul [DecidableEq ι] (i : ι) (f g : ctLaurent K ι) :
    ctDop (Pi.single i 1) (f * g) =
      f * ctDop (Pi.single i 1) g + g * ctDop (Pi.single i 1) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    have : ctDop (Pi.single i 1) (0 : ctLaurent K ι) = 0 := by
      simpa using ctDop_smul (Pi.single i 1) (0 : K) (0 : ctLaurent K ι)
    simp [this]
  | add f₁ f₂ h₁ h₂ =>
    rw [add_mul, ctDop_add, h₁, h₂, ctDop_add]
    ring
  | single m c =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero =>
      have : ctDop (Pi.single i 1) (0 : ctLaurent K ι) = 0 := by
        simpa using ctDop_smul (Pi.single i 1) (0 : K) (0 : ctLaurent K ι)
      simp [this]
    | add g₁ g₂ h₁ h₂ =>
      rw [mul_add, ctDop_add, h₁, h₂, ctDop_add]
      ring
    | single m' c' =>
      rw [AddMonoidAlgebra.single_mul_single, ctDop_single_single, ctDop_single_single,
        ctDop_single_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, ← add_sub_assoc, add_comm m' (m - Pi.single i 1),
        sub_add_eq_add_sub, ← AddMonoidAlgebra.single_add]
      congr 1
      simp only [Pi.add_apply]
      push_cast
      ring

end laurent

section theta

variable {K ι σ : Type*} [CommRing K]

/-- Coefficients of a `K`-multiple in `E = K[v^{±1}]⟦x⟧`. -/
theorem ctSeries_coeff_smul (c : K) (F : ctSeries K ι σ) (s : σ →₀ ℕ) :
    MvPowerSeries.coeff s (c • F) = c • MvPowerSeries.coeff s F :=
  rfl

/-- The function underlying the Euler derivation `θ_y`: it multiplies the coefficient of `x^s`
by `s_y`. -/
def ctThetaFun (y : σ) (H : ctSeries K ι σ) : ctSeries K ι σ :=
  fun s ↦ ((s y : ℕ) : K) • MvPowerSeries.coeff s H

/-- The coefficients of `ctThetaFun y H`. -/
theorem coeff_ctThetaFun (y : σ) (H : ctSeries K ι σ) (s : σ →₀ ℕ) :
    MvPowerSeries.coeff s (ctThetaFun y H) = ((s y : ℕ) : K) • MvPowerSeries.coeff s H :=
  rfl

/-- The Euler derivation `θ_y = x_y ∂/∂x_y` of `E = K[v^{±1}]⟦x⟧`: it multiplies the coefficient
of `x^s` by `s_y`. -/
def ctTheta (y : σ) : Derivation K (ctSeries K ι σ) (ctSeries K ι σ) :=
  Derivation.mk'
    { toFun := ctThetaFun y
      map_add' := fun F G ↦ by
        refine MvPowerSeries.ext fun s ↦ ?_
        rw [map_add, coeff_ctThetaFun, coeff_ctThetaFun, coeff_ctThetaFun, map_add, smul_add]
      map_smul' := fun c F ↦ by
        refine MvPowerSeries.ext fun s ↦ ?_
        rw [RingHom.id_apply, ctSeries_coeff_smul, coeff_ctThetaFun, coeff_ctThetaFun,
          ctSeries_coeff_smul, smul_comm] }
    (fun F G ↦ by
      classical
      refine MvPowerSeries.ext fun s ↦ ?_
      change MvPowerSeries.coeff s (ctThetaFun y (F * G)) =
        MvPowerSeries.coeff s (F * ctThetaFun y G + G * ctThetaFun y F)
      rw [map_add, mul_comm G, coeff_ctThetaFun, MvPowerSeries.coeff_mul,
        MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hs : p.1 + p.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_ctThetaFun, coeff_ctThetaFun, ← hs, Finsupp.add_apply, Nat.cast_add, add_smul,
        mul_smul_comm, smul_mul_assoc, add_comm])

/-- The coefficients of `θ_y H`. -/
theorem coeff_ctTheta (y : σ) (H : ctSeries K ι σ) (s : σ →₀ ℕ) :
    MvPowerSeries.coeff s (ctTheta y H) = ((s y : ℕ) : K) • MvPowerSeries.coeff s H :=
  rfl

/-- The coefficient formula for `θ_y`. -/
theorem ctCoeff_ctTheta (y : σ) (H : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (ctTheta y H) s m = ((s y : ℕ) : K) * ctCoeff H s m := by
  rw [ctCoeff, coeff_ctTheta, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    ctCoeff]

end theta

section series

variable {K ι σ : Type*} [CommRing K] [Fintype ι]

/-- The iterated partial derivative `∂_v^β` of `E = K[v^{±1}]⟦x⟧`, applied coefficientwise. -/
def ctDopE (β : ι → ℕ) (H : ctSeries K ι σ) : ctSeries K ι σ :=
  fun s ↦ ctDop β (MvPowerSeries.coeff s H)

/-- The coefficients of `∂_v^β H`. -/
theorem coeff_ctDopE (β : ι → ℕ) (H : ctSeries K ι σ) (s : σ →₀ ℕ) :
    MvPowerSeries.coeff s (ctDopE β H) = ctDop β (MvPowerSeries.coeff s H) :=
  rfl

/-- The coefficient formula for `∂_v^β` on `E`. -/
theorem ctCoeff_ctDopE (β : ι → ℕ) (H : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (ctDopE β H) s m = (ctWeight β m : K) * ctCoeff H s (m + ctShift β) :=
  rfl

/-- The derivation `∂/∂v_i` of `E = K[v^{±1}]⟦x⟧`. -/
def ctDv [DecidableEq ι] (i : ι) : Derivation K (ctSeries K ι σ) (ctSeries K ι σ) :=
  Derivation.mk'
    { toFun := ctDopE (Pi.single i 1)
      map_add' := fun F G ↦ by
        refine MvPowerSeries.ext fun s ↦ ?_
        simp [coeff_ctDopE, ctDop_add]
      map_smul' := fun c F ↦ by
        refine MvPowerSeries.ext fun s ↦ ?_
        simp [coeff_ctDopE, ctDop_smul] }
    (fun F G ↦ by
      classical
      refine MvPowerSeries.ext fun s ↦ ?_
      change ctDop (Pi.single i 1) (MvPowerSeries.coeff s (F * G)) =
        MvPowerSeries.coeff s (F * ctDopE (Pi.single i 1) G + G * ctDopE (Pi.single i 1) F)
      rw [map_add, mul_comm G, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
        MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
      have hsum : ∀ (t : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (u : (σ →₀ ℕ) × (σ →₀ ℕ) → ctLaurent K ι),
          ctDop (Pi.single i 1) (∑ p ∈ t, u p) = ∑ p ∈ t, ctDop (Pi.single i 1) (u p) := by
        intro t u
        induction t using Finset.induction_on with
        | empty =>
          simpa using ctDop_smul (Pi.single i 1) (0 : K) (0 : ctLaurent K ι)
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ctDop_add, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ctDop_single_mul, coeff_ctDopE, coeff_ctDopE, mul_comm (MvPowerSeries.coeff p.2 G)])

/-- `ctDv i` is `∂_v^{e_i}`. -/
theorem ctDv_apply [DecidableEq ι] (i : ι) (H : ctSeries K ι σ) :
    ctDv i H = ctDopE (Pi.single i 1) H :=
  rfl

/-- The operator `θ_y^b ∘ ∂_v^β` on `E = K[v^{±1}]⟦x⟧`. -/
def ctOp (y : σ) (b : ℕ) (β : ι → ℕ) (H : ctSeries K ι σ) : ctSeries K ι σ :=
  (⇑(ctTheta (K := K) (ι := ι) y))^[b] (ctDopE β H)

/-- One more Euler derivation. -/
theorem ctOp_succ (y : σ) (b : ℕ) (β : ι → ℕ) (H : ctSeries K ι σ) :
    ctOp y (b + 1) β H = ctTheta y (ctOp y b β H) :=
  Function.iterate_succ_apply' _ _ _

/-- One more partial derivative in `v_i`. -/
theorem ctOp_zero_add_single [DecidableEq ι] (y : σ) (β : ι → ℕ) (i : ι)
    (H : ctSeries K ι σ) :
    ctOp y 0 (β + Pi.single i 1) H = ctDv i (ctOp y 0 β H) := by
  refine MvPowerSeries.ext fun s ↦ ?_
  change ctDop (β + Pi.single i 1) (MvPowerSeries.coeff s H) =
    ctDop (Pi.single i 1) (ctDop β (MvPowerSeries.coeff s H))
  rw [ctDop_ctDop]

/-- No derivative at all. -/
theorem ctOp_zero_zero (y : σ) (H : ctSeries K ι σ) : ctOp y 0 0 H = H := by
  refine MvPowerSeries.ext fun s ↦ ?_
  change ctDop 0 (MvPowerSeries.coeff s H) = _
  rw [ctDop_zero]

/-- **Coefficient formula** for `θ_y^b ∂_v^β`:
`[x^s v^m] θ_y^b ∂_v^β H = s_y^b (∏_i (m_i + 1) ⋯ (m_i + β_i)) [x^s v^{m + β}] H`. -/
theorem ctCoeff_ctOp (y : σ) (b : ℕ) (β : ι → ℕ) (H : ctSeries K ι σ) (s : σ →₀ ℕ)
    (m : ι → ℤ) :
    ctCoeff (ctOp y b β H) s m =
      ((s y : ℕ) : K) ^ b * ((ctWeight β m : K) * ctCoeff H s (m + ctShift β)) := by
  induction b with
  | zero => simp [ctOp, ctCoeff_ctDopE]
  | succ b ih => rw [ctOp_succ, ctCoeff_ctTheta, ih, pow_succ]; ring

end series

end Ising3D
