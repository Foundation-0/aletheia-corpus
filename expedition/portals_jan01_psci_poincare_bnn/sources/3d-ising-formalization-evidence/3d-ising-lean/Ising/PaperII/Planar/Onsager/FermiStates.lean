import Ising.PaperII.Planar.Onsager.FermiModes

set_option autoImplicit false

/-!
# Onsager's formula: product states over the pairs of momenta (stage P2U)

`p2U_ferm_W q c = ∏_p (c_p(0) + c_p(1) A_p) |∅⟩⟨∅|`, with the pair creators
`A_p = q⁻¹ ψ†(cos θ_p ·) ψ†(sin θ_p ·)`, is multilinear in the coefficients `c_p : Fin 2 → ℂ`. The
link acts on it factor by factor (`p2U_ferm_T_W`), and so does the row weight (`p2U_ferm_D_W`): by
multilinearity it is enough to check the latter on eigenvectors of the `2 × 2` blocks, where the
sum of the bonds has the eigenvalue `Σ_p ±2`.
-/

open Finset Matrix

namespace Ising3D

noncomputable section

/-! ### Pair creators and product states -/

/-- The pair creator `A_p = q⁻¹ ψ†(cos θ_p ·) ψ†(sin θ_p ·)`. -/
def p2U_ferm_A (q : ℕ) (p : Fin q) : Matrix (Finset (Fin (2 * q))) (Finset (Fin (2 * q))) ℂ :=
  (q : ℂ)⁻¹ • (p2U_ferm_cr _ (p2U_ferm_u q (Sum.inl p)) * p2U_ferm_cr _ (p2U_ferm_u q (Sum.inr p)))

/-- The factor `c(0) + c(1) A_p` of a product state, as a linear map of `c`. -/
def p2U_ferm_G (q : ℕ) (p : Fin q) :
    (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Finset (Fin (2 * q))) (Finset (Fin (2 * q))) ℂ :=
  (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight 1 +
    (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight (p2U_ferm_A q p)

/-- The product state `∏_p (c_p(0) + c_p(1) A_p) |∅⟩⟨∅|`, multilinear in `c`. -/
def p2U_ferm_W (q : ℕ) : (Fin q → Fin 2 → ℂ) →ₘₗ[ℂ]
    Matrix (Finset (Fin (2 * q))) (Finset (Fin (2 * q))) ℂ :=
  (LinearMap.mulRight ℂ (p2U_ferm_vac (2 * q))).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ q _).compLinearMap (p2U_ferm_G q))

variable {q : ℕ}

/-- The factor `c(0) + c(1) A_p`. -/
theorem p2U_ferm_G_apply (p : Fin q) (c : Fin 2 → ℂ) :
    p2U_ferm_G q p c = c 0 • 1 + c 1 • p2U_ferm_A q p := by
  simp [p2U_ferm_G]

/-- The product state as an ordered product. -/
theorem p2U_ferm_W_apply (c : Fin q → Fin 2 → ℂ) :
    p2U_ferm_W q c =
      ((List.finRange q).map fun p ↦ p2U_ferm_G q p (c p)).prod * p2U_ferm_vac (2 * q) := by
  simp [p2U_ferm_W, List.ofFn_eq_map]

/-- The vacuum is the product state with all pairs empty. -/
theorem p2U_ferm_W_vac : p2U_ferm_W q (fun _ ↦ ![1, 0]) = p2U_ferm_vac (2 * q) := by
  rw [p2U_ferm_W_apply]
  have h : (fun p : Fin q ↦ p2U_ferm_G q p ![1, 0]) = fun _ ↦ 1 := by
    funext p
    rw [p2U_ferm_G_apply]
    simp
  rw [h]
  simp

/-- The `(∅, ∅)` entry of a product state is `∏_p c_p(0)`. -/
theorem p2U_ferm_W_entry (c : Fin q → Fin 2 → ℂ) : p2U_ferm_W q c ∅ ∅ = ∏ p, c p 0 := by
  rw [p2U_ferm_W_apply, ← List.prod_ofFn, List.ofFn_eq_map]
  generalize List.finRange q = l
  induction l with
  | nil => simp [p2U_ferm_vac]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, p2U_ferm_G_apply,
      add_mul, Matrix.add_apply, p2U_ferm_A, smul_smul, smul_mul_assoc, smul_mul_assoc, one_mul,
      mul_assoc, Matrix.smul_apply, Matrix.smul_apply, p2U_ferm_cr_row, ih]
    simp

/-! ### The link -/

/-- `c^N A_p = c² A_p c^N`. -/
theorem p2U_ferm_cPowN_A (c : ℂ) (p : Fin q) :
    cubAT_cPowN (2 * q) c * p2U_ferm_A q p =
      c ^ 2 • (p2U_ferm_A q p * cubAT_cPowN (2 * q) c) := by
  rw [p2U_ferm_A, mul_smul_comm, ← mul_assoc, p2U_ferm_cPowN_cr, smul_mul_assoc, mul_assoc,
    p2U_ferm_cPowN_cr, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_smul, mul_assoc]
  congr 1
  · ring
  · rw [mul_assoc]

/-- `c^N` acts on product states factor by factor, by `diag(1, c²)`. -/
theorem p2U_ferm_cPowN_W (t : ℂ) (c : Fin q → Fin 2 → ℂ) :
    cubAT_cPowN (2 * q) t * p2U_ferm_W q c = p2U_ferm_W q fun p ↦ ![c p 0, t ^ 2 * c p 1] := by
  rw [p2U_ferm_W_apply, p2U_ferm_W_apply, ← mul_assoc,
    p2U_ferm_list_semiconj (cubAT_cPowN (2 * q) t) (fun p ↦ p2U_ferm_G q p (c p))
      (fun p ↦ p2U_ferm_G q p ![c p 0, t ^ 2 * c p 1]), mul_assoc, p2U_ferm_cPowN_vac]
  intro p
  rw [p2U_ferm_G_apply, p2U_ferm_G_apply, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
    p2U_ferm_cPowN_A, smul_mul_assoc, smul_mul_assoc, mul_one, one_mul, smul_smul]
  simp [mul_comm]

/-- The link `p2U_T` acts on product states by `p2U_tau` on each pair. -/
theorem p2U_ferm_T_W (K₂ : ℝ) (c : Fin q → Fin 2 → ℂ) :
    p2U_T (2 * q) K₂ * p2U_ferm_W q c =
      p2U_ferm_W q fun p ↦ (p2U_tau K₂).map Complex.ofReal *ᵥ c p := by
  rw [p2U_T, p2U_ferm_cPowN_W]
  congr 1
  funext p i
  fin_cases i <;> simp [p2U_tau, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Product states are even. -/
theorem p2U_ferm_Pi_W (c : Fin q → Fin 2 → ℂ) :
    cubAT_Pi ℂ (2 * q) * p2U_ferm_W q c = p2U_ferm_W q c := by
  rw [p2U_ferm_Pi_eq, p2U_ferm_cPowN_W]
  congr 1
  funext p i
  fin_cases i <;> simp

/-! ### The quadratic forms on product states -/

/-- An annihilator of a mode of the pair `p` anticommutes with a creator of another pair. -/
theorem p2U_ferm_an_cr_ne (hq : q ≠ 0) {a b : Fin q ⊕ Fin q} (hab : a ≠ b) :
    p2U_ferm_an _ (p2U_ferm_u q a) * p2U_ferm_cr _ (p2U_ferm_u q b) +
      p2U_ferm_cr _ (p2U_ferm_u q b) * p2U_ferm_an _ (p2U_ferm_u q a) = 0 := by
  rw [p2U_ferm_an_cr, p2U_ferm_orth q hq]
  simp [hab]

/-- An annihilator and the creator of the same mode. -/
theorem p2U_ferm_an_cr_same (hq : q ≠ 0) (a : Fin q ⊕ Fin q) :
    p2U_ferm_an _ (p2U_ferm_u q a) * p2U_ferm_cr _ (p2U_ferm_u q a) +
      p2U_ferm_cr _ (p2U_ferm_u q a) * p2U_ferm_an _ (p2U_ferm_u q a) = (q : ℂ) • 1 := by
  rw [p2U_ferm_an_cr, p2U_ferm_orth q hq]
  simp

/-- Creators commute with pair creators. -/
theorem p2U_ferm_cr_A (u : Fin (2 * q) → ℂ) (p : Fin q) :
    Commute (p2U_ferm_cr _ u) (p2U_ferm_A q p) :=
  (p2U_ferm_commute_of_anticomm (p2U_ferm_cr_cr _ _) (p2U_ferm_cr_cr _ _)).smul_right _

/-- The pair creators commute. -/
theorem p2U_ferm_A_A (p r : Fin q) : Commute (p2U_ferm_A q p) (p2U_ferm_A q r) :=
  ((p2U_ferm_cr_A _ _).mul_left (p2U_ferm_cr_A _ _)).smul_left _

/-- The factors of the product states commute. -/
theorem p2U_ferm_G_G (p r : Fin q) (c e : Fin 2 → ℂ) :
    Commute (p2U_ferm_G q p c) (p2U_ferm_G q r e) := by
  rw [p2U_ferm_G_apply, p2U_ferm_G_apply]
  exact (((Commute.one_left _).smul_left _).add_left
    ((((Commute.one_right _).smul_right _).add_right
      ((p2U_ferm_A_A p r).smul_right _)).smul_left _))

/-- The quadratic form of the pair `p` commutes with the other pair creators. -/
theorem p2U_ferm_hp_A (hq : q ≠ 0) {p r : Fin q} (hpr : r ≠ p) :
    Commute (p2U_ferm_hp q p) (p2U_ferm_A q r) := by
  have h1 : Commute (p2U_ferm_an _ (p2U_ferm_u q (Sum.inl p))) (p2U_ferm_A q r) :=
    (p2U_ferm_commute_of_anticomm (p2U_ferm_an_cr_ne hq (by simp [hpr.symm]))
      (p2U_ferm_an_cr_ne hq (by simp))).smul_right _
  have h2 : Commute (p2U_ferm_an _ (p2U_ferm_u q (Sum.inr p))) (p2U_ferm_A q r) :=
    (p2U_ferm_commute_of_anticomm (p2U_ferm_an_cr_ne hq (by simp))
      (p2U_ferm_an_cr_ne hq (by simp [hpr.symm]))).smul_right _
  have h3 := p2U_ferm_cr_A (p2U_ferm_u q (Sum.inl p)) r
  have h4 := p2U_ferm_cr_A (p2U_ferm_u q (Sum.inr p)) r
  rw [p2U_ferm_hp, p2U_ferm_h]
  exact ((((h1.sub_left h3).mul_left (((h1.add_left h3).smul_left _).add_left
    ((h2.add_left h4).smul_left _))).add_left ((h2.sub_left h4).mul_left
      (((h2.add_left h4).smul_left _).sub_left
        ((h1.add_left h3).smul_left _)))).smul_left _).neg_left

/-- If `c` is an eigenvector of `2 [[-cos θ, sin θ], [sin θ, cos θ]]`, then the quadratic form of
the pair `p` has `(c(0) + c(1) A_p) |∅⟩⟨∅|` as an eigenvector with the same eigenvalue. -/
theorem p2U_ferm_hp_G (hq : q ≠ 0) (p : Fin q) (c : Fin 2 → ℂ) (mu : ℂ)
    (h0 : -2 * (Real.cos (p2U_mode q p) : ℂ) * c 0 + 2 * (Real.sin (p2U_mode q p) : ℂ) * c 1 =
      mu * c 0)
    (h1 : 2 * (Real.sin (p2U_mode q p) : ℂ) * c 0 + 2 * (Real.cos (p2U_mode q p) : ℂ) * c 1 =
      mu * c 1) :
    p2U_ferm_hp q p * (p2U_ferm_G q p c * p2U_ferm_vac (2 * q)) =
      mu • (p2U_ferm_G q p c * p2U_ferm_vac (2 * q)) := by
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have e0 := p2U_ferm_pair_vac (C := (Real.cos (p2U_mode q p) : ℂ))
    (S := (Real.sin (p2U_mode q p) : ℂ)) hqc
    (p2U_ferm_cr_self (p2U_ferm_u q (Sum.inl p))) (p2U_ferm_cr_self (p2U_ferm_u q (Sum.inr p)))
    (p2U_ferm_cr_cr _ _) (p2U_ferm_an_cr_same hq _) (p2U_ferm_an_cr_same hq _)
    (p2U_ferm_an_cr_ne hq (by simp)) (p2U_ferm_an_cr_ne hq (by simp))
    (p2U_ferm_an_vac _) (p2U_ferm_an_vac _)
  have e1 := p2U_ferm_pair_occ (C := (Real.cos (p2U_mode q p) : ℂ))
    (S := (Real.sin (p2U_mode q p) : ℂ)) hqc
    (p2U_ferm_cr_self (p2U_ferm_u q (Sum.inl p))) (p2U_ferm_cr_self (p2U_ferm_u q (Sum.inr p)))
    (p2U_ferm_cr_cr _ _) (p2U_ferm_an_cr_same hq _) (p2U_ferm_an_cr_same hq _)
    (p2U_ferm_an_cr_ne hq (by simp)) (p2U_ferm_an_cr_ne hq (by simp))
    (p2U_ferm_an_vac _) (p2U_ferm_an_vac _)
  rw [← p2U_ferm_A, ← p2U_ferm_hp] at e0 e1
  rw [p2U_ferm_G_apply, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_add, mul_smul_comm,
    mul_smul_comm, e0, e1, smul_add mu, smul_smul mu, smul_smul mu, ← h0, ← h1]
  module

/-- The sum of the quadratic forms on a product of eigenvectors. -/
theorem p2U_ferm_H_W (hq : q ≠ 0) (c : Fin q → Fin 2 → ℂ) (mu : Fin q → ℂ)
    (h0 : ∀ p, -2 * (Real.cos (p2U_mode q p) : ℂ) * c p 0 +
      2 * (Real.sin (p2U_mode q p) : ℂ) * c p 1 = mu p * c p 0)
    (h1 : ∀ p, 2 * (Real.sin (p2U_mode q p) : ℂ) * c p 0 +
      2 * (Real.cos (p2U_mode q p) : ℂ) * c p 1 = mu p * c p 1) :
    (∑ p, p2U_ferm_hp q p) * p2U_ferm_W q c = (∑ p, mu p) • p2U_ferm_W q c := by
  rw [Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [p2U_ferm_W_apply]
  refine p2U_ferm_list_eigen (fun p ↦ p2U_ferm_G q p (c p)) (fun i j ↦ p2U_ferm_G_G i j _ _) _ p
    (fun r hr ↦ ?_) _ _ (p2U_ferm_hp_G hq p (c p) (mu p) (h0 p) (h1 p)) _ (List.nodup_finRange q)
    (List.mem_finRange p)
  simp only [p2U_ferm_G_apply]
  exact ((Commute.one_right _).smul_right _).add_right ((p2U_ferm_hp_A hq hr).smul_right _)

/-! ### The row weight -/

/-- The row weight on a product of eigenvectors: `D W(c) = exp(K₁ Σ_p μ_p) W(c)`. -/
theorem p2U_ferm_D_eigen [NeZero (2 * q)] (K₁ : ℝ) (c : Fin q → Fin 2 → ℂ) (mu : Fin q → ℂ)
    (h0 : ∀ p, -2 * (Real.cos (p2U_mode q p) : ℂ) * c p 0 +
      2 * (Real.sin (p2U_mode q p) : ℂ) * c p 1 = mu p * c p 0)
    (h1 : ∀ p, 2 * (Real.sin (p2U_mode q p) : ℂ) * c p 0 +
      2 * (Real.cos (p2U_mode q p) : ℂ) * c p 1 = mu p * c p 1) :
    p2U_D (2 * q) K₁ * p2U_ferm_W q c = Complex.exp (K₁ * ∑ p, mu p) • p2U_ferm_W q c := by
  have hq : q ≠ 0 := fun h ↦ NeZero.ne (2 * q) (by rw [h, mul_zero])
  have hX : ∀ i j : Fin (2 * q), Commute (p2U_J (2 * q) i) (p2U_J (2 * q) j) := fun i j ↦
    ((cubAT_d_X_commute _ _).mul_right (cubAT_d_X_commute _ _)).mul_left
      ((cubAT_d_X_commute _ _).mul_right (cubAT_d_X_commute _ _))
  have hsq : ∀ i : Fin (2 * q), p2U_J (2 * q) i * p2U_J (2 * q) i = 1 := fun i ↦ by
    rw [p2U_J, mul_assoc, ← mul_assoc (cubAT_X ℂ _ (i + 1)), (cubAT_d_X_commute _ _).eq, mul_assoc,
      cubAT_d_X_mul_self, mul_one, cubAT_d_X_mul_self]
  have h := p2U_ferm_prod_eigen (K₁ : ℂ) ((List.finRange (2 * q)).map (p2U_J (2 * q)))
    (by
      intro a ha b hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact hX i j)
    (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact hsq i) (∑ p, mu p) (p2U_ferm_W q c)
    (by rw [p2U_ferm_sum_J q _ (p2U_ferm_Pi_W c), p2U_ferm_H_W hq c mu h0 h1])
  rw [List.map_map] at h
  rw [← h, p2U_D]
  simp only [Complex.ofReal_cosh, Complex.ofReal_sinh]
  rfl

/-- The eigenvectors `(cos(θ/2), -sin(θ/2))` and `(-sin(θ/2), -cos(θ/2))` of
`[[-cos θ, sin θ], [sin θ, cos θ]]`, as the columns of a reflection. -/
def p2U_ferm_R (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ); -(Real.sin (θ / 2) : ℂ),
    -(Real.cos (θ / 2) : ℂ)]

/-- The basis of eigenvectors. -/
def p2U_ferm_basis (θ : ℝ) : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).map (LinearEquiv.ofInvolutive (p2U_ferm_R θ).mulVecLin (by
    intro v
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have h : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have h2 : p2U_ferm_R θ * p2U_ferm_R θ = 1 := by
      rw [p2U_ferm_R, Matrix.mul_fin_two, Matrix.one_fin_two]
      congr 1
      refine congrArg₂ _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)) (congrArg₂ _ (congrArg₂ _ ?_
        (congrArg₂ _ ?_ rfl)) rfl)
      · linear_combination h
      · ring
      · ring
      · linear_combination h
    rw [h2, Matrix.one_mulVec]))

/-- The basis vectors are the columns of `p2U_ferm_R`. -/
theorem p2U_ferm_basis_apply (θ : ℝ) (i j : Fin 2) :
    p2U_ferm_basis θ i j = p2U_ferm_R θ j i := by
  rw [p2U_ferm_basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((p2U_ferm_R θ).mulVecLin (Pi.single i 1)) j = _
  simp

/-- The eigenvalue of `2 [[-cos θ, sin θ], [sin θ, cos θ]]` on the two basis vectors. -/
def p2U_ferm_mu (i : Fin 2) : ℂ := ![-2, 2] i

/-- The first component of the eigenvector equation. -/
theorem p2U_ferm_basis_eig0 (θ : ℝ) (i : Fin 2) :
    -2 * (Real.cos θ : ℂ) * p2U_ferm_basis θ i 0 + 2 * (Real.sin θ : ℂ) * p2U_ferm_basis θ i 1 =
      p2U_ferm_mu i * p2U_ferm_basis θ i 0 := by
  have hc : (Real.cos θ : ℂ) = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    exact_mod_cast h
  have hs : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    exact_mod_cast h
  have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [p2U_ferm_basis_apply, p2U_ferm_basis_apply, hc, hs]
  fin_cases i
  · simp [p2U_ferm_R, p2U_ferm_mu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (-4 * (Real.cos (θ / 2) : ℂ)) * h1
  · simp [p2U_ferm_R, p2U_ferm_mu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring

/-- The second component of the eigenvector equation. -/
theorem p2U_ferm_basis_eig1 (θ : ℝ) (i : Fin 2) :
    2 * (Real.sin θ : ℂ) * p2U_ferm_basis θ i 0 + 2 * (Real.cos θ : ℂ) * p2U_ferm_basis θ i 1 =
      p2U_ferm_mu i * p2U_ferm_basis θ i 1 := by
  have hc : (Real.cos θ : ℂ) = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    exact_mod_cast h
  have hs : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    exact_mod_cast h
  have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [p2U_ferm_basis_apply, p2U_ferm_basis_apply, hc, hs]
  fin_cases i
  · simp [p2U_ferm_R, p2U_ferm_mu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · simp [p2U_ferm_R, p2U_ferm_mu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (-4 * (Real.cos (θ / 2) : ℂ)) * h1

/-- `p2U_d K₁ θ` has the basis vectors as eigenvectors, with the eigenvalues `exp(∓2K₁)`. -/
theorem p2U_ferm_d_basis (K₁ θ : ℝ) (i : Fin 2) :
    (p2U_d K₁ θ).map Complex.ofReal *ᵥ p2U_ferm_basis θ i =
      Complex.exp (K₁ * p2U_ferm_mu i) • p2U_ferm_basis θ i := by
  have h0 := p2U_ferm_basis_eig0 θ i
  have h1 := p2U_ferm_basis_eig1 θ i
  have he : Complex.exp (K₁ * p2U_ferm_mu i) =
      (Real.cosh (2 * K₁) : ℂ) + (Real.sinh (2 * K₁) : ℂ) * (p2U_ferm_mu i / 2) := by
    push_cast
    fin_cases i
    · change Complex.exp (K₁ * p2U_ferm_mu 0) = _ + _ * (p2U_ferm_mu 0 / 2)
      have h : p2U_ferm_mu 0 = -2 := rfl
      rw [h, show (K₁ : ℂ) * -2 = -(2 * K₁) by ring, ← Complex.cosh_sub_sinh]
      ring
    · change Complex.exp (K₁ * p2U_ferm_mu 1) = _ + _ * (p2U_ferm_mu 1 / 2)
      have h : p2U_ferm_mu 1 = 2 := rfl
      rw [h, show (K₁ : ℂ) * 2 = 2 * K₁ by ring, ← Complex.cosh_add_sinh]
      ring
  rw [he]
  funext j
  fin_cases j
  · simp [p2U_d, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin, -Complex.ofReal_sinh, -Complex.ofReal_cosh]
    linear_combination (Real.sinh (2 * K₁) : ℂ) / 2 * h0
  · simp [p2U_d, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin, -Complex.ofReal_sinh, -Complex.ofReal_cosh]
    linear_combination (Real.sinh (2 * K₁) : ℂ) / 2 * h1

/-- **The row weight on product states**: `D` acts by `p2U_d K₁ θ_p` on each pair. -/
theorem p2U_ferm_D_W [NeZero (2 * q)] (K₁ : ℝ) (c : Fin q → Fin 2 → ℂ) :
    p2U_D (2 * q) K₁ * p2U_ferm_W q c =
      p2U_ferm_W q fun p ↦ (p2U_d K₁ (p2U_mode q p)).map Complex.ofReal *ᵥ c p := by
  have key : (LinearMap.mulLeft ℂ (p2U_D (2 * q) K₁)).compMultilinearMap (p2U_ferm_W q) =
      (p2U_ferm_W q).compLinearMap fun p ↦
        ((p2U_d K₁ (p2U_mode q p)).map Complex.ofReal).mulVecLin := by
    refine Module.Basis.ext_multilinear (fun p ↦ p2U_ferm_basis (p2U_mode q p)) fun s ↦ ?_
    rw [LinearMap.compMultilinearMap_apply, LinearMap.mulLeft_apply,
      MultilinearMap.compLinearMap_apply,
      p2U_ferm_D_eigen K₁ _ (fun p ↦ p2U_ferm_mu (s p)) (fun p ↦ p2U_ferm_basis_eig0 _ _)
        (fun p ↦ p2U_ferm_basis_eig1 _ _)]
    simp only [Matrix.mulVecLin_apply, p2U_ferm_d_basis]
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [← Complex.exp_sum, Finset.mul_sum]
  exact congrArg (fun f ↦ f c) key

end

end Ising3D
