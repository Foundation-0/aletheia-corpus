import Ising.PaperII.Arithmetic.TraceFormula.Definitions

set_option autoImplicit false

/-!
# Stage P2A: the setting of §3.1 and the Picard–Vessiot extension

The statements of §3.1 of Paper II up to "These properties make `L_G/E_G^*` a Picard–Vessiot
extension" (tex 61–143), for an arbitrary field `k` in place of `k₀ = ℚ(ζ₇)(t, y)`, an arbitrary
vertex type `Λ` and an arbitrary order `q` in place of `7`:

* the Euler derivations (eq:kummer-euler), their eigenvectors `z^r`, the chain rule
  `δ_v = q u_v ∂/∂u_v` on `E_G^* = k(u_v)`, `u_v = z_v^q`, and the stability of `E_G^*`;
* the algebraic independence of the `z_v` and of the `u_v`;
* the integrability of the system (eq:vertex-system), the fundamental matrix
  (eq:kummer-matrix), the generation of `L_G` by its entries;
* the constants of `L_G` are exactly `k` (characteristic zero);
* `L_G/E_G^*` is a Picard–Vessiot extension for (eq:vertex-system).
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

variable (k : Type*) [Field k] {Λ : Type*}

/-! ### The Euler derivations (eq:kummer-euler) -/

/-- (eq:kummer-euler) `δ_v z_w = 1_{v = w} z_w`. -/
theorem p2A_delta_z [DecidableEq Λ] (v w : Λ) :
    p2A_delta k v (p2A_z k w) = if v = w then p2A_z k w else 0 :=
  p2A_deltaK_z k v w

/-- (eq:kummer-euler) `δ_v = z_v ∂/∂z_v` on `L_G`: the value on a polynomial `p` in the `z_w`
is `z_v ∂p/∂z_v`. -/
theorem p2A_delta_poly (v : Λ) (p : MvPolynomial Λ k) :
    p2A_delta k v (algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p) =
      p2A_z k v * algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.pderiv v p) :=
  p2A_deltaK_algebraMap k v p

/-- The elements of `k` are constants: `δ_v c = 0` (tex 135: "`t` and `y` are constants"). -/
theorem p2A_delta_algebraMap (v : Λ) (c : k) :
    p2A_delta k v (algebraMap k (p2A_L k Λ) c) = 0 := by
  rw [p2A_delta_apply]
  exact (p2A_deltaK k v).map_algebraMap c

/-- `δ_v (z_w^r) = 1_{v = w} r z_w^r` for `r ∈ ℤ`, for the `k`-derivation. -/
theorem p2A_deltaK_z_zpow [DecidableEq Λ] (v w : Λ) (r : ℤ) :
    p2A_deltaK k v (p2A_z k w ^ r) =
      if v = w then (r : p2A_L k Λ) * p2A_z k w ^ r else 0 := by
  rw [Derivation.leibniz_zpow, p2A_deltaK_z]
  by_cases h : v = w
  · simp only [h, ↓reduceIte, smul_eq_mul, zsmul_eq_mul]
    have h1 : p2A_z k w ^ (r - 1) * p2A_z k w = p2A_z k w ^ r := by
      rw [← zpow_add_one₀ (p2A_z_ne_zero k w), sub_add_cancel]
    rw [h1]
  · simp [h]

/-- `δ_v` on a finite product of powers of the `z_w`. -/
theorem p2A_deltaK_prod_zpow [DecidableEq Λ] (v : Λ) (r : Λ → ℤ) (s : Finset Λ) :
    p2A_deltaK k v (∏ w ∈ s, p2A_z k w ^ r w) =
      (if v ∈ s then (r v : p2A_L k Λ) else 0) * ∏ w ∈ s, p2A_z k w ^ r w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, p2A_deltaK_z_zpow, smul_eq_mul,
      smul_eq_mul]
    by_cases h1 : v = a
    · subst h1
      simp only [ha, ↓reduceIte, Finset.mem_insert, true_or, zero_mul, mul_zero, zero_add]
      ring
    · have h2 : (v ∈ insert a s) ↔ v ∈ s := by simp [h1]
      simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
      ring

/-- (tex 61) The Euler operator `z_v ∂/∂z_v` has eigenvalue `r` on `z_v^r`, `r ∈ ℤ`. -/
theorem p2A_delta_z_zpow (v : Λ) (r : ℤ) :
    p2A_delta k v (p2A_z k v ^ r) = (r : p2A_L k Λ) * p2A_z k v ^ r := by
  classical
  rw [p2A_delta_apply, p2A_deltaK_z_zpow]
  simp

/-- (tex 310) `δ_v z^r = r_v z^r` for every Laurent monomial `z^r`, `r ∈ ℤ^Λ`. -/
theorem p2A_delta_zmon [Fintype Λ] (v : Λ) (r : Λ → ℤ) :
    p2A_delta k v (p2A_zmon k r) = (r v : p2A_L k Λ) * p2A_zmon k r := by
  classical
  rw [p2A_delta_apply, p2A_zmon, p2A_deltaK_prod_zpow]
  simp

/-- The derivations `δ_v` commute (tex 121: "they act on independent variables"). -/
theorem p2A_delta_comm (v w : Λ) (x : p2A_L k Λ) :
    p2A_delta k v (p2A_delta k w x) = p2A_delta k w (p2A_delta k v x) :=
  p2A_deltaK_comm k v w x

/-! ### The fields (eq:kummer-fields) -/

/-- The evaluation of a polynomial at the generators `z_v` is its image in `L_G`. -/
theorem p2A_aeval_z (p : MvPolynomial Λ k) :
    MvPolynomial.aeval (p2A_z k) p = algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p := by
  have h : MvPolynomial.aeval (p2A_z k (Λ := Λ)) =
      IsScalarTower.toAlgHom k (MvPolynomial Λ k) (p2A_L k Λ) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [p2A_z]
  rw [h]
  rfl

/-- The generators `z_v` of `L_G` are algebraically independent over `k`. -/
theorem p2A_z_algebraicIndependent : AlgebraicIndependent k (p2A_z k (Λ := Λ)) := by
  have h := (MvPolynomial.algebraicIndependent_X Λ k).map'
    (f := IsScalarTower.toAlgHom k (MvPolynomial Λ k) (p2A_L k Λ))
    (IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ))
  exact h

/-- (eq:kummer-fields) `L_G = k(z_v : v ∈ Λ)`: the `z_v` generate `L_G` over `k`. -/
theorem p2A_adjoin_z : IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial Λ k) x
  rw [IntermediateField.mem_adjoin_range_iff]
  exact ⟨a, b, by rw [p2A_aeval_z, p2A_aeval_z]⟩

/-- (tex 103–107) The powers `u_v = z_v^q`, `q ≥ 1`, of the independent `z_v` are algebraically
independent over `k` ("distinct monomials in the `u_v` give distinct monomials in the `z_v`", stated
in `p2Y_monomials_injective`). -/
theorem p2A_u_algebraicIndependent (q : ℕ) (hq : q ≠ 0) :
    AlgebraicIndependent k (fun v : Λ => p2A_z k v ^ q) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have h : (MvPolynomial.aeval fun v : Λ => p2A_z k v ^ q : MvPolynomial Λ k →ₐ[k] p2A_L k Λ) =
      (IsScalarTower.toAlgHom k (MvPolynomial Λ k) (p2A_L k Λ)).comp (MvPolynomial.expand q) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [p2A_z]
  rw [h]
  exact (IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ)).comp
    (MvPolynomial.expand_injective (Nat.pos_of_ne_zero hq))

/-- (eq:kummer-fields) `u_v = z_v^q` lies in `E_G^*`. -/
theorem p2A_u_mem_Estar (q : ℕ) (v : Λ) : p2A_z k v ^ q ∈ p2A_Estar k Λ q :=
  IntermediateField.subset_adjoin k _ ⟨v, rfl⟩

/-- (eq:kummer-fields) `E_G^* = k(u_v : v ∈ Λ)`: its elements are the quotients of polynomials
in the `u_v = z_v^q` with coefficients in `k`. -/
theorem p2A_mem_Estar_iff (q : ℕ) (x : p2A_L k Λ) :
    x ∈ p2A_Estar k Λ q ↔ ∃ P Q : MvPolynomial Λ k,
      x = MvPolynomial.aeval (fun v : Λ => p2A_z k v ^ q) P /
        MvPolynomial.aeval (fun v : Λ => p2A_z k v ^ q) Q :=
  IntermediateField.mem_adjoin_range_iff k _ x

/-- `δ_v u_w = 1_{v = w} q u_w` for `u_w = z_w^q`. -/
theorem p2A_deltaK_u [DecidableEq Λ] (q : ℕ) (v w : Λ) :
    p2A_deltaK k v (p2A_z k w ^ q) =
      if v = w then (q : p2A_L k Λ) * p2A_z k w ^ q else 0 := by
  have h := p2A_deltaK_z_zpow k v w (q : ℤ)
  simpa using h

/-- (tex 64) The chain rule `z_v ∂/∂z_v = q u_v ∂/∂u_v` on functions of the `u_w = z_w^q`:
`δ_v P(u) = q u_v (∂P/∂u_v)(u)` for a polynomial `P`. -/
theorem p2A_delta_aeval_u (q : ℕ) (v : Λ) (P : MvPolynomial Λ k) :
    p2A_delta k v (MvPolynomial.aeval (fun w : Λ => p2A_z k w ^ q) P) =
      (q : p2A_L k Λ) * p2A_z k v ^ q *
        MvPolynomial.aeval (fun w : Λ => p2A_z k w ^ q) (MvPolynomial.pderiv v P) := by
  classical
  rw [p2A_delta_apply]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C, map_zero,
      mul_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add, mul_add]
  | mul_X P w hP =>
    rw [map_mul, Derivation.leibniz, hP, MvPolynomial.aeval_X, p2A_deltaK_u, smul_eq_mul,
      smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X]
    by_cases h : v = w
    · subst h
      simp only [↓reduceIte, Pi.single_eq_same, map_one, mul_one]
      ring
    · simp only [h, ↓reduceIte, mul_zero, zero_add, Pi.single_eq_of_ne (Ne.symm h), map_zero,
        add_zero]
      ring

/-- (eq:vertex-system) `δ_v = q u_v ∂/∂u_v` maps `E_G^* = k(u_w)` into itself. -/
theorem p2A_Estar_stable (q : ℕ) (v : Λ) (x : p2A_L k Λ) (hx : x ∈ p2A_Estar k Λ q) :
    p2A_delta k v x ∈ p2A_Estar k Λ q := by
  classical
  rw [p2A_delta_apply]
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    simp only [p2A_deltaK_u]
    by_cases h : v = w
    · simp only [h, ↓reduceIte]
      exact mul_mem (natCast_mem _ q) (p2A_u_mem_Estar k q w)
    · simp only [h, ↓reduceIte]
      exact zero_mem _
  | algebraMap x =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

/-- (tex 65–66) The scalar equation `q u_v ∂φ/∂u_v = φ` has the solution `φ = z_v`. -/
theorem p2A_scalar_solution (v : Λ) : p2A_delta k v (p2A_z k v) = p2A_z k v := by
  classical
  simpa using p2A_delta_z k v v

/-- (tex 67–68) Of the constant multiples `c z_v`, `c ∈ k`, of the solution `z_v`, precisely the
`q` solutions `ζ^j z_v`, `0 ≤ j < q`, have `q`-th power `u_v = z_v^q`. -/
theorem p2A_scalar_solutions {q : ℕ} [NeZero q] {ζ : k} (hζ : IsPrimitiveRoot ζ q) (v : Λ)
    (c : k) :
    (algebraMap k (p2A_L k Λ) c * p2A_z k v) ^ q = p2A_z k v ^ q ↔
      ∃ j ∈ Finset.range q, c = ζ ^ j := by
  have hz : p2A_z k v ^ q ≠ 0 := pow_ne_zero q (p2A_z_ne_zero k v)
  have hinj : Function.Injective (algebraMap k (p2A_L k Λ)) := (algebraMap k (p2A_L k Λ)).injective
  have h1 : (algebraMap k (p2A_L k Λ) c * p2A_z k v) ^ q = p2A_z k v ^ q ↔ c ^ q = 1 := by
    rw [mul_pow, ← map_pow]
    constructor
    · intro h
      have h2 : algebraMap k (p2A_L k Λ) (c ^ q) * p2A_z k v ^ q = 1 * p2A_z k v ^ q := by
        rw [h, one_mul]
      have h3 := mul_right_cancel₀ hz h2
      rw [← map_one (algebraMap k (p2A_L k Λ))] at h3
      exact hinj h3
    · intro h
      rw [h, map_one, one_mul]
  rw [h1]
  constructor
  · intro h
    obtain ⟨i, hi, hi2⟩ := hζ.eq_pow_of_pow_eq_one h
    exact ⟨i, Finset.mem_range.mpr hi, hi2.symm⟩
  · rintro ⟨j, -, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- (tex 67–68) The `q` solutions `ζ^j z_v`, `0 ≤ j < q`, are distinct. -/
theorem p2A_scalar_solutions_injOn {q : ℕ} [NeZero q] {ζ : k} (hζ : IsPrimitiveRoot ζ q)
    (v : Λ) :
    Set.InjOn (fun j : ℕ => algebraMap k (p2A_L k Λ) (ζ ^ j) * p2A_z k v)
      (Finset.range q : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < q := Finset.mem_range.mp hi
  have hj' : j < q := Finset.mem_range.mp hj
  have h1 := mul_right_cancel₀ (p2A_z_ne_zero k v) h
  exact hζ.pow_inj hi' hj' ((algebraMap k (p2A_L k Λ)).injective h1)

/-! ### The system (eq:vertex-system) -/

/-- Left multiplication by `P_v` keeps the row `v` and kills the other rows. -/
theorem p2A_P_mul_apply (F : Type*) [CommRing F] [Fintype Λ] [DecidableEq Λ] (v : Λ)
    (M : Matrix Λ Λ F) (i j : Λ) :
    (p2A_P Λ F v * M) i j = if i = v then M i j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · by_cases h : i = v
    · simp [p2A_P, h]
    · simp [p2A_P, h]
  · intro l _ hl
    simp [p2A_P, hl]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- (tex 122) The projections `P_v` commute. -/
theorem p2A_P_comm (F : Type*) [CommRing F] [Fintype Λ] [DecidableEq Λ] (v w : Λ) :
    p2A_P Λ F v * p2A_P Λ F w = p2A_P Λ F w * p2A_P Λ F v := by
  ext i j
  rw [p2A_P_mul_apply, p2A_P_mul_apply]
  by_cases h1 : i = v <;> by_cases h2 : i = w <;> simp [p2A_P, h1, h2] <;> aesop

/-- (tex 122) "For `v ≠ w` both matrix products vanish": `P_v P_w = 0`. -/
theorem p2A_P_mul_of_ne (F : Type*) [CommRing F] [Fintype Λ] [DecidableEq Λ] {v w : Λ}
    (h : v ≠ w) : p2A_P Λ F v * p2A_P Λ F w = 0 := by
  ext i j
  rw [p2A_P_mul_apply]
  by_cases h1 : i = v
  · subst h1
    simp [p2A_P, h]
  · simp [h1]

/-- (tex 113–120) For a common solution `Y` of (eq:vertex-system),
`δ_w δ_v Y = P_v P_w Y`. -/
theorem p2A_system_second [Fintype Λ] [DecidableEq Λ] (Y : Matrix Λ Λ (p2A_L k Λ))
    (hY : ∀ v, Y.map (fun x => p2A_delta k v x) = p2A_P Λ (p2A_L k Λ) v * Y) (v w : Λ) :
    (Y.map fun x => p2A_delta k w (p2A_delta k v x)) =
      p2A_P Λ (p2A_L k Λ) v * p2A_P Λ (p2A_L k Λ) w * Y := by
  have h1 : ∀ u i j, p2A_delta k u (Y i j) = if i = u then Y i j else 0 := by
    intro u i j
    have h := congrFun (congrFun (hY u) i) j
    rw [p2A_P_mul_apply] at h
    exact h
  ext i j
  rw [Matrix.map_apply, Matrix.mul_assoc, p2A_P_mul_apply, p2A_P_mul_apply, h1 v i j]
  by_cases h2 : i = v
  · simp only [h2, ↓reduceIte]
    rw [h1 w v j]
  · simp only [h2, ↓reduceIte, map_zero]

/-- (tex 113–124) Integrability of (eq:vertex-system): the two mixed derivatives of a matrix
agree, and so do the two expressions `P_v P_w Y` and `P_w P_v Y` they give on a solution. -/
theorem p2A_system_integrable [Fintype Λ] [DecidableEq Λ] (Y : Matrix Λ Λ (p2A_L k Λ))
    (v w : Λ) :
    (Y.map fun x => p2A_delta k w (p2A_delta k v x)) =
        (Y.map fun x => p2A_delta k v (p2A_delta k w x)) ∧
      p2A_P Λ (p2A_L k Λ) v * p2A_P Λ (p2A_L k Λ) w * Y =
        p2A_P Λ (p2A_L k Λ) w * p2A_P Λ (p2A_L k Λ) v * Y := by
  constructor
  · ext i j
    simp only [Matrix.map_apply]
    exact p2A_delta_comm k w v (Y i j)
  · rw [p2A_P_comm]

/-- (eq:kummer-matrix) `Y = diag(z_v)` solves the system (eq:vertex-system):
`δ_v Y = P_v Y` for every `v`. -/
theorem p2A_Y_system [Fintype Λ] [DecidableEq Λ] (q : ℕ) (v : Λ) :
    (p2A_Y k Λ).map (fun x => p2A_delta k v x) =
      (p2A_P Λ (p2A_Estar k Λ q) v).map (algebraMap (p2A_Estar k Λ q) (p2A_L k Λ)) *
        p2A_Y k Λ := by
  have hP : (p2A_P Λ (p2A_Estar k Λ q) v).map (algebraMap (p2A_Estar k Λ q) (p2A_L k Λ)) =
      p2A_P Λ (p2A_L k Λ) v := by
    ext i j
    simp only [p2A_P, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [hP]
  ext i j
  rw [Matrix.map_apply, p2A_P_mul_apply, p2A_Y, Matrix.diagonal_apply]
  by_cases h1 : i = j
  · subst h1
    simp only [↓reduceIte, p2A_delta_z]
    by_cases h2 : i = v
    · simp [h2]
    · simp [h2, Ne.symm h2]
  · simp [h1]

/-- (eq:kummer-matrix) `det Y = ∏_{v ∈ Λ} z_v`. -/
theorem p2A_Y_det [Fintype Λ] [DecidableEq Λ] : (p2A_Y k Λ).det = ∏ v, p2A_z k v := by
  rw [p2A_Y, Matrix.det_diagonal]

/-- (eq:kummer-matrix) `Y = diag(z_v)` is a fundamental matrix: its determinant is invertible
(its columns are `V` independent solutions). -/
theorem p2A_Y_det_isUnit [Fintype Λ] [DecidableEq Λ] : IsUnit (p2A_Y k Λ).det := by
  rw [p2A_Y_det, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun v _ => p2A_z_ne_zero k v

/-- (tex 132) "The field generated by the entries of this matrix over `E_G^*` is precisely
`L_G`." -/
theorem p2A_Y_generates [Fintype Λ] [DecidableEq Λ] (q : ℕ) :
    IntermediateField.adjoin (p2A_Estar k Λ q)
      (Set.range fun p : Λ × Λ => p2A_Y k Λ p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) := by
    rw [p2A_adjoin_z]
    trivial
  have hle : IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) ≤
      (IntermediateField.adjoin (p2A_Estar k Λ q)
        (Set.range fun p : Λ × Λ => p2A_Y k Λ p.1 p.2)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨v, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(v, v), by simp [p2A_Y]⟩
  exact hle hx

/-! ### Constants -/

/-- The coefficients of `X_v ∂f/∂X_v`: the coefficient at `n` is multiplied by `n_v`. -/
theorem p2A_coeff_euler (v : Λ) (f : MvPolynomial Λ k) (n : Λ →₀ ℕ) :
    (MvPolynomial.X v * MvPolynomial.pderiv v f).coeff n = (n v : k) * f.coeff n := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [MvPolynomial.X_mul_pderiv_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      MvPolynomial.coeff_monomial]
    by_cases h : m = n
    · subst h
      simp
    · simp [h]
  | add p q hp hq => rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

/-- The key step for the constants: if `x s = p` for polynomials `s ≠ 0`, `p` and every `δ_v`
annihilates `x`, then `x ∈ k`. Induction on the number of monomials of `s` and `p`: applying
`δ_v - m_v` removes the monomial `m` and keeps the relation. -/
theorem p2A_const_aux [CharZero k] (x : p2A_L k Λ) (hx : ∀ v, p2A_deltaK k v x = 0) :
    ∀ (n : ℕ) (s p : MvPolynomial Λ k), s.support.card + p.support.card = n → s ≠ 0 →
      x * algebraMap (MvPolynomial Λ k) (p2A_L k Λ) s =
        algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p →
      x ∈ (algebraMap k (p2A_L k Λ)).range := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s p hn hs hxs
  have hinj := IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ)
  by_cases hT : ∃ m m', (m ∈ s.support ∨ m ∈ p.support) ∧
      (m' ∈ s.support ∨ m' ∈ p.support) ∧ m ≠ m'
  · obtain ⟨m, m', hm, hm', hne⟩ := hT
    obtain ⟨v, hv⟩ : ∃ v, m v ≠ m' v := by
      by_contra h
      push Not at h
      exact hne (Finsupp.ext h)
    set s' : MvPolynomial Λ k :=
      MvPolynomial.X v * MvPolynomial.pderiv v s - MvPolynomial.C (m v : k) * s with hs'
    set p' : MvPolynomial Λ k :=
      MvPolynomial.X v * MvPolynomial.pderiv v p - MvPolynomial.C (m v : k) * p with hp'
    have hcs : ∀ l, s'.coeff l = ((l v : k) - (m v : k)) * s.coeff l := by
      intro l
      rw [hs', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, p2A_coeff_euler,
        MvPolynomial.coeff_C_mul, sub_mul]
    have hcp : ∀ l, p'.coeff l = ((l v : k) - (m v : k)) * p.coeff l := by
      intro l
      rw [hp', AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, p2A_coeff_euler,
        MvPolynomial.coeff_C_mul, sub_mul]
    -- the relation is kept
    have hrel : x * algebraMap (MvPolynomial Λ k) (p2A_L k Λ) s' =
        algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p' := by
      have h1 := congrArg (p2A_deltaK k v) hxs
      rw [Derivation.leibniz, hx v, smul_zero, add_zero, smul_eq_mul, p2A_deltaK_algebraMap,
        p2A_deltaK_algebraMap] at h1
      rw [hs', hp', map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, mul_sub]
      rw [show algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.X v) = p2A_z k v from rfl,
        ← h1, ← hxs]
      ring
    -- the supports shrink
    have hsubs : s'.support ⊆ s.support.erase m := by
      intro l hl
      rw [MvPolynomial.mem_support_iff, hcs] at hl
      rw [Finset.mem_erase, MvPolynomial.mem_support_iff]
      refine ⟨?_, right_ne_zero_of_mul hl⟩
      rintro rfl
      simp at hl
    have hsubp : p'.support ⊆ p.support.erase m := by
      intro l hl
      rw [MvPolynomial.mem_support_iff, hcp] at hl
      rw [Finset.mem_erase, MvPolynomial.mem_support_iff]
      refine ⟨?_, right_ne_zero_of_mul hl⟩
      rintro rfl
      simp at hl
    have hcard : s'.support.card + p'.support.card < n := by
      rw [← hn]
      have h1 := Finset.card_le_card hsubs
      have h2 := Finset.card_le_card hsubp
      have h3 := Finset.card_erase_le (s := s.support) (a := m)
      have h4 := Finset.card_erase_le (s := p.support) (a := m)
      rcases hm with hm | hm
      · have h5 := Finset.card_erase_lt_of_mem hm
        omega
      · have h5 := Finset.card_erase_lt_of_mem hm
        omega
    -- `s'` is not zero
    have hs'0 : s' ≠ 0 := by
      intro h0
      have hp'0 : p' = 0 := by
        apply hinj
        rw [← hrel, h0, map_zero, mul_zero]
      have hall : ∀ l, (l ∈ s.support ∨ l ∈ p.support) → l v = m v := by
        intro l hl
        rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hl
        have h1 : ((l v : k) - (m v : k)) = 0 := by
          rcases hl with hl | hl
          · have h2 := hcs l
            rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
            exact (mul_eq_zero.mp h2.symm).resolve_right hl
          · have h2 := hcp l
            rw [hp'0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
            exact (mul_eq_zero.mp h2.symm).resolve_right hl
        exact_mod_cast sub_eq_zero.mp h1
      exact hv (hall m' hm').symm
    exact ih _ hcard s' p' rfl hs'0 hrel
  · push Not at hT
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ ∈ s.support := by
      by_contra h
      push Not at h
      exact hs (MvPolynomial.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
    have hT' : ∀ l, (l ∈ s.support ∨ l ∈ p.support) → l = n₀ := fun l hl =>
      hT l n₀ hl (Or.inl hn₀)
    have hsm : s = MvPolynomial.monomial n₀ (s.coeff n₀) := by
      ext l
      rw [MvPolynomial.coeff_monomial]
      by_cases h : n₀ = l
      · subst h
        simp
      · simp only [h, ↓reduceIte]
        by_contra h2
        exact h (hT' l (Or.inl (MvPolynomial.mem_support_iff.mpr h2))).symm
    have hpm : p = MvPolynomial.monomial n₀ (p.coeff n₀) := by
      ext l
      rw [MvPolynomial.coeff_monomial]
      by_cases h : n₀ = l
      · subst h
        simp
      · simp only [h, ↓reduceIte]
        by_contra h2
        exact h (hT' l (Or.inr (MvPolynomial.mem_support_iff.mpr h2))).symm
    have ha : s.coeff n₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hn₀
    have hmon : ∀ c : k, algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.monomial n₀ c) =
        algebraMap k (p2A_L k Λ) c *
          algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.monomial n₀ 1) := by
      intro c
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial Λ k) (p2A_L k Λ), ← map_mul,
        MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    have hm0 : algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.monomial n₀ 1) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ hinj, MvPolynomial.monomial_eq_zero]
      exact one_ne_zero
    rw [hsm, hpm, hmon (s.coeff n₀), hmon (p.coeff n₀), ← mul_assoc] at hxs
    have h3 := mul_right_cancel₀ hm0 hxs
    refine ⟨p.coeff n₀ / s.coeff n₀, ?_⟩
    rw [map_div₀, ← h3]
    have ha' : algebraMap k (p2A_L k Λ) (s.coeff n₀) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap k (p2A_L k Λ)).injective]
      exact ha
    field_simp

/-- An element of `L_G` annihilated by every `δ_v` lies in `k` (characteristic zero). -/
theorem p2A_const_mem [CharZero k] (x : p2A_L k Λ) (hx : ∀ v, p2A_delta k v x = 0) :
    x ∈ (algebraMap k (p2A_L k Λ)).range := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial Λ k) x
  have hb0 : algebraMap (MvPolynomial Λ k) (p2A_L k Λ) b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ))]
    exact nonZeroDivisors.ne_zero hb
  exact p2A_const_aux k _ hx _ b a rfl (nonZeroDivisors.ne_zero hb) (div_mul_cancel₀ _ hb0)

/-- (tex 136–139) The constants of `L_G`, the elements annihilated by every `δ_v`, are exactly
the elements of `k` (characteristic zero). -/
theorem p2A_constants [CharZero k] :
    p2PV_constants (fun v : Λ => p2A_delta k v) = (algebraMap k (p2A_L k Λ)).fieldRange := by
  ext x
  rw [p2PV_mem_constants, RingHom.mem_fieldRange]
  constructor
  · intro h
    exact p2A_const_mem k x h
  · rintro ⟨c, rfl⟩ v
    exact p2A_delta_algebraMap k v c

/-- (tex 139) "As `k₀ ⊆ E_G^* ⊆ L_G`, the two fields in the extension have the same constants":
the constants of `E_G^*` are also exactly the elements of `k`. -/
theorem p2A_constants_Estar [CharZero k] (q : ℕ) (x : p2A_L k Λ) :
    (x ∈ p2A_Estar k Λ q ∧ ∀ v, p2A_delta k v x = 0) ↔
      x ∈ (algebraMap k (p2A_L k Λ)).range := by
  constructor
  · rintro ⟨-, h⟩
    exact p2A_const_mem k x h
  · rintro ⟨c, rfl⟩
    exact ⟨IntermediateField.algebraMap_mem _ c, fun v => p2A_delta_algebraMap k v c⟩

/-! ### The Picard–Vessiot extension -/

/-- (tex 142) `L_G/E_G^*` is a Picard–Vessiot extension for the system (eq:vertex-system)
`δ_v Y = P_v Y`: `E_G^*` is stable under the `δ_v`, `Y = diag(z_v)` is a fundamental matrix
whose entries generate `L_G` over `E_G^*`, and there are no new constants. -/
theorem p2A_picardVessiot [CharZero k] [Fintype Λ] [DecidableEq Λ] (q : ℕ) :
    p2PV_IsPicardVessiot (p2A_Estar k Λ q) (fun v : Λ => p2A_delta k v)
      (fun v : Λ => p2A_P Λ (p2A_Estar k Λ q) v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v a
    exact ⟨⟨_, p2A_Estar_stable k q v a a.2⟩, rfl⟩
  · exact ⟨p2A_Y k Λ, p2A_Y_det_isUnit k, fun v => p2A_Y_system k q v, p2A_Y_generates k q⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := p2A_const_mem k x hx
    exact ⟨algebraMap k (p2A_Estar k Λ q) c, rfl⟩

end

end Ising3D
