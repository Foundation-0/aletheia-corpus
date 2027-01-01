import Ising.PaperII.Automata.GreenFunctions.Green

/-!
# Stage AK: the ordinary Green matrix `Ĝ(z, X) = 𝒢(z X₁X₂X₃, X)` (tex l.2403-2422)

Variables: `MvPolynomial (Fin 4) ℤ` / `MvPowerSeries (Fin 4) ℤ` with variable `0` = `z` and
variable `i.succ` = `X_{i+1}` (the convention of stage AL).

* `Â = 𝒜(z X₁X₂X₃, X)` is a polynomial matrix (`cubAK_Ahat`); as a power series matrix it is the
  substitution `cubAK_shift` of the symbol (`cubAK_Ahat_eq_shift`);
* `det Â` has constant term `1`, so `Â` is invertible over `ℤ⟦z, X⟧`, and `Ĝ = cubAK_Ghat` is its
  inverse (`cubAK_Ghat_inv`); hence `Ĝ = adj(Â) / det Â` is an ordinary rational power-series
  matrix (`cubAK_Ghat_eq`);
* the index shift `g(r; k) = [z^k X^{r + (k,k,k)}] Ĝ` when `r_i + k ≥ 0` (equation
  `mod:eq-index-shift`, `cubAK_index_shift`), and `g(r; k) = 0` if some `r_i + k < 0`;
* `deg_z det Â ≤ 18`, `deg_{X_i} det Â ≤ 36`, `deg_z adj(Â) ≤ 17`, `deg_{X_i} adj(Â) ≤ 34`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The substitution `z ↦ z X₁X₂X₃` on coefficients -/

/-- The coefficient of `z^{n₀} X^{(n₁,n₂,n₃)}` in `cubAK_shift F` is the coefficient of
`z^{n₀} X^{(n₁ - n₀, n₂ - n₀, n₃ - n₀)}` in `F`. -/
theorem cubAK_ht_coeff_shift (F : PowerSeries cubAK_Lau) (n : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff n (cubAK_shift F) =
      (PowerSeries.coeff (n 0) F).coeff fun i ↦ (n i.succ : ℤ) - n 0 := rfl

/-- The substitution `cubAK_shift` as an additive homomorphism `Λ⟦z⟧ → ℤ⟦z, X₁, X₂, X₃⟧`. -/
noncomputable def cubAK_ht_shiftHom : PowerSeries cubAK_Lau →+ MvPowerSeries (Fin 4) ℤ where
  toFun := cubAK_shift
  map_zero' := by
    refine MvPowerSeries.ext fun n ↦ ?_
    rw [cubAK_ht_coeff_shift]
    simp
  map_add' F G := by
    refine MvPowerSeries.ext fun n ↦ ?_
    rw [map_add, cubAK_ht_coeff_shift, cubAK_ht_coeff_shift, cubAK_ht_coeff_shift, map_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- The additive homomorphism `cubAK_ht_shiftHom` evaluates to `cubAK_shift`. -/
theorem cubAK_ht_shiftHom_apply (F : PowerSeries cubAK_Lau) :
    cubAK_ht_shiftHom F = cubAK_shift F := rfl

/-- The substitution is additive. -/
theorem cubAK_ht_shift_add (F G : PowerSeries cubAK_Lau) :
    cubAK_shift (F + G) = cubAK_shift F + cubAK_shift G :=
  map_add cubAK_ht_shiftHom F G

/-- The substitution commutes with negation. -/
theorem cubAK_ht_shift_neg (F : PowerSeries cubAK_Lau) :
    cubAK_shift (-F) = -cubAK_shift F :=
  map_neg cubAK_ht_shiftHom F

/-- The substitution sends `0` to `0`. -/
theorem cubAK_ht_shift_zero : cubAK_shift 0 = 0 := by
  rw [← cubAK_ht_shiftHom_apply, map_zero]

/-- A series `F = ∑_k ∑_r f(r; k) z^k X^r` is supported in the cone `r_i ≥ -k` if its
coefficient `f(r; k)` vanishes as soon as some `r_i < -k`. -/
def cubAK_ht_cone (F : PowerSeries cubAK_Lau) : Prop :=
  ∀ (k : ℕ) (x : Fin 3 → ℤ), (∃ i, x i < -(k : ℤ)) → (PowerSeries.coeff k F).coeff x = 0

/-- The substitution sends `1` to `1`. -/
theorem cubAK_ht_shift_one : cubAK_shift 1 = 1 := by
  refine MvPowerSeries.ext fun n ↦ ?_
  rw [cubAK_ht_coeff_shift, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases h0 : n 0 = 0
  · have hiff : (fun i : Fin 3 ↦ (n i.succ : ℤ) - n 0) = 0 ↔ n = 0 := by
      constructor
      · intro h
        ext a
        refine Fin.cases h0 (fun i ↦ ?_) a
        have := congrFun h i
        simp only [h0, Nat.cast_zero, sub_zero, Pi.zero_apply, Nat.cast_eq_zero] at this
        simpa using this
      · intro h
        funext i
        simp [h]
    rw [ite_eq_left h0, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hn : n = 0
    · rw [ite_eq_left hn, ite_eq_left (hiff.2 hn).symm]
    · rw [ite_eq_right hn, ite_eq_right fun h ↦ hn (hiff.1 h.symm)]
  · have hn : n ≠ 0 := fun h ↦ h0 (by simp [h])
    rw [ite_eq_right h0, ite_eq_right hn]
    simp

/-- The series `1` is supported in the cone. -/
theorem cubAK_ht_cone_one : cubAK_ht_cone 1 := by
  rintro k x ⟨i, hi⟩
  rw [PowerSeries.coeff_one]
  split_ifs with hk
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right]
    intro h
    subst hk
    rw [← h] at hi
    simp at hi
  · simp

/-- The exponent `(j, r₁ + j, r₂ + j, r₃ + j)` of the image `z^j X₁^{r₁+j} X₂^{r₂+j} X₃^{r₃+j}`
of the monomial `z^j X^r` under the substitution (negative entries truncated to `0`). -/
noncomputable def cubAK_ht_mu (j : ℕ) (r : Fin 3 → ℤ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons j fun i ↦ (r i + j).toNat)

/-- The `z`-exponent of `cubAK_ht_mu j r` is `j`. -/
theorem cubAK_ht_mu_zero (j : ℕ) (r : Fin 3 → ℤ) : cubAK_ht_mu j r 0 = j := by
  simp [cubAK_ht_mu]

/-- The `X_{i+1}`-exponent of `cubAK_ht_mu j r` is `r_i + j` (truncated at `0`). -/
theorem cubAK_ht_mu_succ (j : ℕ) (r : Fin 3 → ℤ) (i : Fin 3) :
    cubAK_ht_mu j r i.succ = (r i + j).toNat := by
  simp [cubAK_ht_mu]

/-- **Multiplicativity on a monomial factor.** If `r_i + j ≥ 0` for all `i` and `F` is
supported in the cone, then the substitution of `z^j c X^r F` is `c z^j X^{r + (j,j,j)}` times
the substitution of `F` (the boundary terms vanish by the cone condition). -/
theorem cubAK_ht_shift_term (j : ℕ) (r : Fin 3 → ℤ) (c : ℤ) (hr : ∀ i, 0 ≤ r i + j)
    (F : PowerSeries cubAK_Lau) (hF : cubAK_ht_cone F) :
    cubAK_shift (PowerSeries.X ^ j * PowerSeries.C (AddMonoidAlgebra.single r c) * F) =
      MvPowerSeries.monomial (cubAK_ht_mu j r) c * cubAK_shift F := by
  refine MvPowerSeries.ext fun n ↦ ?_
  rw [cubAK_ht_coeff_shift, MvPowerSeries.coeff_monomial_mul, mul_assoc,
    PowerSeries.coeff_X_pow_mul']
  by_cases hle : cubAK_ht_mu j r ≤ n
  · have hle' := Finsupp.le_def.1 hle
    have hj : j ≤ n 0 := by simpa [cubAK_ht_mu_zero] using hle' 0
    rw [ite_eq_left hj, ite_eq_left hle, PowerSeries.coeff_C_mul,
      AddMonoidAlgebra.coeff_single_mul_apply, cubAK_ht_coeff_shift]
    congr 2
    funext i
    have hi := hle' i.succ
    rw [cubAK_ht_mu_succ] at hi
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply, cubAK_ht_mu_zero, cubAK_ht_mu_succ,
      Nat.cast_sub hj, Nat.cast_sub hi, Int.toNat_of_nonneg (hr i)]
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  · rw [ite_eq_right hle]
    split_ifs with hj
    · rw [PowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_single_mul_apply]
      have hex : ∃ a, n a < cubAK_ht_mu j r a := by
        by_contra hcon
        push Not at hcon
        exact hle (Finsupp.le_def.2 hcon)
      obtain ⟨a, ha⟩ := hex
      induction a using Fin.cases with
      | zero => rw [cubAK_ht_mu_zero] at ha; omega
      | succ i =>
        rw [cubAK_ht_mu_succ] at ha
        rw [hF (n 0 - j) _ ⟨i, ?_⟩, mul_zero]
        have h1 : ((r i + j).toNat : ℤ) = r i + j := Int.toNat_of_nonneg (hr i)
        have h2 : ((n i.succ : ℕ) : ℤ) < r i + j := by omega
        simp only [Pi.add_apply, Pi.neg_apply]
        rw [Nat.cast_sub hj]
        omega
    · rfl

/-- The substitution of the monomial `c z^j X^r` (with `r_i + j ≥ 0`) is
`c z^j X^{r + (j,j,j)}`. -/
theorem cubAK_ht_shift_mono (j : ℕ) (r : Fin 3 → ℤ) (c : ℤ) (hr : ∀ i, 0 ≤ r i + j) :
    cubAK_shift (PowerSeries.X ^ j * PowerSeries.C (AddMonoidAlgebra.single r c)) =
      MvPowerSeries.monomial (cubAK_ht_mu j r) c := by
  have h := cubAK_ht_shift_term j r c hr 1 cubAK_ht_cone_one
  rwa [mul_one, cubAK_ht_shift_one, mul_one] at h

/-- An integer constant of `Λ⟦z⟧` is the monomial `c z⁰ X⁰`. -/
theorem cubAK_ht_intCast_eq (c : ℤ) :
    ((c : ℤ) : PowerSeries cubAK_Lau) =
      PowerSeries.X ^ 0 * PowerSeries.C (AddMonoidAlgebra.single 0 c) := by
  rw [pow_zero, one_mul, ← map_intCast (PowerSeries.C (R := cubAK_Lau)) c,
    AddMonoidAlgebra.intCast_def, Int.cast_id]

/-- The exponent attached to `z⁰ X⁰` is `0`. -/
theorem cubAK_ht_mu_zero_zero : cubAK_ht_mu 0 0 = 0 := by
  refine Finsupp.ext fun a ↦ ?_
  induction a using Fin.cases with
  | zero => simp [cubAK_ht_mu_zero]
  | succ i => simp [cubAK_ht_mu_succ]

/-- The substitution fixes integer constants. -/
theorem cubAK_ht_shift_intCast (c : ℤ) :
    cubAK_shift ((c : ℤ) : PowerSeries cubAK_Lau) = ((c : ℤ) : MvPowerSeries (Fin 4) ℤ) := by
  rw [cubAK_ht_intCast_eq, cubAK_ht_shift_mono 0 0 c (by simp), cubAK_ht_mu_zero_zero,
    MvPowerSeries.monomial_zero_eq_C_apply]
  simp

/-! ### Explicit entries of `𝒜` and `Â` -/

/-- The polynomial `z ∏_{j ∈ s} X_{j+1}` is the monomial with exponent
`e_z + ∑_{j ∈ s} e_{X_{j+1}}`. -/
theorem cubAK_ht_X_prod (s : Finset (Fin 3)) :
    (MvPolynomial.X 0 * ∏ j ∈ s, MvPolynomial.X j.succ : MvPolynomial (Fin 4) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + ∑ j ∈ s, Finsupp.single j.succ 1) 1 := by
  rw [← mul_one (1 : ℤ), ← MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_sum_one]
  rfl

/-- The entry `z X₁X₂X₃ X_i` of `Â` is the monomial of exponent `(1, (1,1,1) + e_i)`. -/
theorem cubAK_ht_monomial_out (i : Fin 3) :
    (MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ) * MvPolynomial.X i.succ :
      MvPolynomial (Fin 4) ℤ) = MvPolynomial.monomial (cubAK_ht_mu 1 (cubAK_unit i)) 1 := by
  simp only [MvPolynomial.X, Fin.prod_univ_three, MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun m ↦ MvPolynomial.monomial m (1 : ℤ)) (Finsupp.ext fun a ↦ ?_)
  fin_cases i <;> fin_cases a <;> simp [cubAK_ht_mu, cubAK_unit] <;> decide

/-- The entry `z X₁X₂X₃ / X_i` of `Â` is the monomial of exponent `(1, (1,1,1) - e_i)`. -/
theorem cubAK_ht_monomial_in (i : Fin 3) :
    (MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ :
      MvPolynomial (Fin 4) ℤ) = MvPolynomial.monomial (cubAK_ht_mu 1 (-cubAK_unit i)) 1 := by
  rw [cubAK_ht_X_prod]
  refine congrArg (fun m ↦ MvPolynomial.monomial m (1 : ℤ)) (Finsupp.ext fun a ↦ ?_)
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
  fin_cases i <;> fin_cases a <;> simp [cubAK_ht_mu, cubAK_unit, Finsupp.single_apply] <;> decide

/-- The exponents of `X_i` satisfy `(e_i)_j + 1 ≥ 0`. -/
theorem cubAK_ht_unit_nonneg (i j : Fin 3) : 0 ≤ cubAK_unit i j + ((1 : ℕ) : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [cubAK_unit]

/-- The exponents of `X_i⁻¹` satisfy `-(e_i)_j + 1 ≥ 0`. -/
theorem cubAK_ht_neg_unit_nonneg (i j : Fin 3) : 0 ≤ (-cubAK_unit i) j + ((1 : ℕ) : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [cubAK_unit]

/-- The substitution of `z X_i` is `z X₁X₂X₃ X_i`. -/
theorem cubAK_ht_shift_out (i : Fin 3) :
    cubAK_shift (PowerSeries.X * PowerSeries.C (cubAK_mono (cubAK_unit i))) =
      ((MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ) * MvPolynomial.X i.succ :
        MvPolynomial (Fin 4) ℤ) : MvPowerSeries (Fin 4) ℤ) := by
  rw [cubAK_ht_monomial_out, MvPolynomial.coe_monomial, ← cubAK_ht_shift_mono 1 _ 1
    (cubAK_ht_unit_nonneg i), pow_one]
  rfl

/-- The substitution of `z X_i⁻¹` is `z X₁X₂X₃ / X_i`. -/
theorem cubAK_ht_shift_in (i : Fin 3) :
    cubAK_shift (PowerSeries.X * PowerSeries.C (cubAK_mono (-cubAK_unit i))) =
      ((MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ :
        MvPolynomial (Fin 4) ℤ) : MvPowerSeries (Fin 4) ℤ) := by
  rw [cubAK_ht_monomial_in, MvPolynomial.coe_monomial, ← cubAK_ht_shift_mono 1 _ 1
    (cubAK_ht_neg_unit_nonneg i), pow_one]
  rfl

/-- The entries of the symbol: `𝒜_{αβ} = (A₀)_{αβ} + z ∑_i ([α = a_i, β = b_i] X_i -
[α = b_i, β = a_i] X_i⁻¹)`. -/
theorem cubAK_ht_symbol_apply (α β : Fin 18) :
    cubAK_symbol α β = ((cubAK_A0 ℤ α β : ℤ) : PowerSeries cubAK_Lau) +
      ∑ i : Fin 3,
        ((if cubAK_out i = α ∧ cubAK_in i = β then
            PowerSeries.X * PowerSeries.C (cubAK_mono (cubAK_unit i)) else 0) -
          (if cubAK_in i = α ∧ cubAK_out i = β then
            PowerSeries.X * PowerSeries.C (cubAK_mono (-cubAK_unit i)) else 0)) := by
  have h := congrArg (fun M ↦ M α β) (cubAK_A0_map (Int.castRingHom (PowerSeries cubAK_Lau)))
  simp only [Matrix.map_apply, eq_intCast] at h
  rw [cubAK_symbol, Matrix.add_apply, ← h, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    cubAK_A1, Matrix.sum_apply, map_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sub_apply, map_sub, mul_sub, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- The entries of `Â`: `Â_{αβ} = (A₀)_{αβ} + ∑_i ([α = a_i, β = b_i] z X₁X₂X₃ X_i -
[α = b_i, β = a_i] z X₁X₂X₃ / X_i)`. -/
theorem cubAK_ht_Ahat_apply (α β : Fin 18) :
    cubAK_Ahat α β = ((cubAK_A0 ℤ α β : ℤ) : MvPolynomial (Fin 4) ℤ) +
      ∑ i : Fin 3,
        ((if cubAK_out i = α ∧ cubAK_in i = β then
            MvPolynomial.X 0 * (∏ j : Fin 3, MvPolynomial.X j.succ) * MvPolynomial.X i.succ
            else 0) -
          (if cubAK_in i = α ∧ cubAK_out i = β then
            MvPolynomial.X 0 * ∏ j ∈ univ.erase i, MvPolynomial.X j.succ else 0)) := by
  have h := congrArg (fun M ↦ M α β) (cubAK_A0_map (Int.castRingHom (MvPolynomial (Fin 4) ℤ)))
  simp only [Matrix.map_apply, eq_intCast] at h
  rw [cubAK_Ahat, Matrix.add_apply, ← h, Matrix.sum_apply]
  simp only [Matrix.sub_apply, Matrix.single_apply]

/-- **`Â = 𝒜(z X₁X₂X₃, X)`.** Every entry of `Â` (a polynomial in four variables with
nonnegative exponents) is the substitution `z ↦ z X₁X₂X₃` of the corresponding entry of the
symbol. -/
theorem cubAK_Ahat_eq_shift (α β : Fin 18) :
    (cubAK_Ahat α β : MvPowerSeries (Fin 4) ℤ) = cubAK_shift (cubAK_symbol α β) := by
  rw [cubAK_ht_Ahat_apply, cubAK_ht_symbol_apply, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    ← cubAK_ht_shiftHom_apply, map_add, map_add, map_sum, map_sum, map_intCast,
    cubAK_ht_shiftHom_apply, cubAK_ht_shift_intCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_sub, apply_ite MvPolynomial.coeToMvPowerSeries.ringHom,
    apply_ite MvPolynomial.coeToMvPowerSeries.ringHom, apply_ite cubAK_ht_shiftHom,
    apply_ite cubAK_ht_shiftHom, map_zero, map_zero, cubAK_ht_shiftHom_apply,
    cubAK_ht_shiftHom_apply, cubAK_ht_shift_out, cubAK_ht_shift_in,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The determinant of `Â` has constant term `1`. -/
theorem cubAK_constantCoeff_det_Ahat : MvPolynomial.constantCoeff cubAK_Ahat.det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have h : cubAK_Ahat.map MvPolynomial.constantCoeff = cubAK_A0 ℤ := by
    refine Matrix.ext fun α β ↦ ?_
    rw [Matrix.map_apply, cubAK_ht_Ahat_apply]
    simp only [map_add, map_sum, map_sub, map_intCast, apply_ite MvPolynomial.constantCoeff,
      map_mul, MvPolynomial.constantCoeff_X, zero_mul, map_zero, ite_self, sub_self,
      Finset.sum_const_zero, add_zero, Int.cast_id]
  rw [h, cubAK_det_A0]

/-! ### `Ĝ` inverts `Â` -/

/-- A series `T ∈ Λ⟦z⟧` is compatible with the substitution if
`shift (T F) = shift T · shift F` for every `F` supported in the cone. -/
def cubAK_ht_good (T : PowerSeries cubAK_Lau) : Prop :=
  ∀ F, cubAK_ht_cone F → cubAK_shift (T * F) = cubAK_shift T * cubAK_shift F

/-- Compatible series are closed under addition. -/
theorem cubAK_ht_good_add {T U : PowerSeries cubAK_Lau} (hT : cubAK_ht_good T)
    (hU : cubAK_ht_good U) : cubAK_ht_good (T + U) := by
  intro F hF
  rw [add_mul, cubAK_ht_shift_add, cubAK_ht_shift_add, hT F hF, hU F hF, add_mul]

/-- The series `0` is compatible. -/
theorem cubAK_ht_good_zero : cubAK_ht_good 0 := by
  intro F _
  rw [zero_mul, cubAK_ht_shift_zero, zero_mul]

/-- Compatible series are closed under negation. -/
theorem cubAK_ht_good_neg {T : PowerSeries cubAK_Lau} (hT : cubAK_ht_good T) :
    cubAK_ht_good (-T) := by
  intro F hF
  rw [neg_mul, cubAK_ht_shift_neg, cubAK_ht_shift_neg, hT F hF, neg_mul]

/-- Compatible series are closed under subtraction. -/
theorem cubAK_ht_good_sub {T U : PowerSeries cubAK_Lau} (hT : cubAK_ht_good T)
    (hU : cubAK_ht_good U) : cubAK_ht_good (T - U) := by
  rw [sub_eq_add_neg]
  exact cubAK_ht_good_add hT (cubAK_ht_good_neg hU)

/-- Compatible series are closed under finite sums. -/
theorem cubAK_ht_good_sum {ι : Type*} (s : Finset ι) (T : ι → PowerSeries cubAK_Lau)
    (hT : ∀ i ∈ s, cubAK_ht_good (T i)) : cubAK_ht_good (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cubAK_ht_good_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cubAK_ht_good_add (hT a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-- If `T` is compatible, so is `[p] T`. -/
theorem cubAK_ht_good_ite (p : Prop) [Decidable p] {T : PowerSeries cubAK_Lau}
    (hT : cubAK_ht_good T) : cubAK_ht_good (if p then T else 0) := by
  split_ifs
  · exact hT
  · exact cubAK_ht_good_zero

/-- A monomial `c z^j X^r` with `r_i + j ≥ 0` is compatible. -/
theorem cubAK_ht_good_term (j : ℕ) (r : Fin 3 → ℤ) (c : ℤ) (hr : ∀ i, 0 ≤ r i + j) :
    cubAK_ht_good (PowerSeries.X ^ j * PowerSeries.C (AddMonoidAlgebra.single r c)) := by
  intro F hF
  rw [cubAK_ht_shift_term j r c hr F hF, cubAK_ht_shift_mono j r c hr]

/-- Every entry of the symbol is compatible with the substitution. -/
theorem cubAK_ht_good_symbol (α β : Fin 18) : cubAK_ht_good (cubAK_symbol α β) := by
  rw [cubAK_ht_symbol_apply]
  refine cubAK_ht_good_add ?_ (cubAK_ht_good_sum _ _ fun i _ ↦ cubAK_ht_good_sub
    (cubAK_ht_good_ite _ ?_) (cubAK_ht_good_ite _ ?_))
  · rw [cubAK_ht_intCast_eq]
    exact cubAK_ht_good_term 0 0 _ (by simp)
  · rw [← pow_one PowerSeries.X]
    exact cubAK_ht_good_term 1 _ 1 (cubAK_ht_unit_nonneg i)
  · rw [← pow_one PowerSeries.X]
    exact cubAK_ht_good_term 1 _ 1 (cubAK_ht_neg_unit_nonneg i)

/-- Every entry of `𝒢` is supported in the cone `r_i ≥ -k` (by the light cone
`g(r; k) = 0` for `‖r‖₁ > k`). -/
theorem cubAK_ht_cone_G (β γ : Fin 18) : cubAK_ht_cone (cubAK_G β γ) := by
  rintro k x ⟨i, hi⟩
  have hlt : (k : ℤ) < ∑ j, |x j| := by
    have h1 : |x i| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (f := fun j ↦ |x j|) (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    have h2 : -x i ≤ |x i| := neg_le_abs (x i)
    omega
  have h := congrArg (fun M ↦ M β γ) (cubAK_g_eq_zero x k hlt)
  simpa [cubAK_g] using h

/-- `Ĝ` is the inverse of `Â` over `ℤ⟦z, X₁, X₂, X₃⟧`. -/
theorem cubAK_Ghat_inv :
    cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom * cubAK_Ghat = 1 ∧
      cubAK_Ghat * cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom = 1 := by
  have hleft : cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom * cubAK_Ghat = 1 := by
    refine Matrix.ext fun α γ ↦ ?_
    rw [Matrix.mul_apply]
    calc ∑ β, cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom α β * cubAK_Ghat β γ
        = ∑ β, cubAK_shift (cubAK_symbol α β * cubAK_G β γ) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Matrix.map_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
            cubAK_Ahat_eq_shift, cubAK_Ghat, Matrix.map_apply,
            cubAK_ht_good_symbol α β _ (cubAK_ht_cone_G β γ)]
      _ = cubAK_shift ((cubAK_symbol * cubAK_G) α γ) := by
          rw [Matrix.mul_apply, ← cubAK_ht_shiftHom_apply, map_sum]
          rfl
      _ = (1 : Matrix (Fin 18) (Fin 18) (MvPowerSeries (Fin 4) ℤ)) α γ := by
          rw [cubAK_symbol_inv.2.1, Matrix.one_apply, Matrix.one_apply]
          split_ifs
          · exact cubAK_ht_shift_one
          · exact cubAK_ht_shift_zero
  exact ⟨hleft, mul_eq_one_comm.1 hleft⟩

/-- The constant coefficient of a polynomial is the constant coefficient of the corresponding
power series. -/
theorem cubAK_ht_constantCoeff_coe (φ : MvPolynomial (Fin 4) ℤ) :
    MvPowerSeries.constantCoeff (φ : MvPowerSeries (Fin 4) ℤ) = MvPolynomial.constantCoeff φ := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.constantCoeff_eq]

/-- **`Ĝ` is an ordinary rational power-series matrix**: `Ĝ_{αβ} = adj(Â)_{αβ} / det Â`, the
inverse of `det Â` being its power-series inverse (constant term `1`). -/
theorem cubAK_Ghat_eq (α β : Fin 18) :
    cubAK_Ghat α β =
      (cubAK_Ahat.adjugate α β : MvPowerSeries (Fin 4) ℤ) *
        MvPowerSeries.invOfUnit (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) 1 := by
  set A' := cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom with hA'
  set u := MvPowerSeries.invOfUnit (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) 1 with hu
  have hdet : A'.det = (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, RingHom.map_det,
      RingHom.mapMatrix_apply]
  have hadj : A'.adjugate = cubAK_Ahat.adjugate.map MvPolynomial.coeToMvPowerSeries.ringHom := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have hc : MvPowerSeries.constantCoeff (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) =
      ((1 : ℤˣ) : ℤ) := by
    rw [cubAK_ht_constantCoeff_coe, cubAK_constantCoeff_det_Ahat, Units.val_one]
  have hinv : (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) * u = 1 :=
    MvPowerSeries.mul_invOfUnit _ _ hc
  have hL : (u • A'.adjugate) * A' = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet, mul_comm, hinv, one_smul]
  have hG : cubAK_Ghat = u • A'.adjugate := by
    calc cubAK_Ghat = 1 * cubAK_Ghat := (one_mul _).symm
      _ = (u • A'.adjugate) * A' * cubAK_Ghat := by rw [hL]
      _ = (u • A'.adjugate) * (A' * cubAK_Ghat) := Matrix.mul_assoc _ _ _
      _ = u • A'.adjugate := by rw [cubAK_Ghat_inv.1, Matrix.mul_one]
  rw [hG, Matrix.smul_apply, hadj, Matrix.map_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, smul_eq_mul, mul_comm]

/-- **Index shift** (equation `mod:eq-index-shift`): if `r_i + k ≥ 0` for all `i`, then
`g_{αβ}(r; k) = [z^k X₁^{r₁+k} X₂^{r₂+k} X₃^{r₃+k}] Ĝ_{αβ}`. -/
theorem cubAK_index_shift (r : Fin 3 → ℤ) (k : ℕ) (hr : ∀ i, 0 ≤ r i + k) (α β : Fin 18) :
    cubAK_g r k α β =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k fun i ↦ (r i + k).toNat))
        (cubAK_Ghat α β) := by
  rw [cubAK_Ghat, Matrix.map_apply, cubAK_ht_coeff_shift]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.cons_zero, Fin.cons_succ]
  rw [cubAK_g, Matrix.of_apply]
  congr 1
  funext i
  rw [Int.toNat_of_nonneg (hr i)]
  ring

/-- If some index `r_i + k` is negative, then `g(r; k) = 0` (by the light cone). -/
theorem cubAK_g_eq_zero_of_neg (r : Fin 3 → ℤ) (k : ℕ) (hr : ∃ i, r i + k < 0) :
    cubAK_g r k = 0 := by
  obtain ⟨i, hi⟩ := hr
  apply cubAK_g_eq_zero
  have h1 : |r i| ≤ ∑ j, |r j| :=
    Finset.single_le_sum (f := fun j ↦ |r j|) (fun j _ ↦ abs_nonneg (r j)) (Finset.mem_univ i)
  have h2 : -r i ≤ |r i| := neg_le_abs (r i)
  omega

/-! ### Degree bounds -/

/-- **Row bound for determinants.** If every entry of row `a` of a square matrix `M` over
`ℤ[z, X₁, X₂, X₃]` has degree at most `d a` in the variable `v`, then `det M` has degree at most
`∑_a d a` in `v` (Leibniz expansion). -/
theorem cubAK_ht_degreeOf_det_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 4) ℤ)) (v : Fin 4) (d : n → ℕ)
    (h : ∀ a b, MvPolynomial.degreeOf v (M a b) ≤ d a) :
    MvPolynomial.degreeOf v M.det ≤ ∑ a, d a := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hp : MvPolynomial.degreeOf v (∏ i, M (σ i) i) ≤ ∑ a, d a := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    calc ∑ i, MvPolynomial.degreeOf v (M (σ i) i) ≤ ∑ i, d (σ i) :=
          Finset.sum_le_sum fun i _ ↦ h _ _
      _ = ∑ a, d a := Equiv.sum_comp σ d
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact hp
  · rw [hs, Units.neg_smul, one_smul, MvPolynomial.degreeOf_neg]
    exact hp

/-- If `r_i ≤ 1` for all `i`, the exponent `cubAK_ht_mu 1 r` has `z`-degree `1` and
`X_i`-degree at most `2`. -/
theorem cubAK_ht_degreeOf_mu (v : Fin 4) (r : Fin 3 → ℤ) (hr : ∀ i, r i ≤ 1) :
    cubAK_ht_mu 1 r v ≤ if v = 0 then 1 else 2 := by
  induction v using Fin.cases with
  | zero => simp [cubAK_ht_mu_zero]
  | succ i =>
    rw [cubAK_ht_mu_succ, ite_eq_right (Fin.succ_ne_zero i)]
    have := hr i
    omega

/-- Every entry of `Â` has degree at most `1` in `z` and at most `2` in each `X_i`. -/
theorem cubAK_ht_degreeOf_Ahat (v : Fin 4) (a b : Fin 18) :
    MvPolynomial.degreeOf v (cubAK_Ahat a b) ≤ if v = 0 then 1 else 2 := by
  rw [cubAK_ht_Ahat_apply]
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · have hC : ((cubAK_A0 ℤ a b : ℤ) : MvPolynomial (Fin 4) ℤ) =
        MvPolynomial.C (cubAK_A0 ℤ a b) := by simp
    rw [hC, MvPolynomial.degreeOf_C]
    exact Nat.zero_le _
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · rcases em (cubAK_out i = a ∧ cubAK_in i = b) with h | h
      · rw [ite_eq_left h, cubAK_ht_monomial_out, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
        refine cubAK_ht_degreeOf_mu v _ fun j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [cubAK_unit]
      · rw [ite_eq_right h, MvPolynomial.degreeOf_zero]
        exact Nat.zero_le _
    · rcases em (cubAK_in i = a ∧ cubAK_out i = b) with h | h
      · rw [ite_eq_left h, cubAK_ht_monomial_in, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
        refine cubAK_ht_degreeOf_mu v _ fun j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [cubAK_unit]
      · rw [ite_eq_right h, MvPolynomial.degreeOf_zero]
        exact Nat.zero_le _

/-- **Degree bounds of the determinant**: `deg_z det Â ≤ 18` and `deg_{X_i} det Â ≤ 36`. -/
theorem cubAK_degreeOf_det :
    MvPolynomial.degreeOf 0 cubAK_Ahat.det ≤ 18 ∧
      ∀ i : Fin 4, i ≠ 0 → MvPolynomial.degreeOf i cubAK_Ahat.det ≤ 36 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have h := cubAK_ht_degreeOf_det_le cubAK_Ahat 0 (fun _ ↦ 1) fun a b ↦ by
      simpa using cubAK_ht_degreeOf_Ahat 0 a b
    simpa using h
  · have h := cubAK_ht_degreeOf_det_le cubAK_Ahat i (fun _ ↦ 2) fun a b ↦ by
      simpa [hi] using cubAK_ht_degreeOf_Ahat i a b
    simpa using h

/-- If every entry of `Â` has degree at most `e` in `v`, then every entry of `adj(Â)` has degree
at most `17 e` in `v` (the adjugate entry is the determinant of `Â` with one row replaced by a
constant row). -/
theorem cubAK_ht_degreeOf_adjugate_le (v : Fin 4) (e : ℕ)
    (he : ∀ a b, MvPolynomial.degreeOf v (cubAK_Ahat a b) ≤ e) (α β : Fin 18) :
    MvPolynomial.degreeOf v (cubAK_Ahat.adjugate α β) ≤ 17 * e := by
  rw [Matrix.adjugate_apply]
  have h := cubAK_ht_degreeOf_det_le (cubAK_Ahat.updateRow β (Pi.single α 1)) v
    (fun a ↦ if a = β then 0 else e) fun a b ↦ by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · rw [MvPolynomial.degreeOf_one]
        · rw [MvPolynomial.degreeOf_zero]
      · exact he a b
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ β), Finset.card_univ,
    Fintype.card_fin]

/-- **Degree bounds of the adjugate**: `deg_z adj(Â)_{αβ} ≤ 17` and
`deg_{X_i} adj(Â)_{αβ} ≤ 34`. -/
theorem cubAK_degreeOf_adjugate (α β : Fin 18) :
    MvPolynomial.degreeOf 0 (cubAK_Ahat.adjugate α β) ≤ 17 ∧
      ∀ i : Fin 4, i ≠ 0 → MvPolynomial.degreeOf i (cubAK_Ahat.adjugate α β) ≤ 34 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simpa using cubAK_ht_degreeOf_adjugate_le 0 1
      (fun a b ↦ by simpa using cubAK_ht_degreeOf_Ahat 0 a b) α β
  · simpa using cubAK_ht_degreeOf_adjugate_le i 2
      (fun a b ↦ by simpa [hi] using cubAK_ht_degreeOf_Ahat i a b) α β

end Ising3D
