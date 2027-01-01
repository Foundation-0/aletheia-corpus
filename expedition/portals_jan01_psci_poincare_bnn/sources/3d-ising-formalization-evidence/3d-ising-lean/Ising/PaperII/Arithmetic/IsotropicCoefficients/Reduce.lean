import Ising.PaperII.Arithmetic.IsotropicCoefficients.Four
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Trace
import Ising.PaperII.Arithmetic.SpinReversal.Power

set_option autoImplicit false

/-!
# Paper II, stage P2O: exact reduction from four to three dimensions

Source: Appendix H of the paper, l.278-329 (`appendices/H-four-dimensional-model.tex`). At `K_4 =
0`, that is `y_4 = 1`:

* `p2O_reduce_box`: `Q_{abcℓ}^{(4)}(t, y_1, y_2, y_3, 1) = [Q_{abc}^{(3)}(t, y_1, y_2, y_3)]^ℓ`
  (H.29);
* `p2O_reduce_weights`, `p2O_reduce_C`: the shell weights and
  `C_n^{(4)}(y_1, y_2, y_3, 1) = C_n^{(3)}(y_1, y_2, y_3)` (H.30);
* `p2O_reduce_torus`: periodic boxes and the trace of `(2 + Z + Z⁻¹)^n` (H.31);
* `p2O_sum_fourth`: `a^{A,3}_{n,k_1,k_2,k_3} = Σ_{k_4} a^{A,4}_{n,k_1,k_2,k_3,k_4}` (H.32);
* `p2O_reduce_iso`, `p2O_reduce_series`: the isotropic specialization (H.33);
* `p2O_reduce_convergent`: the same for the convergent series (H.34);
* `p2O_reduce_pressure`: `ψ_{4D}(K, K, K, 0, h) = ψ_{3D}(y, h)` (H.35);
* `p2O_fourth_coupling`: the dependence on `K_4` (H.36).

The Kummer trace at `y_4 = 1` (H.28) is in `P2OTrace.lean`.
-/

open Polynomial Filter Topology
open scoped PowerSeries

namespace Ising3D

/-! ### Notation for three and four variables -/

/-- `(x_1, x_2, x_3)` followed by `x_4`. -/
theorem p2O_snoc {A : Type*} (x₁ x₂ x₃ x₄ : A) :
    (Fin.snoc (α := fun _ ↦ A) ![x₁, x₂, x₃] x₄ : Fin 4 → A) = ![x₁, x₂, x₃, x₄] := by
  funext i
  fin_cases i <;> rfl

/-- The specialization `y_4 = 1` written with the variables `y_1, y_2, y_3`. -/
theorem p2O_sp_eq (P : MvPolynomial (Fin 4) ℤ) :
    p2N_sp 3 P = p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 1,
      MvPolynomial.X 2, 1] P := by
  have h : (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 3) ℤ) MvPolynomial.X 1 :
      Fin 4 → MvPolynomial (Fin 3) ℤ) =
        ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1] := by
    funext i
    fin_cases i <;> rfl
  rw [p2N_sp, h]
  rfl

/-- The values of `(y_1, y_2, y_3, 1)` at a point. -/
theorem p2O_ev_vec {A : Type*} [CommRing A] (y : Fin 3 → A) :
    (fun i ↦ p2N_ev y ((![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1] :
      Fin 4 → MvPolynomial (Fin 3) ℤ) i)) = ![y 0, y 1, y 2, 1] := by
  funext i
  fin_cases i
  · exact p2O_ev_X y 0
  · exact p2O_ev_X y 1
  · exact p2O_ev_X y 2
  · exact map_one (MvPolynomial.aeval y)

/-- The torus polynomial depends only on the side lengths. -/
theorem p2O_QT_congr {d : ℕ} {N N' : Fin d → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (N' i)]
    (h : N = N') {R : Type*} [CommRing R] (t : R) (y : Fin d → R) :
    p2N_QT N t y = p2N_QT N' t y := by
  subst h
  rfl

/-! ### Boxes with plus boundary conditions (H.29, H.30) -/

/-- **(Appendix H l.278-283)** For the boxes with plus boundary conditions, in any commutative ring:
`Q_{abcℓ}^{(4)}(t, y_1, y_2, y_3, 1) = [Q_{abc}^{(3)}(t, y_1, y_2, y_3)]^ℓ`. -/
theorem p2O_reduce_box (a b c l : ℕ) {R : Type*} [CommRing R] (t y₁ y₂ y₃ : R) :
    p2N_QB (p2N_box ![a, b, c, l]) t ![y₁, y₂, y₃, 1] =
      p2N_QB (p2N_box ![a, b, c]) t ![y₁, y₂, y₃] ^ l := by
  have h1 : (fun i : Fin 3 ↦ (![a, b, c, l] : Fin 4 → ℕ) i.castSucc) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  have h := p2N_reduce_box (p2N_box ![a, b, c]) (Finset.Ico (0 : ℤ) (l : ℤ)) t ![y₁, y₂, y₃]
  rw [p2O_snoc, Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  rw [← h, p2N_box_eq_cyl, h1]
  rfl

/-- **(Appendix H l.284-287)** "The logarithmic derivative supplies a factor `ℓ`":
`H_m[Q_{abcℓ}^{(4)}](y_1, y_2, y_3, 1) = ℓ H_m[Q_{abc}^{(3)}]`; "so `(1 - z)^7 Σ_{ℓ ≥ 1} ℓ z^ℓ = z
(1 - z)^5`"; and this "recovers the cubic weights at cutoff `N + 2`": multiplying the weight `(-1)^r
binom(7, r)`, `r = N + 3 - a - b - c - ℓ`, of (eq:four-shell) by `ℓ` and summing over `ℓ ≥ 1` gives
the weight `(-1)^r binom(5, r)`, `r = N + 2 - a - b - c`, of the cubic formula if `a + b + c ≤ N +
2`, and zero otherwise. -/
theorem p2O_reduce_weights :
    (∀ a b c l m : ℕ,
      p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 1, MvPolynomial.X 2, 1]
          (p2B_H (p2N_QBX (p2N_box ![a, b, c, l])) m) =
        l * p2B_H (p2N_QBX (p2N_box ![a, b, c])) m) ∧
      (1 - PowerSeries.X : ℤ⟦X⟧) ^ 7 * (PowerSeries.mk fun l ↦ (l : ℤ)) =
        PowerSeries.X * (1 - PowerSeries.X) ^ 5 ∧
      ∀ N a b c : ℕ, ∑ l ∈ Finset.Icc 1 (N + 3 - (a + b + c)),
          (l : ℤ) * ((-1) ^ (N + 3 - (a + b + c + l)) *
            ((Nat.choose 7 (N + 3 - (a + b + c + l)) : ℕ) : ℤ)) =
        if a + b + c ≤ N + 2 then (-1) ^ (N + 2 - (a + b + c)) *
          ((Nat.choose 5 (N + 2 - (a + b + c)) : ℕ) : ℤ) else 0 := by
  refine ⟨fun a b c l m ↦ ?_, p2N_weight_series.2.2 3 (by norm_num), fun N a b c ↦ ?_⟩
  · have h1 : (fun i : Fin 3 ↦ (![a, b, c, l] : Fin 4 → ℕ) i.castSucc) = ![a, b, c] := by
      funext i
      fin_cases i <;> rfl
    have h := p2N_reduce_H_box (p2N_box ![a, b, c]) (Finset.Ico (0 : ℤ) (l : ℤ)) m
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast, p2O_sp_eq] at h
    rw [← h, p2N_box_eq_cyl, h1]
    rfl
  · have h := p2N_shell_weight (d := 3) (by norm_num) ((N : ℤ) + 2) ![(a : ℤ), b, c]
    have hs : ∑ i, (![(a : ℤ), b, c] : Fin 3 → ℤ) i = ((a + b + c : ℕ) : ℤ) := by
      rw [Fin.sum_univ_three]
      push_cast
      rfl
    have hs4 : ∀ z : ℤ, ∑ i, (Fin.snoc (α := fun _ ↦ ℤ) ![(a : ℤ), b, c] z : Fin 4 → ℤ) i =
        ((a + b + c : ℕ) : ℤ) + z := by
      intro z
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      rw [hs]
    have hL : ∑ z ∈ Finset.Icc 1 ((N : ℤ) + 2 + 1 - ∑ i, (![(a : ℤ), b, c] : Fin 3 → ℤ) i),
        z * p2J_shellWt 4 ((N : ℤ) + 2 + 1) (Fin.snoc (α := fun _ ↦ ℤ) ![(a : ℤ), b, c] z) =
        ∑ l ∈ Finset.Icc 1 (N + 3 - (a + b + c)),
          (l : ℤ) * ((-1) ^ (N + 3 - (a + b + c + l)) *
            ((Nat.choose 7 (N + 3 - (a + b + c + l)) : ℕ) : ℤ)) := by
      rw [hs]
      symm
      refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_Icc] at hl ⊢
        omega
      · exact fun l _ l' _ h ↦ by exact_mod_cast h
      · intro z hz
        rw [Finset.mem_Icc] at hz
        exact ⟨z.toNat, Finset.mem_Icc.2 (by omega), by omega⟩
      · intro l hl
        have h1 : ((N : ℤ) + 2 + 1 - (((a + b + c : ℕ) : ℤ) + l)).toNat =
            N + 3 - (a + b + c + l) := by omega
        rw [p2J_shellWt, hs4, h1]
    rw [← hL]
    refine h.trans ?_
    rw [hs]
    by_cases hle : a + b + c ≤ N + 2
    · have h1 : ((a + b + c : ℕ) : ℤ) ≤ (N : ℤ) + 2 := by exact_mod_cast hle
      have h2 : ((N : ℤ) + 2 - ((a + b + c : ℕ) : ℤ)).toNat = N + 2 - (a + b + c) := by omega
      rw [ite_eq_left h1, ite_eq_left hle, p2J_shellWt, hs, h2]
    · have h1 : ¬((a + b + c : ℕ) : ℤ) ≤ (N : ℤ) + 2 := fun h ↦ hle (by exact_mod_cast h)
      rw [ite_eq_right h1, ite_eq_right hle]

/-- **(Appendix H l.287-288)** "At every order we obtain `C_n^{(4)}(y_1, y_2, y_3, 1) =
C_n^{(3)}(y_1, y_2, y_3)`", in `ℤ[y_1, y_2, y_3]`, and the same for `G_m`, `m ≥ 1`. -/
theorem p2O_reduce_C :
    (∀ n : ℕ, p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 1,
        MvPolynomial.X 2, 1] (p2N_C 4 n) = p2N_C 3 n) ∧
      ∀ m : ℕ, 1 ≤ m → p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 1,
        MvPolynomial.X 2, 1] (p2N_G 4 m) = p2N_G 3 m := by
  constructor
  · intro n
    rw [← p2N_reduce_C 3 n, p2O_sp_eq]
  · intro m hm
    rw [← p2N_reduce_G 3 m hm, p2O_sp_eq]

/-! ### Periodic boxes (H.31) -/

/-- **(Appendix H l.290-296)** "For periodic boundary conditions, choose `a, b, c, ℓ > 2n` and put
`V_3 = abc`, `V_4 = ℓ V_3`" (the identities are proved for all sides `≥ 1`; the identification of
the normalized traces with `C_n` for sides `> 2n` is (eq:directional-C), `p2N_directional_C`). Over
`E = ℚ(y_1, y_2, y_3)`, `R(Z) = Q_{V_3}^{(3)}(Z, 𝐲)` "is a monic polynomial in the fugacity with
constant term one" (of degree `V_3`); "at `y_4 = 1` we have `Q_{V_4}^{(4)} = (Q_{V_3}^{(3)})^ℓ`";
"the trace of `(2 + Z + Z⁻¹)^n` is multiplied by `ℓ`, which cancels against the same factor in `2
V_4 = 2 ℓ V_3`". The class of `Z` in `E[Z]/(R^ℓ)` is a unit and `Z⁻¹` is its inverse. -/
theorem p2O_reduce_torus (a b c l : ℕ) [∀ i, NeZero (![a, b, c, l] i)] [∀ i, NeZero (![a, b, c] i)]
    (n : ℕ) (R : (p2N_E 3)[X]) (hR : R = p2N_QT ![a, b, c] X fun i ↦ C (p2N_yE 3 i)) :
    R.Monic ∧ R.natDegree = a * b * c ∧ R.coeff 0 = 1 ∧
      p2N_QT ![a, b, c, l] (X : (p2N_E 3)[X])
        (fun i ↦ C (![p2N_yE 3 0, p2N_yE 3 1, p2N_yE 3 2, 1] i)) = R ^ l ∧
      IsUnit (AdjoinRoot.root (R ^ l)) ∧ IsUnit (AdjoinRoot.root R) ∧
      Algebra.trace (p2N_E 3) (AdjoinRoot (R ^ l))
          ((2 + AdjoinRoot.root (R ^ l) + Ring.inverse (AdjoinRoot.root (R ^ l))) ^ n) =
        l * Algebra.trace (p2N_E 3) (AdjoinRoot R)
          ((2 + AdjoinRoot.root R + Ring.inverse (AdjoinRoot.root R)) ^ n) ∧
      (2 * ((a * b * c * l : ℕ) : p2N_E 3))⁻¹ *
          Algebra.trace (p2N_E 3) (AdjoinRoot (R ^ l))
            ((2 + AdjoinRoot.root (R ^ l) + Ring.inverse (AdjoinRoot.root (R ^ l))) ^ n) =
        (2 * ((a * b * c : ℕ) : p2N_E 3))⁻¹ * Algebra.trace (p2N_E 3) (AdjoinRoot R)
          ((2 + AdjoinRoot.root R + Ring.inverse (AdjoinRoot.root R)) ^ n) := by
  have hN : (fun i : Fin 3 ↦ (![a, b, c, l] : Fin 4 → ℕ) i.castSucc) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  have hl0 : NeZero l := (inferInstance : ∀ i, NeZero (![a, b, c, l] i)) 3
  have hprod : ∏ i, (![a, b, c] : Fin 3 → ℕ) i = a * b * c := by
    rw [Fin.prod_univ_three]
    rfl
  obtain ⟨h1, h2, h3, -⟩ := p2N_QT_reciprocal ![a, b, c] (p2N_yE 3)
  rw [← hR] at h1 h2 h3
  rw [hprod] at h2
  have h0 : R.coeff 0 ≠ 0 := by
    rw [h3]
    exact one_ne_zero
  have h0l : (R ^ l).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, h3, one_pow]
    exact one_ne_zero
  have hpow : p2N_QT ![a, b, c, l] (X : (p2N_E 3)[X])
      (fun i ↦ C (![p2N_yE 3 0, p2N_yE 3 1, p2N_yE 3 2, 1] i)) = R ^ l := by
    have h := p2N_reduce_torus ![a, b, c, l] (X : (p2N_E 3)[X]) fun i ↦ C (p2N_yE 3 i)
    have h4 : (Fin.snoc (α := fun _ ↦ (p2N_E 3)[X]) (fun i ↦ C (p2N_yE 3 i)) 1 :
        Fin 4 → (p2N_E 3)[X]) = fun i ↦ C (![p2N_yE 3 0, p2N_yE 3 1, p2N_yE 3 2, 1] i) := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact C_1.symm
    rw [h4] at h
    rw [h, hR]
    exact congrArg (· ^ l) (p2O_QT_congr hN _ _)
  have htr : ∀ f : (p2N_E 3)[X], f.coeff 0 ≠ 0 →
      p2N_lau f ((2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ n) =
        (2 + AdjoinRoot.root f + Ring.inverse (AdjoinRoot.root f)) ^ n := by
    intro f hf
    obtain ⟨-, ⟨φ, hφ⟩, hp, hneg⟩ := p2N_lau_spec f hf
    have h5 : φ (LaurentPolynomial.T 1) = AdjoinRoot.root f := by
      rw [hφ, ← toLaurent_X, hp, AdjoinRoot.mk_X]
    have h6 : φ (LaurentPolynomial.T (-1)) = Ring.inverse (AdjoinRoot.root f) := by
      have h := hneg 1
      rw [pow_one, Nat.cast_one] at h
      rw [hφ, h]
    rw [← hφ, map_pow, map_add, map_add, map_ofNat, h5, h6]
  have hlem := (p2N_lem_power l R h1 h0
    ((2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ n)).1
  rw [htr _ h0, htr _ h0l] at hlem
  refine ⟨h1, h2, h3, hpow, (p2N_lau_spec _ h0l).1, (p2N_lau_spec _ h0).1, hlem, ?_⟩
  have hl1 : ((l : ℕ) : p2N_E 3) ≠ 0 := Nat.cast_ne_zero.2 hl0.out
  rw [hlem, Nat.cast_mul, ← mul_assoc, ← mul_assoc (2 : p2N_E 3), mul_inv,
    mul_assoc _ _ (l : p2N_E 3), inv_mul_cancel₀ hl1, mul_one]

/-! ### The coefficient arrays (H.32, H.33) -/

/-- **(Appendix H l.298-305)** "Setting `y_4 = 1` sums the coefficients over the fourth exponent":
`a^{A,3}_{n,k_1,k_2,k_3} = Σ_{k_4=0}^n a^{A,4}_{n,k_1,k_2,k_3,k_4}` for all `n`, `k_i`. "The
summands in this identity are the balanced residues": for `1 ≤ n ≤ N` and `k_i ≤ n` they are
`bal_{R_n}(b^A_{n,𝐤})`. -/
theorem p2O_sum_fourth (n : ℕ) (k₁ k₂ k₃ : ℕ) :
    p2O_arr 3 n ![k₁, k₂, k₃] = ∑ k₄ ∈ Finset.range (n + 1), p2O_arr 4 n ![k₁, k₂, k₃, k₄] ∧
      ∀ N : ℕ, 1 ≤ n → n ≤ N → k₁ ≤ n → k₂ ≤ n → k₃ ≤ n →
        p2O_arr 3 n ![k₁, k₂, k₃] = ∑ k₄ ∈ Finset.range (n + 1),
          exAA_bal (2 ^ (9 * n)) (p2O_bA n N ![k₁, k₂, k₃, k₄]) := by
  have hsum : p2O_arr 3 n ![k₁, k₂, k₃] =
      ∑ k₄ ∈ Finset.range (n + 1), p2O_arr 4 n ![k₁, k₂, k₃, k₄] := by
    classical
    have h1 := p2O_reduce_C.1 n
    rw [p2O_C_expansion_eval] at h1
    have h2 : ∀ k : Fin 4 → ℕ, ((p2O_arr 4 n k : ℤ) : MvPolynomial (Fin 3) ℤ) *
        ∏ i, (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1] :
          Fin 4 → MvPolynomial (Fin 3) ℤ) i ^ k i =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k 0, k 1, k 2])
          (p2O_arr 4 n k) := by
      intro k
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
        Fin.prod_univ_three, Fin.prod_univ_four]
      simp
    simp only [h2] at h1
    rw [p2O_arr, ← h1, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
    by_cases hk : k₁ ≤ n ∧ k₂ ≤ n ∧ k₃ ≤ n
    · rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ k 3) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hk
        exact hk.1 3
      · intro k hk k' hk' h
        rw [Finset.mem_filter] at hk hk'
        have h3 := hk.2.trans hk'.2.symm
        funext i
        fin_cases i
        · exact congrFun h3 0
        · exact congrFun h3 1
        · exact congrFun h3 2
        · exact h
      · intro k₄ hk₄
        refine ⟨![k₁, k₂, k₃, k₄], Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩, rfl⟩
        · rw [Finset.mem_range] at hk₄ ⊢
          fin_cases i
          · exact Nat.lt_succ_of_le hk.1
          · exact Nat.lt_succ_of_le hk.2.1
          · exact Nat.lt_succ_of_le hk.2.2
          · exact hk₄
        · rfl
      · intro k hk
        rw [Finset.mem_filter] at hk
        congr 1
        funext i
        fin_cases i
        · exact congrFun hk.2 0
        · exact congrFun hk.2 1
        · exact congrFun hk.2 2
        · rfl
    · have h3 : ∀ k₄, p2O_arr 4 n ![k₁, k₂, k₃, k₄] = 0 := fun k₄ ↦ by
        refine (p2O_C_expansion 4 n).1 _ ?_
        by_contra hcon
        push Not at hcon
        exact hk ⟨hcon 0, hcon 1, hcon 2⟩
      rw [Finset.sum_eq_zero fun k₄ _ ↦ h3 k₄]
      refine Finset.sum_eq_zero fun k hk' ↦ ?_
      rw [Fintype.mem_piFinset] at hk'
      refine ite_eq_right fun h ↦ hk ?_
      have h4 := fun i ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk' i))
      have h5 : k 0 = k₁ := congrFun h 0
      have h6 : k 1 = k₂ := congrFun h 1
      have h7 : k 2 = k₃ := congrFun h 2
      exact ⟨h5 ▸ h4 0, h6 ▸ h4 1, h7 ▸ h4 2⟩
  refine ⟨hsum, fun N hn hN h1 h2 h3 ↦ ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun k₄ hk₄ ↦ ?_
  refine (p2O_pack_aniso n N hn hN _ fun i ↦ ?_).1
  rw [Finset.mem_range] at hk₄
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact Nat.lt_succ_iff.1 hk₄

/-- **(Appendix H l.305-315)** "On setting `y_1 = y_2 = y_3 = y` we find
`(1 - y)^n B_n(y) = Σ_{𝐤 ∈ {0,…,n}⁴} a^{A,4}_{n,𝐤} y^{k_1+k_2+k_3}`", and
`C_n^{(4)}(y, y, y, 1) = (1 - y)^n B_n(y)`, in `ℤ[y]`, for `n ≥ 1`; `B_n = exAE_B n` is the cubic
polynomial. -/
theorem p2O_reduce_iso (n : ℕ) (hn : 1 ≤ n) :
    p2N_ev ![(X : ℤ[X]), X, X, 1] (p2N_C 4 n) = (1 - X) ^ n * exAE_B n ∧
      (1 - X) ^ n * exAE_B n = ∑ k ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1),
        C (p2O_arr 4 n k) * X ^ (k 0 + k 1 + k 2) := by
  have h1 : p2N_ev ![(X : ℤ[X]), X, X, 1] (p2N_C 4 n) = (1 - X) ^ n * exAE_B n := by
    rw [← p2N_diagonal n hn, ← p2O_reduce_C.1 n]
    rw [p2O_ev_ev, p2O_ev_vec]
  refine ⟨h1, ?_⟩
  rw [← h1, p2O_C_expansion_eval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_four, eq_intCast]
  change _ * (X ^ k 0 * X ^ k 1 * X ^ k 2 * 1 ^ k 3) = _
  rw [one_pow, mul_one, pow_add, pow_add]

/-- `C_n^{(4)}(y, y, y, 1) = (1 - y)^n B_n(y)` at a real number `y`. -/
theorem p2O_reduce_value (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    p2N_ev ![y, y, y, 1] (p2N_C 4 n) = (1 - y) ^ n * aeval y (exAE_B n) := by
  have h := congrArg (aeval y) (p2O_reduce_iso n hn).1
  rw [map_mul, map_pow, map_sub, map_one, aeval_X] at h
  rw [← h]
  have h1 := p2O_ev_hom (aeval y : ℤ[X] →ₐ[ℤ] ℝ).toRingHom ![(X : ℤ[X]), X, X, 1] (p2N_C 4 n)
  refine Eq.trans ?_ h1.symm
  congr 2
  funext i
  fin_cases i
  · exact (aeval_X y).symm
  · exact (aeval_X y).symm
  · exact (aeval_X y).symm
  · exact (map_one _).symm

/-- **(Appendix H l.313-316)** "This also identifies the formal series after the reduction": `𝓕_4(η,
y, y, y, 1) = 𝓕((1 - y) η, y)`, and `𝓑_4(η, y, y, y, 1) = 𝓑((1 - y) η, y)`, formal series in `η`
over `ℚ[y]`; `𝓕 = p2C_Fser`, `𝓑 = p2C_Bser` are the cubic series. -/
theorem p2O_reduce_series :
    PowerSeries.map (MvPolynomial.aeval (R := ℚ) ![(X : ℚ[X]), X, X, 1]).toRingHom (p2N_F 4) =
        PowerSeries.rescale (1 - X : ℚ[X]) p2C_Fser ∧
      PowerSeries.map (MvPolynomial.aeval (R := ℚ) ![(X : ℚ[X]), X, X, 1]).toRingHom (p2N_B 4) =
        PowerSeries.rescale (1 - X : ℚ[X]) p2C_Bser := by
  have key : ∀ n : ℕ, 1 ≤ n → MvPolynomial.aeval (R := ℚ) ![(X : ℚ[X]), X, X, 1]
      (p2N_toQ 4 (p2N_C 4 n)) = (1 - X) ^ n * (exAE_B n).map (Int.castRingHom ℚ) := by
    intro n hn
    have h1 := congrArg (mapRingHom (Int.castRingHom ℚ)) (p2O_reduce_iso n hn).1
    rw [p2O_ev_hom] at h1
    have h2 : (fun i ↦ (mapRingHom (Int.castRingHom ℚ))
        ((![(X : ℤ[X]), X, X, 1] : Fin 4 → ℤ[X]) i)) =
        ![(X : ℚ[X]), X, X, 1] := by
      funext i
      fin_cases i
      · exact map_X _
      · exact map_X _
      · exact map_X _
      · exact map_one _
    rw [h2] at h1
    rw [p2O_aeval_toQ, h1]
    simp
  constructor
  · refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, p2N_F, p2C_Fser, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h0 : n ≠ 0 := hn.ne'
      simp only [h0, ↓reduceIte]
      change MvPolynomial.aeval ![(X : ℚ[X]), X, X, 1] ((n : ℚ)⁻¹ • p2N_toQ 4 (p2N_C 4 n)) = _
      rw [map_smul, key n hn, mul_smul_comm]
  · refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, (p2N_F_coeff.{0} 4 n).2.1, p2C_Bser,
      PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(p2N_F_coeff.{0} 4 0).2.2]
      simp
    · have h0 : n ≠ 0 := hn.ne'
      simp only [h0, ↓reduceIte]
      exact key n hn

/-! ### Convergence (H.34) -/

/-- **(Appendix H l.318-321)** "For `0 < y ≤ 1` the series converge absolutely on `|η| < 1/4`": the
series `𝓕_4(η, y, y, y, 1) = Σ_{n ≥ 1} C_n^{(4)}(y, y, y, 1) η^n/n` and `𝓑_4 = Σ_{n ≥ 1} C_n^{(4)}
η^n`, and the cubic series at `ξ = (1 - y) η`; there `𝓕_4(η, y, y, y, 1) = 𝓕((1 - y) η, y)`, and
"applying `η ∂_η` recovers the corresponding identity for `𝓑_4` in this disk". "For `𝓕_4` the
uniform remainder estimate extends the equality to `η = 1/4`": at `η = 1/4` both series for `𝓕`
converge absolutely and are equal. The sums over `n ≥ 1` are written with `n + 1`, `n ≥ 0`. -/
theorem p2O_reduce_convergent (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ η : ℂ, ‖η‖ < 1 / 4 →
      (Summable fun n : ℕ ↦
        ‖((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) * η ^ (n + 1)‖) ∧
      (Summable fun n : ℕ ↦
        ‖((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) * η ^ (n + 1)‖) ∧
      (Summable fun n : ℕ ↦ ‖((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) *
        ((1 - (y : ℂ)) * η) ^ (n + 1)‖) ∧
      (Summable fun n : ℕ ↦
        ‖((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) * ((1 - (y : ℂ)) * η) ^ (n + 1)‖) ∧
      ∑' n : ℕ, ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) *
          η ^ (n + 1) =
        ∑' n : ℕ, ((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) *
          ((1 - (y : ℂ)) * η) ^ (n + 1) ∧
      ∑' n : ℕ, ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) * η ^ (n + 1) =
        ∑' n : ℕ, ((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) * ((1 - (y : ℂ)) * η) ^ (n + 1) ∧
      η * deriv (fun x : ℂ ↦ ∑' n : ℕ, ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) /
          ((n + 1 : ℕ) : ℂ) * x ^ (n + 1)) η =
        ∑' n : ℕ, ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) * η ^ (n + 1)) ∧
    (Summable fun n : ℕ ↦
      |p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) * (1 / 4) ^ (n + 1)|) ∧
    (Summable fun n : ℕ ↦
      |aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) * ((1 - y) * (1 / 4)) ^ (n + 1)|) ∧
    ∑' n : ℕ, p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) * (1 / 4) ^ (n + 1) =
      ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) * ((1 - y) * (1 / 4)) ^ (n + 1) := by
  have hy4 : ∀ i, (![y, y, y, 1] : Fin 4 → ℝ) i ∈ Set.Ioc (0 : ℝ) 1 := by
    intro i
    fin_cases i
    · exact hy
    · exact hy
    · exact hy
    · exact ⟨one_pos, le_rfl⟩
  have hval : ∀ n : ℕ, p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) =
      (1 - y) ^ (n + 1) * aeval y (exAE_B (n + 1)) := fun n ↦
    p2O_reduce_value y (n + 1) (by omega)
  obtain ⟨h1, h2, -, h3⟩ := p2N_series_analytic ![y, y, y, 1] hy4
  -- the sums over `n + 1`
  have hF : (fun x : ℂ ↦ ∑' n : ℕ, ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) /
      ((n + 1 : ℕ) : ℂ) * x ^ (n + 1)) = p2N_Fan ![y, y, y, 1] := by
    funext x
    exact (p2O_tsum_shift (fun n : ℕ ↦
      ((p2N_ev ![y, y, y, 1] (p2N_C 4 n) : ℝ) : ℂ) / (n : ℂ) * x ^ n) (by simp)).symm
  have hB : ∀ x : ℂ, ∑' n : ℕ, ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) *
      x ^ (n + 1) = p2N_Ban ![y, y, y, 1] x := fun x ↦
    (p2O_tsum_shift (fun n : ℕ ↦ ((p2N_ev ![y, y, y, 1] (p2N_C 4 n) : ℝ) : ℂ) * x ^ n) (by
      rw [(p2N_F_coeff.{0} 4 0).2.2]
      simp)).symm
  -- the terms agree
  have k1 : ∀ (η : ℂ) (n : ℕ), ((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) *
      ((1 - (y : ℂ)) * η) ^ (n + 1) =
        ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ) * η ^ (n + 1) := by
    intro η n
    rw [hval n, mul_pow]
    push_cast
    ring
  have k2 : ∀ (η : ℂ) (n : ℕ), ((aeval y (exAE_B (n + 1)) : ℝ) : ℂ) *
      ((1 - (y : ℂ)) * η) ^ (n + 1) =
        ((p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) : ℝ) : ℂ) * η ^ (n + 1) := by
    intro η n
    rw [hval n, mul_pow]
    push_cast
    ring
  have k3 : ∀ n : ℕ, aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
      ((1 - y) * (1 / 4)) ^ (n + 1) =
        p2N_ev ![y, y, y, 1] (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) * (1 / 4) ^ (n + 1) := by
    intro n
    rw [hval n, mul_pow]
    ring
  have s3 := (summable_nat_add_iff (f := fun n : ℕ ↦
    |p2N_ev ![y, y, y, 1] (p2N_C 4 n) / (n : ℝ) * (1 / 4) ^ n|) 1).2 h3
  refine ⟨fun η hη ↦ ?_, s3, by simpa only [k3] using s3, tsum_congr fun n ↦ (k3 n).symm⟩
  obtain ⟨s1, s2, hd⟩ := h1 η hη
  have s1' := (summable_nat_add_iff (f := fun n : ℕ ↦
    ‖((p2N_ev ![y, y, y, 1] (p2N_C 4 n) : ℝ) : ℂ) / (n : ℂ) * η ^ n‖) 1).2 s1
  have s2' := (summable_nat_add_iff (f := fun n : ℕ ↦
    ‖((p2N_ev ![y, y, y, 1] (p2N_C 4 n) : ℝ) : ℂ) * η ^ n‖) 1).2 s2
  refine ⟨s1', s2', by simpa only [k1 η] using s1', by simpa only [k2 η] using s2',
    tsum_congr fun n ↦ (k1 η n).symm, tsum_congr fun n ↦ (k2 η n).symm, ?_⟩
  rw [hF, hB]
  exact hd

/-! ### The pressure at `K_4 = 0` (H.35) and near it (H.36) -/

/-- **(Appendix H l.321-326)** For `K ≥ 0`, `y = e^{-4K}` and every real `h`: `ψ_{4D}(K, K, K, 0, h)
= log(2 cosh h) - ¾ log y - 𝓕((1 - y)/(4 cosh² h), y) = ψ_{3D}(y, h)`, where `𝓕(ξ, y) = Σ_{n ≥ 1}
B_n(y) ξ^n/n` converges absolutely and `ψ_{3D}(y, h) = p2D_psi y h` is the pressure of the cubic
model. The limit `p2N_psi` exists at these couplings: first clause of `p2O_pressure_four`
(`p2N_psi_tendsto` at `d = 4`). -/
theorem p2O_reduce_pressure (K : ℝ) (hK : 0 ≤ K) (h y : ℝ) (hy : y = Real.exp (-4 * K)) :
    (Summable fun n : ℕ ↦ |aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1)|) ∧
      p2N_psi ![K, K, K, 0] h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
        ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
          ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1) ∧
      p2N_psi ![K, K, K, 0] h = p2D_psi y h := by
  have hy01 : y ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [hy]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hK4 : ∀ i, 0 ≤ (![K, K, K, 0] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i
    · exact hK
    · exact hK
    · exact hK
    · exact le_rfl
  have hyK : p2N_y ![K, K, K, 0] = ![y, y, y, 1] := by
    funext i
    rw [p2N_y]
    fin_cases i
    · exact hy.symm
    · exact hy.symm
    · exact hy.symm
    · change Real.exp (-4 * 0) = 1
      rw [mul_zero, Real.exp_zero]
  obtain ⟨-, -, h1, h2, -⟩ := p2O_pressure_four ![K, K, K, 0] hK4 h
  have key : ∀ n : ℕ, p2N_ev (p2N_y ![K, K, K, 0]) (p2N_C 4 (n + 1)) / ((n + 1 : ℕ) : ℝ) *
      p2N_eta h ^ (n + 1) = aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℝ) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1) := by
    intro n
    rw [hyK, p2O_reduce_value y (n + 1) (by omega), p2N_eta, div_pow, div_pow, one_pow]
    ring
  simp only [key] at h1 h2
  have hlog : 1 / 4 * Real.log (∏ i, p2N_y ![K, K, K, 0] i) = 3 / 4 * Real.log y := by
    rw [hyK, Fin.prod_univ_four]
    change 1 / 4 * Real.log (y * y * y * 1) = _
    rw [mul_one, show y * y * y = y ^ 3 by ring, Real.log_pow]
    push_cast
    ring
  rw [hlog] at h2
  refine ⟨h1, h2, ?_⟩
  have h3 := p2N_reduce_pressure (fun _ : Fin 3 ↦ K) (fun _ ↦ hK) h
  have h4 : (Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 3 ↦ K) 0 : Fin 4 → ℝ) = ![K, K, K, 0] := by
    funext i
    fin_cases i <;> rfl
  have h5 : p2D_K y = K := by
    rw [p2D_K, hy, Real.log_exp]
    ring
  rw [h4] at h3
  rw [h3, p2N_psi_three, p2D_psi, h5]

/-- **(Appendix H l.326-329)** "Each torus has `V` edges parallel to the fourth axis. Their
interaction changes the pressure by at most `K_4`, so the reduction is continuous in `K_4` at zero,
also at zero magnetic field": for `K_1, K_2, K_3 ≥ 0`, `K_4 ≥ 0` and every real `h`, `|log Z_V(𝐊,
K_4) - log Z_V(𝐊, 0)| ≤ V K_4` on every torus, `|ψ_{4D}(𝐊, K_4, h) - ψ_{4D}(𝐊, 0, h)| ≤ K_4`, and
`ψ_{4D}(𝐊, K_4, h) → ψ_{4D}(𝐊, 0, h) = ψ_{3D}(𝐊, h)` as `K_4 → 0`, `K_4 ≥ 0`, where `ψ_{3D}` is the
library's `pressure`. The limit `p2N_psi` exists for all `K_i ≥ 0`: first clause of
`p2O_pressure_four` (`p2N_psi_tendsto` at `d = 4`). -/
theorem p2O_fourth_coupling (K₁ K₂ K₃ : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (h₃ : 0 ≤ K₃) (h : ℝ) :
    (∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)],
      (Finset.univ.filter fun b : p2A_TorusSite N × Fin 4 ↦ b.2 = 3).card = ∏ i, N i ∧
      ∀ K₄ : ℝ, 0 ≤ K₄ → |Real.log (p2N_ZT N ![K₁, K₂, K₃, K₄] h) -
        Real.log (p2N_ZT N ![K₁, K₂, K₃, 0] h)| ≤ ((∏ i, N i : ℕ) : ℝ) * K₄) ∧
      (∀ K₄ : ℝ, 0 ≤ K₄ →
        |p2N_psi ![K₁, K₂, K₃, K₄] h - p2N_psi ![K₁, K₂, K₃, 0] h| ≤ K₄) ∧
      Tendsto (fun K₄ : ℝ ↦ p2N_psi ![K₁, K₂, K₃, K₄] h) (𝓝[Set.Ici 0] 0)
        (𝓝 (p2N_psi ![K₁, K₂, K₃, 0] h)) ∧
      p2N_psi ![K₁, K₂, K₃, 0] h = pressure ![K₁, K₂, K₃] h := by
  have hK3 : ∀ i, 0 ≤ (![K₁, K₂, K₃] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  have h0 := p2N_reduce_pressure ![K₁, K₂, K₃] hK3 h
  rw [p2O_snoc] at h0
  have hdiff : ∀ K₄ : ℝ, 0 ≤ K₄ →
      |p2N_psi ![K₁, K₂, K₃, K₄] h - p2N_psi ![K₁, K₂, K₃, 0] h| ≤ K₄ := by
    intro K₄ hK₄
    have h1 := p2N_pressure_difference ![K₁, K₂, K₃] hK3 K₄ hK₄ h
    rwa [p2O_snoc, ← h0] at h1
  refine ⟨fun N _ ↦ ⟨?_, fun K₄ hK₄ ↦ ?_⟩, hdiff, ?_, h0.trans (p2N_psi_three _ h)⟩
  · have h1 : (Finset.univ.filter fun b : p2A_TorusSite N × Fin 4 ↦ b.2 = 3) =
        (Finset.univ : Finset (p2A_TorusSite N)) ×ˢ {3} := by
      ext b
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      simp
    rw [h1, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ,
      Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)
  · have h1 := p2N_finite_difference N ![K₁, K₂, K₃] K₄ h hK₄
    rwa [p2O_snoc, p2O_snoc] at h1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun K₄ : ℝ ↦ K₄) (𝓝[Set.Ici 0] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with K₄ hK₄
    rw [Real.norm_eq_abs]
    exact hdiff K₄ hK₄

end Ising3D
