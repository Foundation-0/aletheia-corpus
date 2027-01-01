import Ising.PaperII.MagneticField.ModularRecovery.Transform
import Ising.PaperII.Automata.AffineSums.AffSum

/-!
# Stage ExAJ: the magnetic transform as a bounded affine sum of products of arrays

Source: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex l.867
(inventory entry J79, last sentences): "The array of binomial coefficients has rational
generating function `1/(1 - U(1 + V))`, and `C_{M,m}` is a difference of its affine pullbacks.
The constraints on the summation indices `m, k` are affine, with both bounded by `n + j`. Hence
the multi-input affine summation argument [...], applied to (field:magnetic-transform), proves
the stated automaticity of `b*`."

This file puts the division-free magnetic transform into the form consumed by the automata
machinery of stage ExAD (it is the input of stage ExAN, which proves clause (d) of Theorem
field:transform; no automaton is built here).

* `exAJ_bstar_affine`: for `n ≥ 1` and every `j`,
  `b*_{n,j} = (-1)^{n+1} (Σ_{n ≤ k ≤ m ≤ n+j} binom(2(n+j)-1, n+j-m) binom(k-1, n-1) a_{m,k}
  - Σ_{n ≤ k ≤ m ≤ n+j-1} binom(2(n+j)-1, n+j-m-1) binom(k-1, n-1) a_{m,k})`: an explicit finite
  integer combination of the `a_{m,k}` whose coefficients are products of two binomial
  coefficients at affine arguments (`exAJ_bstar_affine_cast`: the same in any commutative ring);
* `exAJ_relA`, `exAJ_relB`: the two affine relations on `(n, j, m, k) ∈ ℕ^{2+2}`
  (`1 ≤ n ≤ k ≤ m ≤ n + j`, and the same with `m + 1 ≤ n + j`); `exAJ_formA`, `exAJ_formB`: the
  affine argument forms; `exAJ_binZ`, `exAJ_aZ`: the binomial array and the array `a` on `ℤ²`
  (zero outside `ℕ²`), `exAJ_G`: the three factors;
* `exAJ_bstar_affSum`: for ALL `(n, j) ∈ ℕ²` and the paper's array "extended by zero at `n = 0`
  and `j > 2n`" (`exAJ_bstarExt`),
  `b*_{n,j} = (-1)^{n+1} (exAD_affSum relA (∏ G ∘ formA) - exAD_affSum relB (∏ G ∘ formB))`
  in any commutative ring, exactly the shape of `exAD_prodArgSys_gen`;
* `exAJ_relA_bound`, `exAJ_relB_bound`: the summed indices satisfy `m, k ≤ 1 · (1 + n + j)`;
  `exAJ_formA_bound`, `exAJ_formB_bound`: on the relations all arguments lie in
  `[0, 2 (1 + n + j)]`.

Nothing is evaluated at numerals.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The explicit finite integer combination -/

/-- **The magnetic transform as a difference of two sums of products** (tex l.850-853, l.867).
For `n ≥ 1` and every `j ≥ 0`, with `C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)` written
out (the second binomial is absent for `m = M`):
`b*_{n,j} = (-1)^{n+1} (Σ_{m=n}^{n+j} Σ_{k=n}^{m} binom(2(n+j)-1, n+j-m) binom(k-1, n-1) a_{m,k}
- Σ_{m=n}^{n+j-1} Σ_{k=n}^{m} binom(2(n+j)-1, n+j-m-1) binom(k-1, n-1) a_{m,k})`.
All natural-number subtractions are exact on the index ranges. -/
theorem exAJ_bstar_affine (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    exAJ_bstar n j = (-1) ^ (n + 1) *
      (∑ m ∈ Finset.Icc n (n + j), ∑ k ∈ Finset.Icc n m,
          (Nat.choose (2 * (n + j) - 1) (n + j - m) : ℤ) *
            (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k -
        ∑ m ∈ Finset.Icc n (n + j - 1), ∑ k ∈ Finset.Icc n m,
          (Nat.choose (2 * (n + j) - 1) (n + j - m - 1) : ℤ) *
            (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k) := by
  rw [exAJ_magnetic n hn j]
  congr 1
  have h1 : ∑ m ∈ Finset.Icc n (n + j), exAA_CMm (n + j) m *
        ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k =
      ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j) - 1) (n + j - m) : ℤ) *
          ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k -
        ∑ m ∈ Finset.Icc n (n + j),
          (if m < n + j then (Nat.choose (2 * (n + j) - 1) (n + j - m - 1) : ℤ) else 0) *
            ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [exAA_CMm_of_le (n + j) m (Finset.mem_Icc.1 hm).2, sub_mul]
  have h2 : ∑ m ∈ Finset.Icc n (n + j),
        (if m < n + j then (Nat.choose (2 * (n + j) - 1) (n + j - m - 1) : ℤ) else 0) *
          ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k =
      ∑ m ∈ Finset.Icc n (n + j - 1), (Nat.choose (2 * (n + j) - 1) (n + j - m - 1) : ℤ) *
          ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k := by
    have hsub : Finset.Icc n (n + j - 1) ⊆ Finset.Icc n (n + j) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm ⊢
      omega
    rw [← Finset.sum_subset hsub fun m hm hm2 ↦ ?_]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      simp only [show m < n + j by omega, ↓reduceIte]
    · rw [Finset.mem_Icc] at hm hm2
      simp only [show ¬ m < n + j by omega, ↓reduceIte, zero_mul]
  rw [h1, h2]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]

/-- The explicit finite combination of `exAJ_bstar_affine` in any commutative ring `R` (for the
residues modulo `2^p`: `R = ZMod (2^p)`). -/
theorem exAJ_bstar_affine_cast (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    ((exAJ_bstar n j : ℤ) : R) = (-1) ^ (n + 1) *
      (∑ m ∈ Finset.Icc n (n + j), ∑ k ∈ Finset.Icc n m,
          (Nat.choose (2 * (n + j) - 1) (n + j - m) : R) *
            (Nat.choose (k - 1) (n - 1) : R) * ((exAI_a m k : ℤ) : R) -
        ∑ m ∈ Finset.Icc n (n + j - 1), ∑ k ∈ Finset.Icc n m,
          (Nat.choose (2 * (n + j) - 1) (n + j - m - 1) : R) *
            (Nat.choose (k - 1) (n - 1) : R) * ((exAI_a m k : ℤ) : R)) := by
  rw [exAJ_bstar_affine n hn j]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_sum,
    Int.cast_natCast]

/-! ### Regrouping a triangular double sum as a sum over a fibre -/

/-- A triangular double sum `Σ_{m=n}^{N} Σ_{k=n}^{m} f(m, k)` is the (finite) sum of `f` over the
set of pairs `x = (m, k) ∈ ℕ²` with `n ≤ k ≤ m ≤ N`. -/
theorem exAJ_sum_Icc_eq_finsum {R : Type*} [AddCommMonoid R] (n N : ℕ) (f : ℕ → ℕ → R) :
    ∑ m ∈ Finset.Icc n N, ∑ k ∈ Finset.Icc n m, f m k =
      ∑ᶠ x ∈ {x : Fin 2 → ℕ | n ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ N}, f (x 0) (x 1) := by
  classical
  have hset : {x : Fin 2 → ℕ | n ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ N} =
      ↑(((Finset.Icc n N).sigma fun m ↦ Finset.Icc n m).image
        fun p : (_ : ℕ) × ℕ ↦ (![p.1, p.2] : Fin 2 → ℕ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_sigma, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨x 0, x 1⟩, ⟨⟨le_trans h1 h2, h3⟩, h1, h2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨p, ⟨⟨_, h2⟩, h3, h4⟩, rfl⟩
      exact ⟨h3, h4, h2⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_image, Finset.sum_sigma]
  · rfl
  · rintro ⟨m, k⟩ _ ⟨m2, k2⟩ _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    subst h0 h1
    rfl

/-! ### The affine relations, the argument forms and the arrays -/

/-- The entries of a tuple `(n, x) ∈ ℕ^{2+2}`: `(n, j, m, k) = (n 0, n 1, x 0, x 1)`. -/
theorem exAJ_append_apply (n x : Fin 2 → ℕ) :
    (Fin.append n x) 0 = n 0 ∧ (Fin.append n x) 1 = n 1 ∧
      (Fin.append n x) 2 = x 0 ∧ (Fin.append n x) 3 = x 1 :=
  ⟨Fin.append_left n x 0, Fin.append_left n x 1, Fin.append_right n x 0,
    Fin.append_right n x 1⟩

/-- The affine relation `1 ≤ n ≤ k ≤ m ≤ n + j` on `(n, j, m, k) ∈ ℕ^{2+2}`: the index range of
the first sum of the magnetic transform (retained indices `n, j`; summed indices `m, k`). -/
def exAJ_relA : cubAM_AffRel (2 + 2) :=
  .inter (.nonneg (cubAM_formAdd (cubAM_formCoord 0) (cubAM_formConst (-1))))
    (.inter (.nonneg (cubAM_formAdd (cubAM_formCoord 3) (cubAM_formSmul (-1) (cubAM_formCoord 0))))
      (.inter
        (.nonneg (cubAM_formAdd (cubAM_formCoord 2) (cubAM_formSmul (-1) (cubAM_formCoord 3))))
        (.nonneg (cubAM_formAdd (cubAM_formAdd (cubAM_formCoord 0) (cubAM_formCoord 1))
          (cubAM_formSmul (-1) (cubAM_formCoord 2))))))

/-- The affine relation `1 ≤ n ≤ k ≤ m`, `m + 1 ≤ n + j` on `(n, j, m, k) ∈ ℕ^{2+2}`: the index
range of the second sum of the magnetic transform. -/
def exAJ_relB : cubAM_AffRel (2 + 2) :=
  .inter exAJ_relA
    (.nonneg (cubAM_formAdd (cubAM_formAdd (cubAM_formCoord 0) (cubAM_formCoord 1))
      (cubAM_formAdd (cubAM_formSmul (-1) (cubAM_formCoord 2)) (cubAM_formConst (-1)))))

/-- The relation `exAJ_relA` holds at `z = (n, j, m, k)` iff `1 ≤ n ≤ k ≤ m ≤ n + j`. -/
theorem exAJ_holds_relA (z : Fin (2 + 2) → ℕ) :
    cubAM_Holds exAJ_relA z ↔ 1 ≤ z 0 ∧ z 0 ≤ z 3 ∧ z 3 ≤ z 2 ∧ z 2 ≤ z 0 + z 1 := by
  simp only [exAJ_relA, cubAM_Holds, cubAM_formEval_add, cubAM_formEval_coord,
    cubAM_formEval_const, cubAM_formEval_smul]
  omega

/-- The relation `exAJ_relB` holds at `z = (n, j, m, k)` iff `1 ≤ n ≤ k ≤ m` and
`m + 1 ≤ n + j`. -/
theorem exAJ_holds_relB (z : Fin (2 + 2) → ℕ) :
    cubAM_Holds exAJ_relB z ↔ 1 ≤ z 0 ∧ z 0 ≤ z 3 ∧ z 3 ≤ z 2 ∧ z 2 + 1 ≤ z 0 + z 1 := by
  rw [exAJ_relB, cubAM_Holds, exAJ_holds_relA]
  simp only [cubAM_Holds, cubAM_formEval_add, cubAM_formEval_coord, cubAM_formEval_const,
    cubAM_formEval_smul]
  omega

/-- The affine arguments of the three factors of the first sum at `z = (n, j, m, k)`:
`(2n + 2j - 1, n + j - m)` for the first binomial coefficient, `(k - 1, n - 1)` for the second,
`(m, k)` for the array `a`. -/
def exAJ_formA (i : Fin 3) (t : Fin 2) : cubAM_AffForm (2 + 2) :=
  ![![cubAM_formAdd (cubAM_formAdd (cubAM_formSmul 2 (cubAM_formCoord 0))
          (cubAM_formSmul 2 (cubAM_formCoord 1))) (cubAM_formConst (-1)),
      cubAM_formAdd (cubAM_formAdd (cubAM_formCoord 0) (cubAM_formCoord 1))
          (cubAM_formSmul (-1) (cubAM_formCoord 2))],
    ![cubAM_formAdd (cubAM_formCoord 3) (cubAM_formConst (-1)),
      cubAM_formAdd (cubAM_formCoord 0) (cubAM_formConst (-1))],
    ![cubAM_formCoord 2, cubAM_formCoord 3]] i t

/-- The affine arguments of the three factors of the second sum at `z = (n, j, m, k)`:
`(2n + 2j - 1, n + j - m - 1)`, `(k - 1, n - 1)`, `(m, k)`. -/
def exAJ_formB (i : Fin 3) (t : Fin 2) : cubAM_AffForm (2 + 2) :=
  ![![cubAM_formAdd (cubAM_formAdd (cubAM_formSmul 2 (cubAM_formCoord 0))
          (cubAM_formSmul 2 (cubAM_formCoord 1))) (cubAM_formConst (-1)),
      cubAM_formAdd (cubAM_formAdd (cubAM_formCoord 0) (cubAM_formCoord 1))
          (cubAM_formAdd (cubAM_formSmul (-1) (cubAM_formCoord 2)) (cubAM_formConst (-1)))],
    ![cubAM_formAdd (cubAM_formCoord 3) (cubAM_formConst (-1)),
      cubAM_formAdd (cubAM_formCoord 0) (cubAM_formConst (-1))],
    ![cubAM_formCoord 2, cubAM_formCoord 3]] i t

/-- The values of the argument forms `exAJ_formA` at `z = (n, j, m, k)`. -/
theorem exAJ_formA_eval (z : Fin (2 + 2) → ℕ) :
    cubAM_formEval (exAJ_formA 0 0) z = 2 * z 0 + 2 * z 1 - 1 ∧
    cubAM_formEval (exAJ_formA 0 1) z = (z 0 : ℤ) + z 1 - z 2 ∧
    cubAM_formEval (exAJ_formA 1 0) z = (z 3 : ℤ) - 1 ∧
    cubAM_formEval (exAJ_formA 1 1) z = (z 0 : ℤ) - 1 ∧
    cubAM_formEval (exAJ_formA 2 0) z = z 2 ∧
    cubAM_formEval (exAJ_formA 2 1) z = z 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exAJ_formA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cubAM_formEval_add, cubAM_formEval_coord, cubAM_formEval_const, cubAM_formEval_smul] <;>
    ring

/-- The values of the argument forms `exAJ_formB` at `z = (n, j, m, k)`. -/
theorem exAJ_formB_eval (z : Fin (2 + 2) → ℕ) :
    cubAM_formEval (exAJ_formB 0 0) z = 2 * z 0 + 2 * z 1 - 1 ∧
    cubAM_formEval (exAJ_formB 0 1) z = (z 0 : ℤ) + z 1 - z 2 - 1 ∧
    cubAM_formEval (exAJ_formB 1 0) z = (z 3 : ℤ) - 1 ∧
    cubAM_formEval (exAJ_formB 1 1) z = (z 0 : ℤ) - 1 ∧
    cubAM_formEval (exAJ_formB 2 0) z = z 2 ∧
    cubAM_formEval (exAJ_formB 2 1) z = z 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exAJ_formB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cubAM_formEval_add, cubAM_formEval_coord, cubAM_formEval_const, cubAM_formEval_smul] <;>
    ring

/-- The binomial array on `ℤ²` with values in a commutative ring `R`:
`(a, b) ↦ binom(a, b)` for `a, b ≥ 0`, and `0` otherwise ("binomial coefficients outside their
natural range are zero"). Its restriction to `ℕ²` is the array of coefficients of
`1/(1 - U(1 + V))` (`exAA_binomSeries`). -/
def exAJ_binZ (R : Type*) [CommRing R] (y : Fin 2 → ℤ) : R :=
  if 0 ≤ y 0 ∧ 0 ≤ y 1 then (Nat.choose (y 0).toNat (y 1).toNat : R) else 0

/-- The array `a_{m,k}` on `ℤ²` with values in a commutative ring `R` (zero outside `ℕ²`). -/
def exAJ_aZ (R : Type*) [CommRing R] (y : Fin 2 → ℤ) : R :=
  if 0 ≤ y 0 ∧ 0 ≤ y 1 then ((exAI_a (y 0).toNat (y 1).toNat : ℤ) : R) else 0

/-- The three factors of the terms of the magnetic transform: two binomial arrays and the
array `a`. -/
def exAJ_G (R : Type*) [CommRing R] (i : Fin 3) : (Fin 2 → ℤ) → R :=
  ![exAJ_binZ R, exAJ_binZ R, exAJ_aZ R] i

/-- The value of the binomial array at a point of `ℕ²`. -/
theorem exAJ_binZ_eq (R : Type*) [CommRing R] (y : Fin 2 → ℤ) (a b : ℕ) (h0 : y 0 = a)
    (h1 : y 1 = b) : exAJ_binZ R y = (Nat.choose a b : R) := by
  rw [exAJ_binZ, h0, h1]
  simp only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast]

/-- The value of the array `a` on `ℤ²` at a point of `ℕ²`. -/
theorem exAJ_aZ_eq (R : Type*) [CommRing R] (y : Fin 2 → ℤ) (a b : ℕ) (h0 : y 0 = a)
    (h1 : y 1 = b) : exAJ_aZ R y = ((exAI_a a b : ℤ) : R) := by
  rw [exAJ_aZ, h0, h1]
  simp only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast]

/-- The restriction of the binomial array to `ℕ²` is `(a, b) ↦ binom(a, b)`. -/
theorem exAJ_binZ_nat (R : Type*) [CommRing R] (y : Fin 2 → ℕ) :
    exAJ_binZ R (fun t ↦ (y t : ℤ)) = (Nat.choose (y 0) (y 1) : R) :=
  exAJ_binZ_eq R _ (y 0) (y 1) rfl rfl

/-- The restriction of the array `exAJ_aZ` to `ℕ²` is `(m, k) ↦ a_{m,k}`. -/
theorem exAJ_aZ_nat (R : Type*) [CommRing R] (y : Fin 2 → ℕ) :
    exAJ_aZ R (fun t ↦ (y t : ℤ)) = ((exAI_a (y 0) (y 1) : ℤ) : R) :=
  exAJ_aZ_eq R _ (y 0) (y 1) rfl rfl

/-! ### The magnetic transform as a difference of two bounded affine sums -/

/-- On the relation `exAJ_relA` the product of the three factors at the affine arguments is the
term of the first sum. -/
theorem exAJ_termA (R : Type*) [CommRing R] (z : Fin (2 + 2) → ℕ)
    (h : cubAM_Holds exAJ_relA z) :
    ∏ i : Fin 3, exAJ_G R i (fun t ↦ cubAM_formEval (exAJ_formA i t) z) =
      (Nat.choose (2 * (z 0 + z 1) - 1) (z 0 + z 1 - z 2) : R) *
        (Nat.choose (z 3 - 1) (z 0 - 1) : R) * ((exAI_a (z 2) (z 3) : ℤ) : R) := by
  rw [exAJ_holds_relA] at h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exAJ_formA_eval z
  rw [Fin.prod_univ_three]
  simp only [exAJ_G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [exAJ_binZ_eq R _ (2 * (z 0 + z 1) - 1) (z 0 + z 1 - z 2) (by rw [e1]; omega)
      (by rw [e2]; omega),
    exAJ_binZ_eq R _ (z 3 - 1) (z 0 - 1) (by rw [e3]; omega) (by rw [e4]; omega),
    exAJ_aZ_eq R _ (z 2) (z 3) e5 e6]

/-- On the relation `exAJ_relB` the product of the three factors at the affine arguments is the
term of the second sum. -/
theorem exAJ_termB (R : Type*) [CommRing R] (z : Fin (2 + 2) → ℕ)
    (h : cubAM_Holds exAJ_relB z) :
    ∏ i : Fin 3, exAJ_G R i (fun t ↦ cubAM_formEval (exAJ_formB i t) z) =
      (Nat.choose (2 * (z 0 + z 1) - 1) (z 0 + z 1 - z 2 - 1) : R) *
        (Nat.choose (z 3 - 1) (z 0 - 1) : R) * ((exAI_a (z 2) (z 3) : ℤ) : R) := by
  rw [exAJ_holds_relB] at h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exAJ_formB_eval z
  rw [Fin.prod_univ_three]
  simp only [exAJ_G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [exAJ_binZ_eq R _ (2 * (z 0 + z 1) - 1) (z 0 + z 1 - z 2 - 1) (by rw [e1]; omega)
      (by rw [e2]; omega),
    exAJ_binZ_eq R _ (z 3 - 1) (z 0 - 1) (by rw [e3]; omega) (by rw [e4]; omega),
    exAJ_aZ_eq R _ (z 2) (z 3) e5 e6]

/-- **The magnetic transform in the form of the bounded affine summation theorem** (tex l.867;
input of clause (d) of Theorem field:transform, stage ExAN). For EVERY `(n, j) ∈ ℕ²` and every
commutative ring `R` (e.g. `ZMod (2^p)`), the array `b*` "extended by zero at `n = 0` and
`j > 2n`" (`exAJ_bstarExt`) is
`b*_{n,j} = (-1)^{n+1} (Σ_{(m,k) : relA} ∏_{i<3} G_i(A_i(n,j,m,k))
- Σ_{(m,k) : relB} ∏_{i<3} G_i(B_i(n,j,m,k)))`,
with the affine relations `exAJ_relA`, `exAJ_relB`, the affine forms `exAJ_formA`, `exAJ_formB`
and the arrays `exAJ_G R` (binomial, binomial, `a`). For `n = 0` both fibres are empty; for
`n ≥ 1` and `j > 2n` the right side is `b*_{n,j} = 0` (`exAJ_bstar_eq_zero`), so no case
distinction on `j` is needed. -/
theorem exAJ_bstar_affSum (R : Type*) [CommRing R] (nj : Fin 2 → ℕ) :
    ((exAJ_bstarExt (nj 0) (nj 1) : ℤ) : R) = (-1) ^ (nj 0 + 1) *
      (exAD_affSum exAJ_relA
          (fun z ↦ ∏ i : Fin 3, exAJ_G R i fun t ↦ cubAM_formEval (exAJ_formA i t) z) nj -
        exAD_affSum exAJ_relB
          (fun z ↦ ∏ i : Fin 3, exAJ_G R i fun t ↦ cubAM_formEval (exAJ_formB i t) z) nj) := by
  rw [exAD_affSum_def, exAD_affSum_def]
  rcases Nat.eq_zero_or_pos (nj 0) with h0 | hpos
  · have hA : {x : Fin 2 → ℕ | cubAM_Holds exAJ_relA (Fin.append nj x)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, exAJ_holds_relA,
        (exAJ_append_apply nj x).1]
      omega
    have hB : {x : Fin 2 → ℕ | cubAM_Holds exAJ_relB (Fin.append nj x)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, exAJ_holds_relB,
        (exAJ_append_apply nj x).1]
      omega
    rw [hA, hB, finsum_mem_empty, finsum_mem_empty, sub_zero, mul_zero, h0,
      exAJ_bstarExt_zero_left, Int.cast_zero]
  · rw [exAJ_bstarExt_of_pos (nj 0) hpos (nj 1), exAJ_bstar_affine_cast R (nj 0) hpos (nj 1),
      exAJ_sum_Icc_eq_finsum (nj 0) (nj 0 + nj 1), exAJ_sum_Icc_eq_finsum (nj 0) (nj 0 + nj 1 - 1)]
    congr 2
    · refine finsum_mem_congr ?_ fun x hx ↦ ?_
      · ext x
        obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply nj x
        simp only [Set.mem_ofPred_eq, exAJ_holds_relA, a0, a1, a2, a3]
        omega
      · obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply nj x
        rw [exAJ_termA R _ hx, a0, a1, a2, a3]
    · refine finsum_mem_congr ?_ fun x hx ↦ ?_
      · ext x
        obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply nj x
        simp only [Set.mem_ofPred_eq, exAJ_holds_relB, a0, a1, a2, a3]
        omega
      · obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply nj x
        rw [exAJ_termB R _ hx, a0, a1, a2, a3]

/-! ### The bounds required by the affine summation theorem -/

/-- **The summation indices are bounded by `n + j`** (tex l.867): on the fibres of `exAJ_relA`,
`m, k ≤ 1 · (1 + n + j)` (hypothesis `hC` of `exAD_prodArgSys_gen` with `C = 1`). -/
theorem exAJ_relA_bound (n x : Fin 2 → ℕ) (h : cubAM_Holds exAJ_relA (Fin.append n x)) :
    ∀ i, x i ≤ 1 * (1 + ∑ j, n j) := by
  obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply n x
  rw [exAJ_holds_relA, a0, a1, a2, a3] at h
  rw [Fin.sum_univ_two]
  intro i
  fin_cases i <;> simp <;> omega

/-- On the fibres of `exAJ_relB`, `m, k ≤ 1 · (1 + n + j)`. -/
theorem exAJ_relB_bound (n x : Fin 2 → ℕ) (h : cubAM_Holds exAJ_relB (Fin.append n x)) :
    ∀ i, x i ≤ 1 * (1 + ∑ j, n j) := by
  obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply n x
  rw [exAJ_holds_relB, a0, a1, a2, a3] at h
  rw [Fin.sum_univ_two]
  intro i
  fin_cases i <;> simp <;> omega

/-- **The affine arguments are bounded** (tex l.867): on `exAJ_relA` every argument
`A_{i,t}(n, j, m, k)` lies in `[0, 2 (1 + n + j)]` (hypothesis `hprov` of
`exAD_prodArgSys_gen` with `B = 2`, here without the restriction to nonzero terms). -/
theorem exAJ_formA_bound (n x : Fin 2 → ℕ) (h : cubAM_Holds exAJ_relA (Fin.append n x))
    (i : Fin 3) (t : Fin 2) :
    0 ≤ cubAM_formEval (exAJ_formA i t) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA i t) (Fin.append n x) ≤ 2 * (1 + ∑ i, (n i : ℤ)) := by
  obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply n x
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exAJ_formA_eval (Fin.append n x)
  rw [exAJ_holds_relA, a0, a1, a2, a3] at h
  simp only [a0, a1, a2, a3] at e1 e2 e3 e4 e5 e6
  rw [Fin.sum_univ_two]
  have b1 : 0 ≤ cubAM_formEval (exAJ_formA 0 0) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA 0 0) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e1]
    omega
  have b2 : 0 ≤ cubAM_formEval (exAJ_formA 0 1) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA 0 1) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e2]
    omega
  have b3 : 0 ≤ cubAM_formEval (exAJ_formA 1 0) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA 1 0) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e3]
    omega
  have b4 : 0 ≤ cubAM_formEval (exAJ_formA 1 1) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA 1 1) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e4]
    omega
  have b5 : 0 ≤ cubAM_formEval (exAJ_formA 2 0) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA 2 0) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e5]
    omega
  have b6 : 0 ≤ cubAM_formEval (exAJ_formA 2 1) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formA 2 1) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e6]
    omega
  fin_cases i <;> fin_cases t
  exacts [b1, b2, b3, b4, b5, b6]

/-- On `exAJ_relB` every argument `B_{i,t}(n, j, m, k)` lies in `[0, 2 (1 + n + j)]`. -/
theorem exAJ_formB_bound (n x : Fin 2 → ℕ) (h : cubAM_Holds exAJ_relB (Fin.append n x))
    (i : Fin 3) (t : Fin 2) :
    0 ≤ cubAM_formEval (exAJ_formB i t) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB i t) (Fin.append n x) ≤ 2 * (1 + ∑ i, (n i : ℤ)) := by
  obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply n x
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exAJ_formB_eval (Fin.append n x)
  rw [exAJ_holds_relB, a0, a1, a2, a3] at h
  simp only [a0, a1, a2, a3] at e1 e2 e3 e4 e5 e6
  rw [Fin.sum_univ_two]
  have b1 : 0 ≤ cubAM_formEval (exAJ_formB 0 0) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB 0 0) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e1]
    omega
  have b2 : 0 ≤ cubAM_formEval (exAJ_formB 0 1) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB 0 1) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e2]
    omega
  have b3 : 0 ≤ cubAM_formEval (exAJ_formB 1 0) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB 1 0) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e3]
    omega
  have b4 : 0 ≤ cubAM_formEval (exAJ_formB 1 1) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB 1 1) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e4]
    omega
  have b5 : 0 ≤ cubAM_formEval (exAJ_formB 2 0) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB 2 0) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e5]
    omega
  have b6 : 0 ≤ cubAM_formEval (exAJ_formB 2 1) (Fin.append n x) ∧
      cubAM_formEval (exAJ_formB 2 1) (Fin.append n x) ≤ 2 * (1 + ((n 0 : ℤ) + (n 1 : ℤ))) := by
    rw [e6]
    omega
  fin_cases i <;> fin_cases t
  exacts [b1, b2, b3, b4, b5, b6]

end

end Ising3D
