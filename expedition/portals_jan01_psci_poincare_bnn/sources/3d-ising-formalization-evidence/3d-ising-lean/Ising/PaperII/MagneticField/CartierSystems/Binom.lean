import Ising.PaperII.Moments.Transforms.Main
import Ising.PaperII.Automata.AffineSums.Main
import Ising.PaperII.Automata.Energy.Main

/-!
# Stage ExAN, part 4: binomial arrays, the sign array, and sums over two indices

Generic tools (no Ising content) for the automaticity of the scaled array `b*` (Theorem
`field:transform`, clause (d)) of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex l.866-867: "The
array of binomial coefficients has rational generating function `1/(1 - U(1 + V))`, and
`C_{M,m}` is a difference of its affine pullbacks. The constraints on the summation indices
`m, k` are affine, with both bounded by `n + j`."

* `exAN_binSys p`: the Cartier system (Theorem `mod:thm-rational`, stage AL) of the denominator
  `1 - U(1 + V)` with numerator states of degree at most `μ_p` in each variable. Started at
  `exAN_binInit p` it produces the binomial array `(x, y) ↦ binom(x, y) mod 2^p`
  (`exAN_binSys_gen`); started at `exAN_balInit p` it produces the difference array
  `(x, y) ↦ binom(x, y) - binom(x, y - 1) mod 2^p` (`exAN_balSys_gen`), the coefficient array
  of `(1 - V)/(1 - U(1 + V))`.
* `exAN_CMm_eq_ballot`: `C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)` is the affine pullback
  `(M, m) ↦ (2M - 1, M - m)` of that difference array.
* `exAN_paritySys i φ`: a three-state system producing `n ↦ φ(n_i mod 2)`; with
  `exAN_sgn` it produces the sign `(-1)^{n_i + 1}`.
* `exAN_affSum_two`: a bounded affine sum with two retained and two summed indices as an
  iterated finite sum.
-/

set_option autoImplicit false

namespace Ising3D

open MvPolynomial

/-! ### The binomial array and its difference array -/

/-- The denominator `1 - U(1 + V)` of the generating function of the binomial coefficients
(variable `0 = U`, `1 = V`). -/
noncomputable def exAN_binDen : MvPolynomial (Fin 2) ℤ :=
  1 - X 0 * (1 + X 1)

/-- The numerator `1 - V` of the generating function of the differences
`binom(x, y) - binom(x, y - 1)`. -/
noncomputable def exAN_balNum : MvPolynomial (Fin 2) ℤ :=
  1 - X 1

/-- The difference array `binom(x, y) - binom(x, y - 1)` of the binomial coefficients
("binomial coefficients outside their natural range are zero": the second term is dropped for
`y = 0`). -/
def exAN_ballot (x y : ℕ) : ℤ :=
  (Nat.choose x y : ℤ) - if y = 0 then 0 else (Nat.choose x (y - 1) : ℤ)

/-- **`C_{M,m}` is an affine pullback of the difference array** (tex l.867): for `m ≤ M`,
`C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)` is the difference array at
`(2M - 1, M - m)`. -/
theorem exAN_CMm_eq_ballot (M m : ℕ) (h : m ≤ M) :
    exAA_CMm M m = exAN_ballot (2 * M - 1) (M - m) := by
  rw [exAA_CMm_of_le M m h, exAN_ballot]
  by_cases hm : m < M
  · have h0 : M - m ≠ 0 := by omega
    simp only [hm, h0, ↓reduceIte]
  · have h0 : M - m = 0 := by omega
    simp only [hm, h0, ↓reduceIte]

/-- The degree budget `(1, 1)` of `1 - U(1 + V)`, `1` and `1 - V`. -/
def exAN_binDeg : Fin 2 → ℕ :=
  fun _ ↦ 1

/-- The uniform degree bounds `D_U = D_V = μ_p` of the numerator states of the binomial
systems. -/
def exAN_binBound (p : ℕ) (i : Fin 2) : ℕ :=
  cubAL_mu p * exAN_binDeg i

/-- `1 - U(1 + V)` has degree at most `1` in each variable. -/
theorem exAN_binDen_le (i : Fin 2) : degreeOf i exAN_binDen ≤ exAN_binDeg i := by
  have h1 : degreeOf i (X 0 * (1 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
    refine (degreeOf_mul_le i _ _).trans ?_
    have h2 := degreeOf_add_le i (1 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [degreeOf_one, degreeOf_X] at h2
    rw [degreeOf_X]
    fin_cases i <;> simp at h2 ⊢ <;> omega
  refine (degreeOf_sub_le i _ _).trans ?_
  rw [degreeOf_one]
  simpa [exAN_binDeg] using h1

/-- The constant polynomial `1` has degree at most `1` in each variable. -/
theorem exAN_one_le (i : Fin 2) :
    degreeOf i (1 : MvPolynomial (Fin 2) ℤ) ≤ exAN_binDeg i := by
  rw [degreeOf_one]
  exact Nat.zero_le _

/-- `1 - V` has degree at most `1` in each variable. -/
theorem exAN_balNum_le (i : Fin 2) : degreeOf i exAN_balNum ≤ exAN_binDeg i := by
  refine (degreeOf_sub_le i _ _).trans ?_
  rw [degreeOf_one, degreeOf_X]
  simp only [exAN_binDeg]
  split_ifs <;> simp

/-- `1 - U(1 + V)` has constant term `1`. -/
theorem exAN_constantCoeff_binDen : constantCoeff exAN_binDen = 1 := by
  simp [exAN_binDen]

/-- `1 - U(1 + V)` as a power series. -/
theorem exAN_binDen_coe :
    (exAN_binDen : MvPowerSeries (Fin 2) ℤ) =
      1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) := by
  rw [exAN_binDen, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_add,
    map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_X]

/-- `1 - V` as a power series. -/
theorem exAN_balNum_coe :
    (exAN_balNum : MvPowerSeries (Fin 2) ℤ) = 1 - MvPowerSeries.X 1 := by
  rw [exAN_balNum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

/-- The generating series of the difference array: `(1 - V) · ∑ binom(x, y) U^x V^y`. -/
noncomputable def exAN_balSeries : MvPowerSeries (Fin 2) ℤ :=
  exAA_binomSeries * (1 - MvPowerSeries.X 1)

/-- `(1 - U(1 + V)) · ∑ binom(x, y) U^x V^y = 1`. -/
theorem exAN_binDen_mul_binomSeries :
    (exAN_binDen : MvPowerSeries (Fin 2) ℤ) * exAA_binomSeries =
      ((1 : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) := by
  rw [exAN_binDen_coe, MvPolynomial.coe_one, mul_comm]
  exact exAA_binomSeries_mul

/-- `(1 - U(1 + V)) · (1 - V) ∑ binom(x, y) U^x V^y = 1 - V`. -/
theorem exAN_binDen_mul_balSeries :
    (exAN_binDen : MvPowerSeries (Fin 2) ℤ) * exAN_balSeries =
      (exAN_balNum : MvPowerSeries (Fin 2) ℤ) := by
  rw [exAN_balSeries, ← mul_assoc, exAN_binDen_mul_binomSeries, MvPolynomial.coe_one, one_mul,
    exAN_balNum_coe]

/-- The coefficients of `(1 - V) ∑ binom(x, y) U^x V^y` are the differences
`binom(x, y) - binom(x, y - 1)`. -/
theorem exAN_coeff_balSeries (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e exAN_balSeries = exAN_ballot (e 0) (e 1) := by
  rw [exAN_balSeries, mul_sub, mul_one, map_sub, exAA_binomSeries_coeff, exAN_ballot,
    MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial]
  by_cases h : e 1 = 0
  · have hle : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ e) := by
      intro hle
      have := hle 1
      simp only [Finsupp.single_eq_same] at this
      omega
    simp only [h, hle, ↓reduceIte]
  · have hle : Finsupp.single (1 : Fin 2) 1 ≤ e := by
      intro i
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Finsupp.single_eq_same]
        omega
    simp only [h, hle, ↓reduceIte, mul_one, exAA_binomSeries_coeff]
    simp

/-- The Cartier system of the denominator `1 - U(1 + V)` modulo `2^p` (Theorem
`mod:thm-rational`): numerator states `N ∈ (ℤ/2^p)[U, V]` of degree at most `μ_p` in each
variable. -/
noncomputable def exAN_binSys (p : ℕ) :
    cubAL_StateSys 2 (cubAL_numState p (exAN_binBound p)) (ZMod (2 ^ p)) :=
  cubAL_cartierSys exAN_binDen p (exAN_binBound p)
    (cubAL_uniform_admissible p exAN_binDeg exAN_binDen_le)

/-- The initial numerator state of the binomial array `1/(1 - U(1 + V))`. -/
noncomputable def exAN_binInit (p : ℕ) : cubAL_numState p (exAN_binBound p) :=
  cubAL_uniformInit 1 exAN_binDen p exAN_binDeg exAN_one_le exAN_binDen_le

/-- The initial numerator state of the difference array `(1 - V)/(1 - U(1 + V))`. -/
noncomputable def exAN_balInit (p : ℕ) : cubAL_numState p (exAN_binBound p) :=
  cubAL_uniformInit exAN_balNum exAN_binDen p exAN_binDeg exAN_balNum_le exAN_binDen_le

/-- **The binomial array is produced by an explicit Cartier system** (tex l.866): from
`exAN_binInit p`, the system `exAN_binSys p` produces `(x, y) ↦ binom(x, y) mod 2^p`. -/
theorem exAN_binSys_gen (p : ℕ) :
    cubAL_Gen (exAN_binSys p) (exAN_binInit p)
      (fun y ↦ (Nat.choose (y 0) (y 1) : ZMod (2 ^ p))) := by
  have h := cubAL_cartierSys_gen exAN_constantCoeff_binDen p (exAN_binBound p)
    (cubAL_uniform_admissible p exAN_binDeg exAN_binDen_le) (exAN_binInit p) _
    (cubAL_map_mul_denP p exAN_binDen_mul_binomSeries)
  rw [← cubAL_coeffArray_map_int] at h
  intro ℓ n hn
  rw [exAN_binSys, h ℓ n hn]
  simp [cubAL_coeffArray, exAA_binomSeries_coeff]

/-- **The difference array is produced by the same Cartier system**: from `exAN_balInit p`, the
system `exAN_binSys p` produces `(x, y) ↦ binom(x, y) - binom(x, y - 1) mod 2^p`. -/
theorem exAN_balSys_gen (p : ℕ) :
    cubAL_Gen (exAN_binSys p) (exAN_balInit p)
      (fun y ↦ ((exAN_ballot (y 0) (y 1) : ℤ) : ZMod (2 ^ p))) := by
  have h := cubAL_cartierSys_gen exAN_constantCoeff_binDen p (exAN_binBound p)
    (cubAL_uniform_admissible p exAN_binDeg exAN_binDen_le) (exAN_balInit p) _
    (cubAL_map_mul_denP p exAN_binDen_mul_balSeries)
  rw [← cubAL_coeffArray_map_int] at h
  intro ℓ n hn
  rw [exAN_binSys, h ℓ n hn]
  simp [cubAL_coeffArray, exAN_coeff_balSeries]

/-- The bound `(2^p)^{(μ_p + 1)^2}` on the number of numerator states of the binomial
systems. -/
def exAN_binCard (p : ℕ) : ℕ :=
  (2 ^ p) ^ ((cubAL_mu p + 1) ^ 2)

/-- The binomial systems have at most `(2^p)^{(μ_p + 1)^2}` numerator states. -/
theorem exAN_binState_card_le (p : ℕ) :
    Nat.card (cubAL_numState p (exAN_binBound p)) ≤ exAN_binCard p := by
  have h := cubAL_numState_card_le p (exAN_binBound p)
  have e : ∏ i, (exAN_binBound p i + 1) = (cubAL_mu p + 1) ^ 2 := by
    simp [exAN_binBound, exAN_binDeg, sq]
  rwa [e] at h

/-! ### The parity system and the sign -/

/-- A three-state system producing a function of the parity of the index `n_i`: it remembers
the first digit read of the coordinate `i`. -/
def exAN_paritySys {d : ℕ} (i : Fin d) {R : Type*} (φ : Fin 2 → R) :
    cubAL_StateSys d (Option (Fin 2)) R where
  trans ε s := match s with
    | none => some (ε i)
    | some b => some b
  out s := match s with
    | none => φ 0
    | some b => φ b

/-- Once the first digit is stored, the parity system stays in its state. -/
theorem exAN_paritySys_run_some {d : ℕ} (i : Fin d) {R : Type*} (φ : Fin 2 → R) (ℓ : ℕ)
    (n : Fin d → ℕ) (b : Fin 2) :
    cubAL_run (exAN_paritySys i φ).trans ℓ n (some b) = some b := by
  induction ℓ generalizing n with
  | zero => rfl
  | succ ℓ ih =>
    rw [cubAL_run]
    exact ih _

/-- The parity system produces `n ↦ φ(n_i mod 2)`. -/
theorem exAN_paritySys_gen {d : ℕ} (i : Fin d) {R : Type*} (φ : Fin 2 → R) :
    cubAL_Gen (exAN_paritySys i φ) none
      (fun n ↦ φ ⟨n i % 2, Nat.mod_lt _ (by norm_num)⟩) := by
  intro ℓ n hn
  cases ℓ with
  | zero =>
    have h0 : n i = 0 := by
      have := hn i
      rw [pow_zero] at this
      omega
    simp only [cubAL_run, exAN_paritySys, h0]
    rfl
  | succ ℓ =>
    rw [cubAL_run]
    change (exAN_paritySys i φ).out (cubAL_run (exAN_paritySys i φ).trans ℓ (cubAL_half n)
      (some (cubAL_digit n i))) = _
    rw [exAN_paritySys_run_some]
    rfl

/-- The sign `(-1)^{b + 1}` of a binary digit `b`, in a ring. -/
def exAN_sgn (R : Type*) [Ring R] (b : Fin 2) : R :=
  (-1) ^ ((b : ℕ) + 1)

/-- The sign depends on the parity only: `(-1)^{(n mod 2) + 1} = (-1)^{n + 1}`. -/
theorem exAN_sgn_mod (R : Type*) [Ring R] (n : ℕ) :
    exAN_sgn R ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩ = (-1) ^ (n + 1) := by
  simp only [exAN_sgn]
  rw [neg_one_pow_eq_pow_mod_two (n := n % 2 + 1), neg_one_pow_eq_pow_mod_two (n := n + 1)]
  congr 1
  omega

/-! ### Tuples with two retained and two summed indices -/

/-- A tuple `(n, x)` with two retained indices and two summed indices. -/
theorem exAN_append_two_two (n x : Fin 2 → ℕ) :
    (Fin.append n x : Fin (2 + 2) → ℕ) = ![n 0, n 1, x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

/-- The affine form `c + a₀ z₀ + a₁ z₁ + a₂ z₂ + a₃ z₃` on `ℕ⁴` (retained indices `z₀, z₁`,
summed indices `z₂, z₃`). -/
def exAN_form (c a0 a1 a2 a3 : ℤ) : cubAM_AffForm (2 + 2) :=
  ⟨c, ![a0, a1, a2, a3]⟩

/-- The value of `exAN_form c a₀ a₁ a₂ a₃` at a tuple `(n, x)`. -/
theorem exAN_formEval (c a0 a1 a2 a3 : ℤ) (n x : Fin 2 → ℕ) :
    cubAM_formEval (exAN_form c a0 a1 a2 a3) (Fin.append n x) =
      c + a0 * (n 0 : ℤ) + a1 * (n 1 : ℤ) + a2 * (x 0 : ℤ) + a3 * (x 1 : ℤ) := by
  rw [exAN_append_two_two]
  simp only [cubAM_formEval, exAN_form]
  rw [Fin.sum_univ_four]
  change c + (a0 * (n 0 : ℤ) + a1 * (n 1 : ℤ) + a2 * (x 0 : ℤ) + a3 * (x 1 : ℤ)) = _
  ring

/-- **A bounded affine sum over two indices as an iterated finite sum.** If the fibre of the
affine relation `S` over `n` consists of the pairs `(m, k)` with `m ∈ s` and `k ∈ t m`, then
the bounded affine sum (stage ExAD) of a weight `w` over the fibre is
`∑_{m ∈ s} ∑_{k ∈ t m} w(n, m, k)`. -/
theorem exAN_affSum_two {R : Type*} [AddCommMonoid R] (S : cubAM_AffRel (2 + 2))
    (w : (Fin (2 + 2) → ℕ) → R) (n : Fin 2 → ℕ) (s : Finset ℕ) (t : ℕ → Finset ℕ)
    (hS : ∀ x : Fin 2 → ℕ, cubAM_Holds S (Fin.append n x) ↔ x 0 ∈ s ∧ x 1 ∈ t (x 0)) :
    exAD_affSum (b := 2) (d := 2) S w n =
      ∑ m ∈ s, ∑ k ∈ t m, w (Fin.append n ![m, k]) := by
  rw [exAD_affSum_def, Finset.sum_sigma']
  have hset : {x : Fin 2 → ℕ | cubAM_Holds S (Fin.append n x)} =
      (fun q : (_ : ℕ) × ℕ ↦ (![q.1, q.2] : Fin 2 → ℕ)) '' (↑(s.sigma t) : Set ((_ : ℕ) × ℕ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma, hS]
    constructor
    · intro h
      refine ⟨⟨x 0, x 1⟩, h, ?_⟩
      funext i
      fin_cases i <;> rfl
    · rintro ⟨q, hq, rfl⟩
      exact hq
  have hinj : Set.InjOn (fun q : (_ : ℕ) × ℕ ↦ (![q.1, q.2] : Fin 2 → ℕ))
      (↑(s.sigma t) : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    subst h0
    subst h1
    rfl
  rw [hset, finsum_mem_image hinj, finsum_mem_coe_finset]

end Ising3D
