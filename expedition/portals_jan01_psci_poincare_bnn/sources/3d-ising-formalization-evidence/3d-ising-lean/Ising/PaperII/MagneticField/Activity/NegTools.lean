import Ising.PaperII.Automata.AffineSums.Main
import Ising.PaperII.Moments.Transforms.Main

/-!
# Stage ExAO, second run: automatic arrays used in the affine-coordinate criterion

Generic tools (no Ising content) for the proof of Theorem field:affine-dichotomy of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4137-4141:
"Their signed binomial coefficients are automatic by the rational-array theorem and affine
pullback. All extra indices are bounded linearly in the output indices; [...] Thus the
multi-input summation theorem applies."

* `exAO_binom_isAuto`: the binomial array `(a, b) ↦ binom(a, b) mod 2^p` has a finite binary
  kernel (rational-array theorem `cubAL_rational_gen_of_mul` of stage AL applied to the
  generating function `1/(1 - U(1 + V))`, `exAA_binomSeries_mul`);
* `exAO_extZ f`, `exAO_binZ p`: arrays on `ℕ²` extended by zero to `ℤ²` (the convention
  "binomial coefficients outside their natural range are zero");
* `exAO_form c a₀ a₁ a₂`: the affine form `c + a₀ z₀ + a₁ z₁ + a₂ x` on `ℕ³`;
* `exAO_bsum_isAuto`: a bounded affine sum over one index `x` of a product of two automatic
  two-index arrays at affine arguments, with two retained indices `(z₀, z₁)`, is automatic
  (the multi-input summation theorem `exAD_prodArg_isAuto` of stage ExAD in a form with
  finite sets of summation);
* `exAO_binom_seq_isAuto`: `n ↦ binom(c₁ + a₁ n, c₂ + a₂ n) mod 2^p` is automatic (affine
  pullback, `exAD_subst_isAuto`);
* `exAO_delta_isAuto`, `exAO_finSupp_isAuto`: finitely supported sequences are automatic;
* `exAO_prod_isAuto`: `(n, j) ↦ u(n) v(j)` is automatic if `u` and `v` are;
* `exAO_shift_isAuto`, `exAO_unshift_isAuto`: an array with vanishing row `n = 0` is automatic
  if and only if its shift `(n, j) ↦ f(n + 1, j)` is;
* `exAO_row_isAuto`, `exAO_col_isAuto`: for fixed `j` (in particular `j = 0`) the sequence
  `n ↦ f(n, j)` cut out of an automatic two-index array is automatic.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The binomial array -/

/-- **The binomial array is automatic modulo every `2^p`** (paper tex 866-867 and 4137: "the
array of binomial coefficients has rational generating function `1/(1 - U(1 + V))`"; rational
arrays have finite binary kernels by Theorem mod:thm-rational, `cubAL_rational_gen_of_mul`). -/
theorem exAO_binom_isAuto (p : ℕ) :
    cubAL_IsAuto (fun y : Fin 2 → ℕ ↦ (Nat.choose (y 0) (y 1) : ZMod (2 ^ p))) := by
  have hQ : MvPolynomial.constantCoeff
      (1 - MvPolynomial.X 0 * (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) = 1 := by
    simp
  have hF : ((1 - MvPolynomial.X 0 * (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) :
      MvPowerSeries (Fin 2) ℤ) * exAA_binomSeries = ((1 : MvPolynomial (Fin 2) ℤ) :
        MvPowerSeries (Fin 2) ℤ) := by
    have hc : ((1 - MvPolynomial.X 0 * (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) :
        MvPowerSeries (Fin 2) ℤ) = 1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_add, map_one,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_X]
    rw [hc, MvPolynomial.coe_one, mul_comm]
    exact exAA_binomSeries_mul
  have h := cubAL_isAuto_of_gen _ _ (cubAL_rational_gen_of_mul hQ p hF)
  convert h using 2
  simp [cubAL_coeffArray, exAA_binomSeries, MvPowerSeries.coeff_apply]

/-! ### Extension by zero to integer arguments -/

/-- A pair of natural numbers as a point of `ℕ²`, read back: `![y 0, y 1] = y`. -/
theorem exAO_pair_eta (y : Fin 2 → ℕ) : ![y 0, y 1] = y := by
  funext i
  fin_cases i <;> rfl

/-- The extension by zero of an array on `ℕ²` to integer arguments. -/
def exAO_extZ {R : Type*} [Zero R] (f : (Fin 2 → ℕ) → R) (a b : ℤ) : R :=
  if 0 ≤ a ∧ 0 ≤ b then f ![a.toNat, b.toNat] else 0

/-- At natural arguments the extension by zero is the array. -/
theorem exAO_extZ_natCast {R : Type*} [Zero R] (f : (Fin 2 → ℕ) → R) (a b : ℕ) :
    exAO_extZ f (a : ℤ) (b : ℤ) = f ![a, b] := by
  simp [exAO_extZ]

/-- The restriction to `ℕ²` of the extension by zero is the array. -/
theorem exAO_extZ_restrict {R : Type*} [Zero R] (f : (Fin 2 → ℕ) → R) :
    (fun y : Fin 2 → ℕ ↦ exAO_extZ f (y 0) (y 1)) = f := by
  funext y
  rw [exAO_extZ_natCast, exAO_pair_eta]

/-- The binomial array modulo `2^p` at integer arguments, zero outside `ℕ²`. -/
def exAO_binZ (p : ℕ) (a b : ℤ) : ZMod (2 ^ p) :=
  exAO_extZ (fun y : Fin 2 → ℕ ↦ (Nat.choose (y 0) (y 1) : ZMod (2 ^ p))) a b

/-- At natural arguments `exAO_binZ p` is the binomial coefficient modulo `2^p`. -/
theorem exAO_binZ_natCast (p a b : ℕ) :
    exAO_binZ p (a : ℤ) (b : ℤ) = (Nat.choose a b : ZMod (2 ^ p)) := by
  rw [exAO_binZ, exAO_extZ_natCast]
  rfl

/-- `exAO_binZ p` vanishes when an argument is negative. -/
theorem exAO_binZ_of_neg (p : ℕ) (a b : ℤ) (h : a < 0 ∨ b < 0) : exAO_binZ p a b = 0 := by
  have h2 : ¬(0 ≤ a ∧ 0 ≤ b) := by omega
  simp only [exAO_binZ, exAO_extZ, h2, ↓reduceIte]

/-- The restriction of `exAO_binZ p` to `ℕ²` is automatic. -/
theorem exAO_binZ_isAuto (p : ℕ) :
    cubAL_IsAuto fun y : Fin 2 → ℕ ↦ exAO_binZ p (y 0) (y 1) := by
  have h : (fun y : Fin 2 → ℕ ↦ exAO_binZ p (y 0) (y 1)) =
      fun y : Fin 2 → ℕ ↦ (Nat.choose (y 0) (y 1) : ZMod (2 ^ p)) :=
    funext fun y ↦ exAO_binZ_natCast p (y 0) (y 1)
  rw [h]
  exact exAO_binom_isAuto p

/-- The binomial array modulo two at integer arguments, zero outside `ℕ²`. -/
def exAO_binTwo (a b : ℤ) : ZMod 2 :=
  exAO_extZ (fun y : Fin 2 → ℕ ↦ (Nat.choose (y 0) (y 1) : ZMod 2)) a b

/-- At natural arguments `exAO_binTwo` is the binomial coefficient modulo two. -/
theorem exAO_binTwo_natCast (a b : ℕ) :
    exAO_binTwo (a : ℤ) (b : ℤ) = (Nat.choose a b : ZMod 2) := by
  rw [exAO_binTwo, exAO_extZ_natCast]
  rfl

/-- The restriction of `exAO_binTwo` to `ℕ²` is automatic (reduction of the binomial array
modulo `2^1`). -/
theorem exAO_binTwo_isAuto : cubAL_IsAuto fun y : Fin 2 → ℕ ↦ exAO_binTwo (y 0) (y 1) := by
  have hdvd : 2 ∣ 2 ^ 1 := dvd_pow_self 2 one_ne_zero
  have h := cubAL_isAuto_comp (ZMod.castHom hdvd (ZMod 2)) (exAO_binom_isAuto 1)
  have heq : (fun y : Fin 2 → ℕ ↦ exAO_binTwo (y 0) (y 1)) =
      fun y : Fin 2 → ℕ ↦ ZMod.castHom hdvd (ZMod 2) (Nat.choose (y 0) (y 1) : ZMod (2 ^ 1)) := by
    funext y
    rw [exAO_binTwo_natCast, map_natCast]
  rw [heq]
  exact h

/-! ### Affine forms in two retained and one summed index -/

/-- The affine form `c + a₀ z₀ + a₁ z₁ + a₂ x` on `ℕ³` (retained indices `z₀, z₁`, summed
index `x`). -/
def exAO_form (c a0 a1 a2 : ℤ) : cubAM_AffForm 3 :=
  ⟨c, ![a0, a1, a2]⟩

/-- The value of `exAO_form c a₀ a₁ a₂`. -/
@[simp] theorem exAO_formEval (c a0 a1 a2 : ℤ) (v : Fin 3 → ℕ) :
    cubAM_formEval (exAO_form c a0 a1 a2) v =
      c + a0 * (v 0 : ℤ) + a1 * (v 1 : ℤ) + a2 * (v 2 : ℤ) := by
  simp [cubAM_formEval, exAO_form, Fin.sum_univ_three]
  ring

/-- The value of `exAO_form c a₀ a₁ a₂` at a triple `(z₀, z₁, x)`. -/
theorem exAO_formEval_triple (c a0 a1 a2 : ℤ) (z0 z1 x : ℕ) :
    cubAM_formEval (exAO_form c a0 a1 a2) ![z0, z1, x] =
      c + a0 * (z0 : ℤ) + a1 * (z1 : ℤ) + a2 * (x : ℤ) := by
  rw [exAO_formEval]
  rfl

/-- A tuple `(n, x)` with two retained indices and one summed index. -/
theorem exAO_append_two_one (n : Fin 2 → ℕ) (x : Fin 1 → ℕ) :
    (Fin.append n x : Fin (2 + 1) → ℕ) = ![n 0, n 1, x 0] := by
  funext i
  fin_cases i <;> rfl

/-- **Bounded affine sums of products of two automatic arrays** (paper tex 4137, "the
multi-input summation theorem applies"; stage ExAD, `exAD_prodArg_isAuto`, for two retained
indices `z = (z₀, z₁)`, one summed index `x` and two factors). Let `F, G : ℤ² → R` have
automatic restrictions to `ℕ²`, let `S` be an affine relation on `ℕ³` whose fibre over `z` is
the finite set `T z`, with `x ≤ C (1 + z₀ + z₁)` on it, and let `L₁, …, L₄` be affine forms
with `0 ≤ L_i(z, x) ≤ B (1 + z₀ + z₁)` on the relation. Then
`z ↦ Σ_{x ∈ T z} F(L₁(z, x), L₂(z, x)) · G(L₃(z, x), L₄(z, x))` has a finite binary kernel. -/
theorem exAO_bsum_isAuto {R : Type*} [CommSemiring R] [Fintype R] (F G : ℤ → ℤ → R)
    (hF : cubAL_IsAuto fun y : Fin 2 → ℕ ↦ F (y 0) (y 1))
    (hG : cubAL_IsAuto fun y : Fin 2 → ℕ ↦ G (y 0) (y 1))
    (S : cubAM_AffRel 3) (L1 L2 L3 L4 : cubAM_AffForm 3) (Cb B : ℕ)
    (T : (Fin 2 → ℕ) → Finset ℕ)
    (hT : ∀ (z : Fin 2 → ℕ) (x : ℕ), cubAM_Holds S ![z 0, z 1, x] ↔ x ∈ T z)
    (hC : ∀ z : Fin 2 → ℕ, ∀ x ∈ T z, x ≤ Cb * (1 + (z 0 + z 1)))
    (hB : ∀ z : Fin 2 → ℕ, ∀ x ∈ T z, ∀ L ∈ [L1, L2, L3, L4],
      0 ≤ cubAM_formEval L ![z 0, z 1, x] ∧
        cubAM_formEval L ![z 0, z 1, x] ≤ (B : ℤ) * (1 + ((z 0 : ℤ) + (z 1 : ℤ))))
    (f : (Fin 2 → ℕ) → R)
    (hf : ∀ z, f z = ∑ x ∈ T z,
      F (cubAM_formEval L1 ![z 0, z 1, x]) (cubAM_formEval L2 ![z 0, z 1, x]) *
        G (cubAM_formEval L3 ![z 0, z 1, x]) (cubAM_formEval L4 ![z 0, z 1, x])) :
    cubAL_IsAuto f := by
  classical
  set GG : Fin 2 → (Fin 2 → ℤ) → R := ![fun v ↦ F (v 0) (v 1), fun v ↦ G (v 0) (v 1)] with hGG
  set AA : Fin 2 → Fin 2 → cubAM_AffForm 3 := ![![L1, L2], ![L3, L4]] with hAA
  have hGG' : ∀ j, cubAL_IsAuto fun y : Fin 2 → ℕ ↦ GG j fun t ↦ (y t : ℤ) := by
    intro j
    fin_cases j
    · exact hF
    · exact hG
  have hC' : ∀ (n : Fin 2 → ℕ) (x : Fin 1 → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ Cb * (1 + ∑ j, n j) := by
    intro n x hx i
    rw [exAO_append_two_one] at hx
    rw [Fin.sum_univ_two, Fin.fin_one_eq_zero i]
    exact hC n (x 0) ((hT n (x 0)).1 hx)
  have hprov : ∀ (n : Fin 2 → ℕ) (x : Fin 1 → ℕ), cubAM_Holds S (Fin.append n x) →
      ∏ j, GG j (fun t ↦ cubAM_formEval (AA j t) (Fin.append n x)) ≠ 0 →
        ∀ j t, 0 ≤ cubAM_formEval (AA j t) (Fin.append n x) ∧
          cubAM_formEval (AA j t) (Fin.append n x) ≤ B * (1 + ∑ i, (n i : ℤ)) := by
    intro n x hx _ j t
    rw [exAO_append_two_one] at hx ⊢
    rw [Fin.sum_univ_two]
    have hmem := hB n (x 0) ((hT n (x 0)).1 hx)
    fin_cases j <;> fin_cases t
    · exact hmem L1 (by simp)
    · exact hmem L2 (by simp)
    · exact hmem L3 (by simp)
    · exact hmem L4 (by simp)
  have key := exAD_prodArg_isAuto (b := 2) (d := 1) (k := fun _ ↦ 2) GG hGG' S Cb hC' AA B
    hprov
  have heq : (exAD_affSum (b := 2) (d := 1) S
      fun m ↦ ∏ j, GG j fun t ↦ cubAM_formEval (AA j t) m) = f := by
    funext z
    rw [exAD_affSum_def, hf z]
    have hset : {x : Fin 1 → ℕ | cubAM_Holds S (Fin.append z x)} =
        ↑((T z).image fun k : ℕ ↦ (fun _ : Fin 1 ↦ k)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      rw [exAO_append_two_one, hT]
      constructor
      · intro hx
        exact ⟨x 0, hx, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]⟩
      · rintro ⟨k, hk, rfl⟩
        exact hk
    rw [hset, finsum_mem_coe_finset, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [exAO_append_two_one, Fin.prod_univ_two]
      simp [hGG, hAA]
    · intro k _ k2 _ h
      exact congrFun h 0
  rw [← heq]
  exact key

/-! ### Sequences -/

/-- **Affine pullbacks of the binomial array** (paper tex 4137, "affine pullback"; stage ExAD,
`exAD_subst_isAuto`): for fixed integers `c₁, a₁, c₂, a₂` the sequence
`n ↦ binom(c₁ + a₁ n, c₂ + a₂ n) mod 2^p` (zero when an argument is negative) is automatic. -/
theorem exAO_binom_seq_isAuto (p : ℕ) (c1 a1 c2 a2 : ℤ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      exAO_binZ p (c1 + a1 * (n : ℤ)) (c2 + a2 * (n : ℤ))) := by
  set GG : Fin 1 → (Fin 2 → ℤ) → ZMod (2 ^ p) := fun _ v ↦ exAO_binZ p (v 0) (v 1) with hGG
  set AA : Fin 1 → Fin 2 → cubAM_AffForm 1 :=
    fun _ ↦ ![⟨c1, fun _ ↦ a1⟩, ⟨c2, fun _ ↦ a2⟩] with hAA
  have hev : ∀ n : Fin 1 → ℕ,
      cubAM_formEval (AA 0 0) n = c1 + a1 * (n 0 : ℤ) ∧
        cubAM_formEval (AA 0 1) n = c2 + a2 * (n 0 : ℤ) := by
    intro n
    simp [hAA, cubAM_formEval]
  have hprov : ∀ n : Fin 1 → ℕ, ∏ j, GG j (fun t ↦ cubAM_formEval (AA j t) n) ≠ 0 →
      ∀ j t, 0 ≤ cubAM_formEval (AA j t) n ∧ cubAM_formEval (AA j t) n ≤
        ((|c1| + |a1| + |c2| + |a2|).toNat : ℤ) * (1 + ∑ i, (n i : ℤ)) := by
    intro n hne j t
    rw [Fin.prod_univ_one] at hne
    have hne2 : exAO_binZ p (c1 + a1 * (n 0 : ℤ)) (c2 + a2 * (n 0 : ℤ)) ≠ 0 := by
      have := hne
      simp only [hGG] at this
      rwa [(hev n).1, (hev n).2] at this
    have hpos : 0 ≤ c1 + a1 * (n 0 : ℤ) ∧ 0 ≤ c2 + a2 * (n 0 : ℤ) := by
      by_contra hcon
      exact hne2 (exAO_binZ_of_neg p _ _ (by omega))
    have hn0 : (0 : ℤ) ≤ (n 0 : ℤ) := Int.natCast_nonneg _
    have hB : (((|c1| + |a1| + |c2| + |a2|).toNat : ℕ) : ℤ) = |c1| + |a1| + |c2| + |a2| :=
      Int.toNat_of_nonneg (by positivity)
    have h1 : c1 ≤ |c1| := le_abs_self c1
    have h2 : c2 ≤ |c2| := le_abs_self c2
    have h3 : a1 * (n 0 : ℤ) ≤ |a1| * (n 0 : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self a1) hn0
    have h4 : a2 * (n 0 : ℤ) ≤ |a2| * (n 0 : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self a2) hn0
    have h5 : 0 ≤ |c1| := abs_nonneg c1
    have h6 : 0 ≤ |c2| := abs_nonneg c2
    have h7 : 0 ≤ |a1| := abs_nonneg a1
    have h8 : 0 ≤ |a2| := abs_nonneg a2
    rw [Fin.sum_univ_one, hB]
    fin_cases j
    fin_cases t
    · refine ⟨by simpa [(hev n).1] using hpos.1, ?_⟩
      have : cubAM_formEval (AA 0 0) n = c1 + a1 * (n 0 : ℤ) := (hev n).1
      simp only [Fin.zero_eta]
      rw [this]
      nlinarith
    · refine ⟨by simpa [(hev n).2] using hpos.2, ?_⟩
      have : cubAM_formEval (AA 0 1) n = c2 + a2 * (n 0 : ℤ) := (hev n).2
      simp only [Fin.zero_eta, Fin.mk_one]
      rw [this]
      nlinarith
  have key := exAD_subst_isAuto (b := 1) (k := fun _ ↦ 2) GG
    (fun _ ↦ exAO_binZ_isAuto p) AA _ hprov
  have heq : (fun n : Fin 1 → ℕ ↦ ∏ j, GG j fun t ↦ cubAM_formEval (AA j t) n) =
      cubAL_ofSeq fun n : ℕ ↦ exAO_binZ p (c1 + a1 * (n : ℤ)) (c2 + a2 * (n : ℤ)) := by
    funext n
    rw [Fin.prod_univ_one]
    simp only [hGG, cubAL_ofSeq]
    rw [(hev n).1, (hev n).2]
  rw [← heq]
  exact key

/-- The indicator sequence `j ↦ c [j = i]` is automatic (the carry recognizer
`cubAM_relSys` of the affine relation `j - i = 0`). -/
theorem exAO_delta_isAuto {R : Type*} [Zero R] (i : ℕ) (c : R) :
    cubAL_IsAuto (cubAL_ofSeq fun j : ℕ ↦ if j = i then c else 0) := by
  set φ : cubAM_AffRel 1 := .eqZero ⟨-(i : ℤ), fun _ ↦ 1⟩ with hφ
  have h1 : cubAL_IsAuto (fun x : Fin 1 → ℕ ↦ decide (cubAM_Holds φ x)) :=
    cubAL_isAuto_of_gen _ _ (cubAM_relSys_gen φ)
  have h2 := cubAL_isAuto_comp (fun b : Bool ↦ if b then c else 0) h1
  have heq : (fun x : Fin 1 → ℕ ↦ if decide (cubAM_Holds φ x) then c else 0) =
      cubAL_ofSeq fun j : ℕ ↦ if j = i then c else 0 := by
    funext x
    have hiff : cubAM_Holds φ x ↔ x 0 = i := by
      simp only [hφ, cubAM_Holds, cubAM_formEval, Fin.sum_univ_one, one_mul]
      omega
    simp only [cubAL_ofSeq, decide_eq_true_eq, hiff]
  rw [← heq]
  exact h2

/-- Finitely supported sequences are automatic. -/
theorem exAO_finSupp_isAuto {R : Type*} [AddCommMonoid R] (v : ℕ → R) (M : ℕ)
    (hv : ∀ j, M < j → v j = 0) : cubAL_IsAuto (cubAL_ofSeq v) := by
  have h := cubAL_isAuto_finset_sum (Finset.range (M + 1))
    (fun i ↦ cubAL_ofSeq fun j : ℕ ↦ if j = i then v i else 0)
    (fun i _ ↦ exAO_delta_isAuto i (v i))
  have heq : (∑ i ∈ Finset.range (M + 1), cubAL_ofSeq fun j : ℕ ↦ if j = i then v i else 0) =
      cubAL_ofSeq v := by
    funext x
    rw [Finset.sum_apply]
    simp only [cubAL_ofSeq]
    rw [Finset.sum_ite_eq (Finset.range (M + 1)) (x 0) v]
    by_cases hx : x 0 ∈ Finset.range (M + 1)
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      rw [Finset.mem_range] at hx
      exact (hv (x 0) (by omega)).symm
  rw [← heq]
  exact h

/-- Products of two automatic sequences in separate indices: `(n, j) ↦ u(n) v(j)` is jointly
automatic. -/
theorem exAO_prod_isAuto {R : Type*} [Mul R] (u v : ℕ → R)
    (hu : cubAL_IsAuto (cubAL_ofSeq u)) (hv : cubAL_IsAuto (cubAL_ofSeq v)) :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ u (z 0) * v (z 1)) :=
  cubAL_isAuto_map₂ (fun a b : R ↦ a * b)
    (cubAL_isAuto_proj (fun _ : Fin 1 ↦ (0 : Fin 2)) hu)
    (cubAL_isAuto_proj (fun _ : Fin 1 ↦ (1 : Fin 2)) hv)

/-- The row `n ↦ f(n, 0)` of an automatic two-index array is an automatic sequence. -/
theorem exAO_row_isAuto {R : Type*} (f : (Fin 2 → ℕ) → R) (hf : cubAL_IsAuto f) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ f ![n, 0]) := by
  refine (hf.image fun g (n : Fin 1 → ℕ) ↦ g ![n 0, 0]).subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  refine ⟨fun m ↦ f (fun i ↦ 2 ^ e * m i + ![r 0, 0] i), ⟨e, ![r 0, 0], ?_, rfl⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hr 0
    · simp
  · funext n
    simp only [cubAL_ofSeq]
    congr 1
    funext i
    fin_cases i <;> simp

/-- For fixed `j`, the sequence `n ↦ f(n, j)` cut out of an automatic two-index array is
automatic: with `j = 2^e q + s`, `s < 2^e`, a kernel element `n ↦ f(2^e n + r, j)` is
`n ↦ g(n, q)` for a kernel element `g` of `f` and some `q ≤ j`. -/
theorem exAO_col_isAuto {R : Type*} (f : (Fin 2 → ℕ) → R) (hf : cubAL_IsAuto f) (j : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ f ![n, j]) := by
  have hfin : (cubAL_kernel f ×ˢ (↑(Finset.range (j + 1)) : Set ℕ)).Finite :=
    hf.prod (Finset.finite_toSet _)
  refine (hfin.image fun x (n : Fin 1 → ℕ) ↦ x.1 ![n 0, x.2]).subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  refine ⟨(fun m ↦ f (fun i ↦ 2 ^ e * m i + ![r 0, j % 2 ^ e] i), j / 2 ^ e),
    ⟨⟨e, ![r 0, j % 2 ^ e], ?_, rfl⟩, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hr 0
    · exact Nat.mod_lt _ (by positivity)
  · rw [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_self j _)
  · funext n
    simp only [cubAL_ofSeq]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact Nat.div_add_mod j (2 ^ e)

/-! ### Shifts of the first index -/

/-- Shifting the first index preserves automaticity: if `f` is automatic, so is
`(n, j) ↦ f(n + 1, j)` (a kernel element `f(2^e n + r₀ + 1, 2^e j + r₁)` of the shifted array
is a kernel element of `f` if `r₀ + 1 < 2^e`, and the shift of one if `r₀ + 1 = 2^e`). -/
theorem exAO_shift_isAuto {R : Type*} (f : (Fin 2 → ℕ) → R) (hf : cubAL_IsAuto f) :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ f ![z 0 + 1, z 1]) := by
  have hfin : (cubAL_kernel f ∪
      (fun g (z : Fin 2 → ℕ) ↦ g ![z 0 + 1, z 1]) '' cubAL_kernel f).Finite :=
    hf.union (hf.image _)
  refine hfin.subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  by_cases h : r 0 + 1 < 2 ^ e
  · left
    refine ⟨e, ![r 0 + 1, r 1], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact h
      · exact hr 1
    · funext z
      change f ![2 ^ e * z 0 + r 0 + 1, 2 ^ e * z 1 + r 1] =
        f fun i ↦ 2 ^ e * z i + ![r 0 + 1, r 1] i
      refine congrArg f (funext fun i ↦ ?_)
      fin_cases i
      · exact add_assoc _ _ _
      · rfl
  · right
    have h2 : r 0 + 1 = 2 ^ e := by
      have := hr 0
      omega
    refine ⟨fun m ↦ f (fun i ↦ 2 ^ e * m i + ![0, r 1] i), ⟨e, ![0, r 1], ?_, rfl⟩, ?_⟩
    · intro i
      fin_cases i
      · exact Nat.pos_of_neZero _
      · exact hr 1
    · funext z
      change f (fun i ↦ 2 ^ e * ![z 0 + 1, z 1] i + ![0, r 1] i) =
        f ![2 ^ e * z 0 + r 0 + 1, 2 ^ e * z 1 + r 1]
      refine congrArg f (funext fun i ↦ ?_)
      fin_cases i
      · change 2 ^ e * (z 0 + 1) + 0 = 2 ^ e * z 0 + r 0 + 1
        rw [add_assoc (2 ^ e * z 0), h2]
        ring
      · rfl

/-- Conversely, if the row `n = 0` of `f` vanishes and the shifted array `(n, j) ↦ f(n + 1, j)`
is automatic, then `f` is automatic. -/
theorem exAO_unshift_isAuto {R : Type*} [Zero R] (f : (Fin 2 → ℕ) → R)
    (h0 : ∀ j : ℕ, f ![0, j] = 0)
    (hf : cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ f ![z 0 + 1, z 1])) : cubAL_IsAuto f := by
  have hfin : (cubAL_kernel (fun z : Fin 2 → ℕ ↦ f ![z 0 + 1, z 1]) ∪
      (fun g (z : Fin 2 → ℕ) ↦ if z 0 = 0 then 0 else g ![z 0 - 1, z 1]) ''
        cubAL_kernel (fun z : Fin 2 → ℕ ↦ f ![z 0 + 1, z 1])).Finite :=
    hf.union (hf.image _)
  refine hfin.subset ?_
  rintro k ⟨e, r, hr, rfl⟩
  have he : 0 < 2 ^ e := Nat.pos_of_neZero _
  by_cases h : r 0 = 0
  · right
    refine ⟨fun m ↦ (fun z : Fin 2 → ℕ ↦ f ![z 0 + 1, z 1])
      (fun i ↦ 2 ^ e * m i + ![2 ^ e - 1, r 1] i), ⟨e, ![2 ^ e - 1, r 1], ?_, rfl⟩, ?_⟩
    · intro i
      fin_cases i
      · exact Nat.sub_lt he one_pos
      · exact hr 1
    · funext z
      by_cases hz : z 0 = 0
      · have harg : (fun i ↦ 2 ^ e * z i + r i) = ![0, 2 ^ e * z 1 + r 1] := by
          funext i
          fin_cases i
          · change 2 ^ e * z 0 + r 0 = 0
            rw [hz, h, mul_zero]
          · rfl
        change (if z 0 = 0 then (0 : R) else _) = f fun i ↦ 2 ^ e * z i + r i
        rw [harg, h0]
        simp only [hz, ↓reduceIte]
      · obtain ⟨w, hw⟩ : ∃ w, z 0 = w + 1 := ⟨z 0 - 1, by omega⟩
        change (if z 0 = 0 then (0 : R) else
          f ![2 ^ e * (z 0 - 1) + (2 ^ e - 1) + 1, 2 ^ e * z 1 + r 1]) =
            f fun i ↦ 2 ^ e * z i + r i
        simp only [hz, ↓reduceIte]
        refine congrArg f (funext fun i ↦ ?_)
        fin_cases i
        · change 2 ^ e * (z 0 - 1) + (2 ^ e - 1) + 1 = 2 ^ e * z 0 + r 0
          rw [h, hw, Nat.add_sub_cancel, add_assoc, Nat.sub_add_cancel he]
          ring
        · rfl
  · left
    refine ⟨e, ![r 0 - 1, r 1], ?_, ?_⟩
    · intro i
      fin_cases i
      · have := hr 0
        change r 0 - 1 < 2 ^ e
        omega
      · exact hr 1
    · funext z
      change f (fun i ↦ 2 ^ e * z i + r i) =
        f ![2 ^ e * z 0 + (r 0 - 1) + 1, 2 ^ e * z 1 + r 1]
      refine congrArg f (funext fun i ↦ ?_)
      fin_cases i
      · change 2 ^ e * z 0 + r 0 = 2 ^ e * z 0 + (r 0 - 1) + 1
        omega
      · rfl

end Ising3D
