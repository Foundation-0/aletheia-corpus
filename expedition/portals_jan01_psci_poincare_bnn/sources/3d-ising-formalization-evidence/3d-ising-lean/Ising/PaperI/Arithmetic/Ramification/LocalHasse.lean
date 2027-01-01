import Ising.PaperI.Arithmetic.Ramification.LocalDifferent
import Ising.PaperI.Arithmetic.Ramification.LocalTaylor

/-!
# Stage L3b: Lemma `lem:local` (local Hasse bound)

**Lemma `lem:local`** (tex l.1901-1907): for a finite separable extension `E` of `𝔽₂((1/x))`
with integral valuation `v`, ramification index `e`, different exponent `δ` and
`η = δ + 1 - e`, `v(x^j D_x^{[j]} h / h) ≥ -(2j - 1) η` for `j ≥ 1`, `h ≠ 0`
(`combRD_lem_local`; multiplicative form `combRD_lem_local_val`).

Locked statement: `combRD_hasse_core`, a self-contained valuation-algebra induction (no field
theory): if `σ : K →+* K⟦Z⟧` lifts the identity, `t` is a uniformiser with `K = K² ⊕ K² t`
without cancellation, `w = a_w² + b_w² t` has `σ_j(w) = w` for all `j`, `v(w) = exp(-e)`,
`v(b_w²) ≥ exp(-δ)` and `e ≤ δ + 1`, then `v(σ_j g) ≤ v(g) exp((2j-1)(δ + 1 - e))`.

Route of the core (strong induction on `j`, all `g` at once; `η = δ + 1 - e ≥ 0`):
1. `t`: apply `σ` to `w = a_w² + b_w² t` and take `[Z^j]` (square rule
   `combRD_locHasse_coeff_sq`, proved here so that the core uses no other locked statement):
   `b_w² σ_j(t) = w + [j even] σ_{j/2}(a_w)² + Σ_{i even, 2 ≤ i ≤ j} σ_{i/2}(b_w)² σ_{j-i}(t)`;
   each term is `≤ v(b_w²) exp(-1 + (2j-1)η)`, using `v(a_w)² ≤ exp(-e)` (no cancellation
   in `w`), `v(b_w²) ≥ exp(-δ)` and the induction hypothesis at levels `< j`.
2. general `g = a² + b² t`:
   `σ_j(g) = [j even] σ_{j/2}(a)² + Σ_{i even, 0 ≤ i ≤ j} σ_{i/2}(b)² σ_{j-i}(t)`, each term
   `≤ max(v(a)², v(b)² v(t)) exp((2j-1)η) = v(g) exp((2j-1)η)` by step 1 and the hypothesis.
This replaces the manuscript's compositional inversion (l.3196-3206), which needs the
Cohen structure theorem `E ≅ k'((t))`. The glue below (`σ = rescale x ∘ τ`) is complete.
Status: the core is proved (no other locked statement is used); the glue uses the locked
statements of `CombRDLocPlace`, `CombRDLocDiff` and `CombRDLocTaylor`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

/-- **The square rule in characteristic two**: `[Z^n] F² = ([Z^{n/2}] F)²` if `n` is even and
`0` otherwise (`F² = (Frobenius F)(Z²)`, Mathlib's `PowerSeries.map_frobenius_expand`). -/
theorem combRD_locHasse_coeff_sq {R : Type*} [CommRing R] [CharP R 2] (F : PowerSeries R)
    (n : ℕ) : coeff n (F ^ 2) = if 2 ∣ n then coeff (n / 2) F ^ 2 else 0 := by
  have hexp : ExpChar R 2 := ExpChar.prime Nat.prime_two
  have h := map_frobenius_expand (R := R) 2 two_ne_zero (f := F)
  rw [← h, coeff_map, coeff_expand]
  split_ifs with hd
  · rw [frobenius_def]
  · rw [map_zero]

/-- **The core induction of `lem:local`** (valuation algebra in characteristic two): if
`σ : K →+* K⟦Z⟧` lifts the identity, `K = K² + K² t` without cancellation for a uniformiser `t`,
and `w = a_w² + b_w² t` has `σ_j(w) = w`, `v(w) = exp(-e)`, `v(b_w²) ≥ exp(-δ)`, `e ≤ δ + 1`,
then `v(σ_j g) ≤ v(g) exp((2j - 1)(δ + 1 - e))` for every `g` and `j ≥ 1`. -/
theorem combRD_hasse_core {K : Type*} [Field K] [CharP K 2]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (σ : K →+* PowerSeries K)
    (hσ0 : ∀ g, constantCoeff (σ g) = g) {t w aw bw : K} (ht : v t = WithZero.exp (-1))
    (hpb : ∀ g : K, ∃ a b : K, g = a ^ 2 + b ^ 2 * t)
    (hval : ∀ a b : K, v (a ^ 2 + b ^ 2 * t) = max (v a ^ 2) (v b ^ 2 * v t))
    (hσw : ∀ j, coeff j (σ w) = w) (hw : w = aw ^ 2 + bw ^ 2 * t) (e δ : ℕ)
    (hwe : v w = WithZero.exp (-(e : ℤ))) (hδ : WithZero.exp (-(δ : ℤ)) ≤ v (bw ^ 2))
    (hη : e ≤ δ + 1) (g : K) (j : ℕ) (hj : 1 ≤ j) :
    v (coeff j (σ g)) ≤ v g * WithZero.exp ((2 * j - 1) * ((δ : ℤ) + 1 - e)) := by
  set η : ℤ := (δ : ℤ) + 1 - e with hηdef
  have hη0 : 0 ≤ η := by omega
  have hc0 : ∀ f : K, coeff 0 (σ f) = f := fun f ↦ by
    rw [coeff_zero_eq_constantCoeff_apply, hσ0]
  have hsq0 : ∀ f : K, coeff 0 (σ f ^ 2) = f ^ 2 := fun f ↦ by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hσ0]
  have hbw : (0 : WithZero (Multiplicative ℤ)) < v (bw ^ 2) :=
    lt_of_lt_of_le (WithZero.exp_pos) hδ
  have haw : v aw ^ 2 ≤ v w := by
    rw [hw, hval]
    exact le_max_left _ _
  induction j using Nat.strong_induction_on generalizing g with
  | _ j IH =>
  -- the square rule at the levels `1 ≤ m ≤ j`
  have hIHsq : ∀ m, 1 ≤ m → m ≤ j → ∀ f : K,
      v (coeff m (σ f ^ 2)) ≤ v f ^ 2 * WithZero.exp ((2 * m - 2) * η) := by
    intro m hm1 hmj f
    rw [combRD_locHasse_coeff_sq]
    split_ifs with h2
    · obtain ⟨k, rfl⟩ := h2
      have hk : 1 ≤ k := by omega
      rw [Nat.mul_div_cancel_left k two_pos, map_pow]
      calc v (coeff k (σ f)) ^ 2 ≤ (v f * WithZero.exp ((2 * k - 1) * η)) ^ 2 := by
            gcongr
            exact IH k (by omega) f hk
        _ = v f ^ 2 * WithZero.exp ((2 * ((2 * k : ℕ) : ℤ) - 2) * η) := by
          rw [mul_pow, ← WithZero.exp_nsmul]
          congr 2
          push_cast
          ring
    · rw [map_zero]
      exact zero_le
  -- the uniformiser at the levels `q < j`
  have hIHt : ∀ q < j, v (coeff q (σ t)) ≤ WithZero.exp (-1 + 2 * q * η) := by
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · rw [hc0, ht]
      simp
    · calc v (coeff q (σ t)) ≤ v t * WithZero.exp ((2 * q - 1) * η) := IH q hq t hq1
        _ ≤ _ := by
          rw [ht, ← WithZero.exp_add, WithZero.exp_le_exp]
          linarith
  -- the cross terms
  have hR : ∀ f : K, v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal j).erase (0, j),
      coeff x.1 (σ f ^ 2) * coeff x.2 (σ t)) ≤ v f ^ 2 * WithZero.exp (-1 + (2 * j - 2) * η) := by
    intro f
    refine Valuation.map_sum_le v fun x hx ↦ ?_
    obtain ⟨hx0, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : 1 ≤ x.1 := by
      rcases x with ⟨p, q⟩
      simp only [ne_eq, Prod.mk.injEq] at hx0 hx ⊢
      omega
    have hxz : (x.1 : ℤ) + x.2 = j := by exact_mod_cast hx
    rw [map_mul]
    calc _ ≤ (v f ^ 2 * WithZero.exp ((2 * x.1 - 2) * η)) *
          WithZero.exp (-1 + 2 * x.2 * η) :=
          mul_le_mul' (hIHsq x.1 h1 (by omega) f) (hIHt x.2 (by omega))
      _ = _ := by
        rw [mul_assoc, ← WithZero.exp_add]
        congr 2
        linear_combination (2 * η) * hxz
  -- the expansion of `σ_j(a² + b² t)`
  have hsplit : ∀ a b : K, coeff j (σ (a ^ 2 + b ^ 2 * t)) = coeff j (σ a ^ 2) +
      b ^ 2 * coeff j (σ t) + ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal j).erase (0, j),
        coeff x.1 (σ b ^ 2) * coeff x.2 (σ t) := by
    intro a b
    rw [map_add, map_mul, map_pow, map_pow, map_add, coeff_mul,
      ← Finset.add_sum_erase _ _
        (show ((0 : ℕ), j) ∈ Finset.HasAntidiagonal.antidiagonal j by simp), ← add_assoc]
    simp only [hsq0]
  -- step 1: the uniformiser at level `j`
  have hTj : v (coeff j (σ t)) ≤ WithZero.exp (-1 + (2 * j - 1) * η) := by
    have heq := hsplit aw bw
    rw [← hw, hσw j] at heq
    have hb : bw ^ 2 * coeff j (σ t) = w - coeff j (σ aw ^ 2) -
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal j).erase (0, j),
          coeff x.1 (σ bw ^ 2) * coeff x.2 (σ t) := by
      rw [heq]
      ring
    have hle : v (bw ^ 2 * coeff j (σ t)) ≤
        v (bw ^ 2) * WithZero.exp (-1 + (2 * j - 1) * η) := by
      rw [hb]
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
      · rw [hwe]
        calc WithZero.exp (-(e : ℤ)) ≤ WithZero.exp (-(δ : ℤ)) *
              WithZero.exp (-1 + (2 * j - 1) * η) := by
              rw [← WithZero.exp_add, WithZero.exp_le_exp]
              have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
              have : (0 : ℤ) ≤ (2 * j - 2) * η := mul_nonneg (by linarith) hη0
              linarith
          _ ≤ _ := mul_le_mul' hδ le_rfl
      · calc v (coeff j (σ aw ^ 2)) ≤ v aw ^ 2 * WithZero.exp ((2 * j - 2) * η) :=
              hIHsq j hj le_rfl aw
          _ ≤ v w * WithZero.exp ((2 * j - 2) * η) := mul_le_mul' haw le_rfl
          _ ≤ WithZero.exp (-(δ : ℤ)) * WithZero.exp (-1 + (2 * j - 1) * η) := by
              rw [hwe, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp]
              linarith
          _ ≤ _ := mul_le_mul' hδ le_rfl
      · calc _ ≤ v bw ^ 2 * WithZero.exp (-1 + (2 * j - 2) * η) := hR bw
          _ ≤ _ := by
              rw [map_pow]
              refine mul_le_mul' le_rfl ?_
              rw [WithZero.exp_le_exp]
              linarith
    rw [map_mul] at hle
    exact (mul_le_mul_iff_right₀ hbw).mp hle
  -- step 2: a general element
  obtain ⟨a, b, rfl⟩ := hpb g
  rw [hsplit, hval]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · calc _ ≤ v a ^ 2 * WithZero.exp ((2 * j - 2) * η) := hIHsq j hj le_rfl a
      _ ≤ _ := by
        refine mul_le_mul' (le_max_left _ _) ?_
        rw [WithZero.exp_le_exp]
        linarith
  · rw [map_mul, map_pow]
    calc _ ≤ v b ^ 2 * WithZero.exp (-1 + (2 * j - 1) * η) := mul_le_mul' le_rfl hTj
      _ = (v b ^ 2 * v t) * WithZero.exp ((2 * j - 1) * η) := by
        rw [ht, mul_assoc, ← WithZero.exp_add]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc _ ≤ v b ^ 2 * WithZero.exp (-1 + (2 * j - 2) * η) := hR b
      _ ≤ (v b ^ 2 * v t) * WithZero.exp ((2 * j - 1) * η) := by
        rw [ht, mul_assoc, ← WithZero.exp_add]
        refine mul_le_mul' le_rfl ?_
        rw [WithZero.exp_le_exp]
        linarith
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **Lemma `lem:local`, multiplicative form**: `v(x^j D_x^{[j]} h) ≤ v(h) exp((2j - 1) η)`. -/
theorem combRD_lem_local_val (P : HeightOneSpectrum ↥(combRD_OE E))
    (τ : E →+* PowerSeries E) (hτ : combRD_IsTaylor E τ) (h : E) (j : ℕ) (hj : 1 ≤ j) :
    P.valuation E (algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ h)) ≤
      P.valuation E h * WithZero.exp ((2 * j - 1) * combRD_locEta E P) := by
  have : CharP 𝕃 2 := modTwo_laurent_charP
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap 𝕃 E).injective 2
  obtain ⟨t, ht⟩ := combRD_loc_exists_uniformizer E P
  obtain ⟨aw, bw, hw⟩ := combRD_loc_pbasis E P ht (algebraMap 𝕃 E combRD_ww)
  set x := algebraMap 𝕃 E combRD_xw with hx
  let σ : E →+* PowerSeries E := (PowerSeries.rescale x).comp τ
  have hσj : ∀ g (i : ℕ), coeff i (σ g) = x ^ i * coeff i (τ g) := fun g i ↦ by
    simp [σ, coeff_rescale]
  have hσ0 : ∀ g, constantCoeff (σ g) = g := fun g ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, hσj, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hτ.1]
  have hσw : ∀ i, coeff i (σ (algebraMap 𝕃 E combRD_ww)) = algebraMap 𝕃 E combRD_ww := by
    intro i
    rw [hσj]
    exact combRD_taylor_coeff_w E τ hτ i
  have hη := combRD_loc_eta_nonneg E P
  unfold combRD_locEta at hη
  have key := combRD_hasse_core (P.valuation E) σ hσ0 ht (combRD_loc_pbasis E P ht)
    (combRD_loc_val_pbasis E P ht) hσw hw (combRD_locE E P) (combRD_locDelta E P)
    (combRD_loc_val_w E P) (combRD_loc_delta_ge E P ht hw) (by omega) h j hj
  rw [hσj] at key
  unfold combRD_locEta
  exact key

/-- **Lemma `lem:local` (Local Hasse bound)**, as stated (l.1901-1907): for `h ≠ 0` and `j ≥ 1`,
`x^j D_x^{[j]} h / h` is `0` or has `v ≥ -(2j - 1) η`, `η = δ + 1 - e`. Here `v = ord_P` is the
integral valuation of `E` (`P` its place, unique by `combRD_loc_unique_place`), `e`, `δ` its
ramification index and different exponent over `𝔽₂((1/x))`, and `D_x^{[j]}` the Hasse
derivatives extended to `E` (`τ`, unique by `combRD_taylor_unique`). -/
theorem combRD_lem_local (P : HeightOneSpectrum ↥(combRD_OE E)) (τ : E →+* PowerSeries E)
    (hτ : combRD_IsTaylor E τ) {h : E} (hh : h ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ h) / h = 0 ∨
      -((2 * j - 1) * combRD_locEta E P) ≤
        combRD_ord E P (algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ h) / h) := by
  by_cases hz : algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ h) / h = 0
  · exact Or.inl hz
  right
  have hv0 : P.valuation E (algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ h) / h) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hz
  have hvh : 0 < P.valuation E h := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hh
  have key := combRD_lem_local_val E P τ hτ h j hj
  have hle : P.valuation E (algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ h) / h) ≤
      WithZero.exp ((2 * j - 1) * combRD_locEta E P) := by
    rw [map_div₀, div_le_iff₀ hvh, mul_comm (WithZero.exp _) _]
    exact key
  have hlog := (WithZero.log_le_iff_le_exp hv0).mpr hle
  unfold combRD_ord
  linarith

/-- **The Hasse derivative `D_x^{[j]}` extended to `E`** (l.1902): the `j`-th coefficient of the
Taylor homomorphism (`combRD_taylor_exists`; unique by `combRD_taylor_unique`). -/
def combRD_hasseExt (j : ℕ) (h : E) : E := coeff j ((combRD_taylor_exists E).choose h)

/-- **Lemma `lem:local`** with the extended Hasse derivatives `D_x^{[j]} = combRD_hasseExt`:
`v(x^j D_x^{[j]} h / h) ≥ -(2j - 1) η` (or the quotient vanishes). -/
theorem combRD_lem_local_hasse (P : HeightOneSpectrum ↥(combRD_OE E)) {h : E} (hh : h ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) :
    algebraMap 𝕃 E combRD_xw ^ j * combRD_hasseExt E j h / h = 0 ∨
      -((2 * j - 1) * combRD_locEta E P) ≤
        combRD_ord E P (algebraMap 𝕃 E combRD_xw ^ j * combRD_hasseExt E j h / h) :=
  combRD_lem_local E P _ (combRD_taylor_exists E).choose_spec hh hj

end

end Ising3D
