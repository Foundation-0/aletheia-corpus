import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Definitions
import Ising.Shared.DifferentialEquations.Linear.ODEOfFormal
import Ising.Shared.DifferentialEquations.Linear.ODETaylorBound
import Ising.Shared.Analysis.Convergence.AnalyticExtension
import Ising.Shared.DifferentialEquations.Linear.TranscendentalSingularity

/-!
# Local theory at a regular singular point: definitions and basic API

Vocabulary for the real-variable Frobenius theory to the left of a regular singular point `a`
with rational exponents.  Throughout, the local variable is `s = a - t > 0`.

* `HasRationalLocalExpansion g a` — the interface predicate (verbatim from the challenge file);
* `frobTheta` — Euler's operator `θ = s d/ds`;
* `frobThetaOp m n` — the `θ`-operator `Σ_{j ≤ n} m_j(s) θ^j`;
* `frobIndicial m n` — its indicial polynomial `Σ_{j ≤ n} m_j(0) X^j` at `0`;
* `FrobFuchsRat m n R` — coefficients analytic at `0`, `m_n(0) ≠ 0`, and the indicial polynomial
  splits with the rational roots `R` (with multiplicity);
* `frobExpSum I h` — the finite sum `Σ_{(λ,k) ∈ I} s^λ log^k s · h_{λ,k}(s)`;
* `FrobRatExp f` — `f` agrees with such a sum (coefficients analytic at `0`) on a right
  neighbourhood of `0`;
* `frobTc f m` — the `m`-th Taylor coefficient of `f` at `0`.

All statements of this file are proved.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- To the left of `a` the function `g` is a finite sum `Σ (a - t)^λ log^k(a - t) h_{λ,k}(t)`
with rational exponents `λ` and functions `h_{λ,k}` analytic at `a`. -/
def HasRationalLocalExpansion (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ), (∀ i ∈ I, AnalyticAt ℝ (h i) a) ∧
    ∀ᶠ t in 𝓝[<] a,
      g t = ∑ i ∈ I, (a - t) ^ ((i.1 : ℚ) : ℝ) * Real.log (a - t) ^ i.2 * h i t

/-! ## Euler's operator -/

/-- Euler's operator `θ = s d/ds` on real functions. -/
noncomputable def frobTheta (f : ℝ → ℝ) : ℝ → ℝ := fun s ↦ s * deriv f s

/-- The `θ`-operator `Σ_{j ≤ n} m_j(s) θ^j` applied to `f`, evaluated at `s`. -/
noncomputable def frobThetaOp (m : ℕ → ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), m j s * (frobTheta^[j] f) s

/-- The indicial polynomial at `0` of the `θ`-operator `Σ_{j ≤ n} m_j(s) θ^j`:
`Σ_{j ≤ n} m_j(0) X^j`. -/
noncomputable def frobIndicial (m : ℕ → ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (m j 0) * X ^ j

/-- The `θ`-operator `Σ_{j ≤ n} m_j(s) θ^j` is Fuchsian at `0` with rational exponents `R`:
its coefficients are analytic at `0`, the leading coefficient does not vanish at `0`, and the
indicial polynomial is `m_n(0) · Π_{r ∈ R} (X - r)`. -/
structure FrobFuchsRat (m : ℕ → ℝ → ℝ) (n : ℕ) (R : Multiset ℚ) : Prop where
  /-- The coefficients `m_j`, `j ≤ n`, are analytic at `0`. -/
  analyticAt : ∀ j ≤ n, AnalyticAt ℝ (m j) 0
  /-- The leading coefficient does not vanish at `0`. -/
  lead_ne : m n 0 ≠ 0
  /-- There are exactly `n` exponents (with multiplicity). -/
  card_eq : Multiset.card R = n
  /-- The indicial polynomial splits with the rational roots `R`. -/
  indicial_eq : frobIndicial m n = C (m n 0) * (R.map fun r : ℚ ↦ X - C (r : ℝ)).prod

/-- `θ f (s) = s f'(s)`. -/
theorem frobTheta_apply (f : ℝ → ℝ) (s : ℝ) : frobTheta f s = s * deriv f s := rfl

/-- `θ f` vanishes at `0` for every `f` (no regularity needed). -/
theorem frobTheta_apply_zero (f : ℝ → ℝ) : frobTheta f 0 = 0 := by
  simp [frobTheta]

/-- Every iterate `θ^{j+1} f` vanishes at `0`. -/
theorem frobTheta_iterate_succ_apply_zero (f : ℝ → ℝ) (j : ℕ) : (frobTheta^[j + 1] f) 0 = 0 := by
  rw [Function.iterate_succ_apply']
  exact frobTheta_apply_zero _

/-- `θ` of a constant function is `0`. -/
theorem frobTheta_const (c : ℝ) : frobTheta (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by
  funext s
  simp [frobTheta]

/-- `θ^{j+1}` of a constant function is `0`. -/
theorem frobTheta_iterate_succ_const (c : ℝ) (j : ℕ) :
    frobTheta^[j + 1] (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by
  induction j with
  | zero => simpa using frobTheta_const c
  | succ j ih => rw [Function.iterate_succ_apply', ih]; exact frobTheta_const 0

/-- **L0.1 (one step).** `θ` respects local equality of functions. -/
theorem frobTheta_congr {f g : ℝ → ℝ} {s : ℝ} (h : f =ᶠ[𝓝 s] g) :
    frobTheta f =ᶠ[𝓝 s] frobTheta g := by
  filter_upwards [h.deriv] with x hx
  simp only [frobTheta, hx]

/-- **L0.1.** The iterates of `θ` respect local equality of functions. -/
theorem frobTheta_iterate_congr {f g : ℝ → ℝ} {s : ℝ} (h : f =ᶠ[𝓝 s] g) (j : ℕ) :
    frobTheta^[j] f =ᶠ[𝓝 s] frobTheta^[j] g := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact frobTheta_congr ih

/-- **L0.2 (one step).** `θ` preserves analyticity at a point. -/
theorem frobTheta_analyticAt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (frobTheta f) x :=
  analyticAt_id.mul hf.deriv

/-- **L0.2.** The iterates of `θ` preserve analyticity at a point. -/
theorem frobTheta_iterate_analyticAt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (j : ℕ) :
    AnalyticAt ℝ (frobTheta^[j] f) x := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact frobTheta_analyticAt ih

/-- **L0.2 (sets).** The iterates of `θ` preserve analyticity on a set. -/
theorem frobTheta_iterate_analyticOnNhd {f : ℝ → ℝ} {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U)
    (j : ℕ) : AnalyticOnNhd ℝ (frobTheta^[j] f) U :=
  fun x hx ↦ frobTheta_iterate_analyticAt (hf x hx) j

/-- The value of a `θ`-operator at `s` only depends on the germ of the function at `s`. -/
theorem frobThetaOp_congr (m : ℕ → ℝ → ℝ) (n : ℕ) {f g : ℝ → ℝ} {s : ℝ} (h : f =ᶠ[𝓝 s] g) :
    frobThetaOp m n f s = frobThetaOp m n g s := by
  unfold frobThetaOp
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(frobTheta_iterate_congr h j).eq_of_nhds]

/-- A `θ`-operator of order `0` is multiplication by `m_0`. -/
theorem frobThetaOp_zero (m : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    frobThetaOp m 0 f s = m 0 s * f s := by
  simp [frobThetaOp]

/-- Splitting off the order-`0` term:
`Σ_{j ≤ n+1} m_j θ^j f = m_0 f + Σ_{k ≤ n} m_{k+1} θ^k (θ f)`. -/
theorem frobThetaOp_succ (m : ℕ → ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    frobThetaOp m (n + 1) f s =
      m 0 s * f s + frobThetaOp (fun k ↦ m (k + 1)) n (frobTheta f) s := by
  unfold frobThetaOp
  rw [Finset.sum_range_succ', add_comm]
  simp [Function.iterate_succ_apply]

/-! ## The indicial polynomial -/

/-- The coefficients of the indicial polynomial. -/
theorem frobIndicial_coeff (m : ℕ → ℝ → ℝ) (n j : ℕ) :
    (frobIndicial m n).coeff j = if j ≤ n then m j 0 else 0 := by
  simp only [frobIndicial, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hj
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hj
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have : j ≠ b := fun hjb ↦ h (hjb ▸ hb')
    simp [this]

/-- The value of the indicial polynomial: `P₀(x) = Σ_{j ≤ n} m_j(0) x^j`. -/
theorem frobIndicial_eval (m : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (frobIndicial m n).eval x = ∑ j ∈ Finset.range (n + 1), m j 0 * x ^ j := by
  simp [frobIndicial, eval_finsetSum]

/-- The indicial polynomial has degree at most `n`. -/
theorem frobIndicial_natDegree_le (m : ℕ → ℝ → ℝ) (n : ℕ) : (frobIndicial m n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [frobIndicial_coeff]
  simp [not_le.mpr hN]

/-- The indicial polynomial has degree exactly `n` when `m_n(0) ≠ 0`. -/
theorem frobIndicial_natDegree (m : ℕ → ℝ → ℝ) (n : ℕ) (h : m n 0 ≠ 0) :
    (frobIndicial m n).natDegree = n := by
  refine le_antisymm (frobIndicial_natDegree_le m n) (le_natDegree_of_ne_zero ?_)
  rw [frobIndicial_coeff]
  simpa using h

/-- The indicial polynomial of a first-order operator with `m_0 = 0`, `m_1 = 1` is `X`. -/
theorem frobIndicial_eval_one (m : ℕ → ℝ → ℝ) (h0 : m 0 0 = 0) (h1 : m 1 0 = 1) (x : ℝ) :
    (frobIndicial m 1).eval x = x := by
  rw [frobIndicial_eval]
  simp [Finset.sum_range_succ, h0, h1]

/-- The value of the indicial polynomial of a Fuchsian operator with exponents `R`:
`P₀(x) = m_n(0) · Π_{r ∈ R} (x - r)`. -/
theorem frobFuchsRat_eval {m : ℕ → ℝ → ℝ} {n : ℕ} {R : Multiset ℚ} (hF : FrobFuchsRat m n R)
    (x : ℝ) :
    (frobIndicial m n).eval x = m n 0 * (R.map fun r : ℚ ↦ x - (r : ℝ)).prod := by
  rw [hF.indicial_eq, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ ↦ ?_
  simp

/-- Every exponent is a root of the indicial polynomial. -/
theorem frobFuchsRat_eval_eq_zero {m : ℕ → ℝ → ℝ} {n : ℕ} {R : Multiset ℚ}
    (hF : FrobFuchsRat m n R) {r : ℚ} (hr : r ∈ R) : (frobIndicial m n).eval (r : ℝ) = 0 := by
  rw [frobFuchsRat_eval hF, mul_eq_zero]
  right
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, sub_self _⟩)

/-- The indicial polynomial does not vanish away from the exponents. -/
theorem frobFuchsRat_eval_ne_zero {m : ℕ → ℝ → ℝ} {n : ℕ} {R : Multiset ℚ}
    (hF : FrobFuchsRat m n R) {x : ℝ} (hx : ∀ r ∈ R, x ≠ (r : ℝ)) :
    (frobIndicial m n).eval x ≠ 0 := by
  rw [frobFuchsRat_eval hF]
  refine mul_ne_zero hF.lead_ne (Multiset.prod_ne_zero ?_)
  intro h0
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0
  exact hx r hr (sub_eq_zero.mp hr0)

/-- **No resonance above the top exponent.** If `ρ` bounds all exponents from above, the
indicial polynomial does not vanish at `ρ + N` for `N ≥ 1`. -/
theorem frobFuchsRat_eval_add_natCast_ne_zero {m : ℕ → ℝ → ℝ} {n : ℕ} {R : Multiset ℚ}
    (hF : FrobFuchsRat m n R) {ρ : ℚ} (hρ : ∀ r ∈ R, r ≤ ρ) (N : ℕ) (hN : 1 ≤ N) :
    (frobIndicial m n).eval ((ρ : ℝ) + N) ≠ 0 := by
  refine frobFuchsRat_eval_ne_zero hF fun r hr h ↦ ?_
  have h1 : (r : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ r hr
  have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- A Fuchsian operator of positive order has a largest exponent. -/
theorem frobFuchsRat_exists_max {m : ℕ → ℝ → ℝ} {n : ℕ} {R : Multiset ℚ}
    (hF : FrobFuchsRat m (n + 1) R) : ∃ ρ ∈ R, ∀ r ∈ R, r ≤ ρ := by
  have hR : R ≠ 0 := by
    intro h
    have := hF.card_eq
    simp [h] at this
  exact Multiset.exists_max_image (fun r : ℚ ↦ r) hR

/-! ## The expansion class -/

/-- The finite sum `Σ_{(λ,k) ∈ I} s^λ log^k s · h_{λ,k}(s)` with rational exponents `λ`. -/
noncomputable def frobExpSum (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ I, s ^ ((i.1 : ℚ) : ℝ) * Real.log s ^ i.2 * h i s

/-- The expansion class at `0⁺`: on a right neighbourhood of `0`, `f` is a finite sum
`Σ s^λ log^k s · h_{λ,k}(s)` with rational `λ` and `h_{λ,k}` analytic at `0`. -/
def FrobRatExp (f : ℝ → ℝ) : Prop :=
  ∃ (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ), (∀ i ∈ I, AnalyticAt ℝ (h i) 0) ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), f s = frobExpSum I h s

/-- The empty sum. -/
theorem frobExpSum_empty (h : ℚ × ℕ → ℝ → ℝ) (s : ℝ) : frobExpSum ∅ h s = 0 := by
  simp [frobExpSum]

/-- The sum with the single term `(λ, k)`. -/
theorem frobExpSum_singleton (i : ℚ × ℕ) (h : ℚ × ℕ → ℝ → ℝ) (s : ℝ) :
    frobExpSum {i} h s = s ^ ((i.1 : ℚ) : ℝ) * Real.log s ^ i.2 * h i s := by
  simp [frobExpSum]

/-- A property holds on a right neighbourhood of `0` iff it holds on some interval `(0, r)`. -/
theorem frob_eventually_nhdsGT_zero_iff {p : ℝ → Prop} :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), p s) ↔ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r, p s := by
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
  constructor
  · rintro ⟨u, hu, hsub⟩
    exact ⟨u, hu, fun s hs ↦ hsub hs⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun s hs ↦ h s hs⟩

/-- Membership in the expansion class only depends on the germ at `0⁺`. -/
theorem frobRatExp_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝[>] (0 : ℝ)] g) (hg : FrobRatExp g) :
    FrobRatExp f := by
  obtain ⟨I, c, hc, hI⟩ := hg
  refine ⟨I, c, hc, ?_⟩
  filter_upwards [h, hI] with s h1 h2
  rw [h1, h2]

/-- A function agreeing with a member of the class on some `(0, r)` is in the class. -/
theorem frobRatExp_of_eqOn {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ Set.Ioo 0 r, f s = g s) (hg : FrobRatExp g) : FrobRatExp f :=
  frobRatExp_congr (frob_eventually_nhdsGT_zero_iff.mpr ⟨r, hr, h⟩) hg

/-- Unfolding the class with an explicit interval. -/
theorem frobRatExp_iff {f : ℝ → ℝ} :
    FrobRatExp f ↔ ∃ (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ),
      (∀ i ∈ I, AnalyticAt ℝ (h i) 0) ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r, f s = frobExpSum I h s := by
  simp only [FrobRatExp, frob_eventually_nhdsGT_zero_iff]

/-- An explicit sum with analytic coefficients is in the class. -/
theorem frobRatExp_expSum (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ)
    (hh : ∀ i ∈ I, AnalyticAt ℝ (h i) 0) : FrobRatExp (frobExpSum I h) :=
  ⟨I, h, hh, Filter.Eventually.of_forall fun _ ↦ rfl⟩

/-- The zero function is in the class. -/
theorem frobRatExp_zero : FrobRatExp (fun _ ↦ 0) :=
  ⟨∅, fun _ _ ↦ 0, by simp, Filter.Eventually.of_forall fun s ↦ by simp [frobExpSum]⟩

/-- A single term `s^λ log^k s · H(s)` with `H` analytic at `0` is in the class. -/
theorem frobRatExp_rpow_mul_log_pow_mul (lam : ℚ) (k : ℕ) {H : ℝ → ℝ} (hH : AnalyticAt ℝ H 0) :
    FrobRatExp (fun s ↦ s ^ (lam : ℝ) * Real.log s ^ k * H s) :=
  ⟨{(lam, k)}, fun _ ↦ H, fun _ _ ↦ hH,
    Filter.Eventually.of_forall fun s ↦ by simp [frobExpSum]⟩

/-- The class is closed under multiplication by a constant. -/
theorem frobRatExp_const_mul (c : ℝ) {F : ℝ → ℝ} (hF : FrobRatExp F) :
    FrobRatExp (fun s ↦ c * F s) := by
  obtain ⟨I, h, hh, hI⟩ := hF
  refine ⟨I, fun i s ↦ c * h i s, fun i hi ↦ analyticAt_const.mul (hh i hi), ?_⟩
  filter_upwards [hI] with s hs
  rw [hs, frobExpSum, frobExpSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A single term `s^ρ φ(s)` with `φ` analytic at `0` is in the class. -/
theorem frobRatExp_rpow_mul_analyticAt (ρ : ℚ) {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) :
    FrobRatExp (fun s ↦ s ^ (ρ : ℝ) * φ s) :=
  ⟨{(ρ, 0)}, fun _ ↦ φ, fun _ _ ↦ hφ,
    Filter.Eventually.of_forall fun s ↦ by simp [frobExpSum]⟩

/-! ## Change of variable `s = a - t` -/

/-- `t ↦ a - t` maps left neighbourhoods of `a` to right neighbourhoods of `0`. -/
theorem frob_tendsto_sub_nhdsLT (a : ℝ) : Tendsto (fun t : ℝ ↦ a - t) (𝓝[<] a) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ ↦ a - t) (𝓝 a) (𝓝 (a - a)) :=
      (continuous_const.sub continuous_id).tendsto a
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr (Set.mem_Iio.mp ht)

/-- `s ↦ a - s` maps right neighbourhoods of `0` to left neighbourhoods of `a`. -/
theorem frob_tendsto_sub_nhdsGT (a : ℝ) : Tendsto (fun s : ℝ ↦ a - s) (𝓝[>] 0) (𝓝[<] a) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ ↦ a - s) (𝓝 0) (𝓝 (a - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_lt_self a (Set.mem_Ioi.mp hs)

/-- **E.6.** `g` has a rational local expansion to the left of `a` iff `s ↦ g (a - s)` is in
the expansion class at `0⁺`. -/
theorem hasRationalLocalExpansion_iff_frobRatExp (g : ℝ → ℝ) (a : ℝ) :
    HasRationalLocalExpansion g a ↔ FrobRatExp (fun s ↦ g (a - s)) := by
  constructor
  · rintro ⟨I, h, hh, hI⟩
    refine ⟨I, fun i s ↦ h i (a - s), fun i hi ↦ ?_, ?_⟩
    · have h1 : AnalyticAt ℝ (fun s : ℝ ↦ a - s) 0 := analyticAt_const.sub analyticAt_id
      exact AnalyticAt.comp_of_eq (hh i hi) h1 (sub_zero a)
    · filter_upwards [(frob_tendsto_sub_nhdsGT a).eventually hI] with s hs
      simpa [frobExpSum] using hs
  · rintro ⟨I, h, hh, hI⟩
    refine ⟨I, fun i t ↦ h i (a - t), fun i hi ↦ ?_, ?_⟩
    · have h1 : AnalyticAt ℝ (fun t : ℝ ↦ a - t) a := analyticAt_const.sub analyticAt_id
      exact AnalyticAt.comp_of_eq (hh i hi) h1 (sub_self a)
    · filter_upwards [(frob_tendsto_sub_nhdsLT a).eventually hI] with t ht
      simpa [frobExpSum] using ht

/-! ## Taylor coefficients at `0` -/

/-- The `m`-th Taylor coefficient of `f` at `0`: `f^{(m)}(0) / m!`. -/
noncomputable def frobTc (f : ℝ → ℝ) (m : ℕ) : ℝ := iteratedDeriv m f 0 / m.factorial

/-- **TC.0.** The `0`-th Taylor coefficient is the value at `0`. -/
theorem frobTc_zero (f : ℝ → ℝ) : frobTc f 0 = f 0 := by
  simp [frobTc]

/-- Taylor coefficients only depend on the germ at `0`. -/
theorem frobTc_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (m : ℕ) : frobTc f m = frobTc g m := by
  rw [frobTc, frobTc, h.iteratedDeriv_eq m]

/-- The indicial polynomial in terms of Taylor coefficients:
`P₀(x) = Σ_{j ≤ n} tc(m_j, 0) x^j`. -/
theorem frobIndicial_eval_eq_sum_frobTc (m : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (frobIndicial m n).eval x = ∑ j ∈ Finset.range (n + 1), frobTc (m j) 0 * x ^ j := by
  simp [frobIndicial_eval, frobTc_zero]

end Ising3D
