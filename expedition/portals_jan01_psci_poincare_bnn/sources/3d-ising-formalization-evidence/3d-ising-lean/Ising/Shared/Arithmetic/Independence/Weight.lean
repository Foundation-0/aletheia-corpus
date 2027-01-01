import Ising.Shared.Arithmetic.Independence.Hilbert
import Ising.Shared.Arithmetic.Independence.Descent
import Ising.Shared.Arithmetic.Integrality.AlgebraicBoundedPrimes

/-!
# Lemma 7.2 of the article: the weighted Hilbert bound

Let `g ∈ 1 + zℤ⟦z⟧`, `h = g'/g`, and suppose that `z, h, h', …, h^{(r)}` are algebraically
dependent over `ℚ`. Then the weighted spans of the reduction `ḡ` have dimension
`dim_{F₂} 𝒲_{ḡ}(N) = O((N + 1)^{r+1})` (`artIndep_weight_upper`, stage Z1).

Proof (Section 7 of the article, made effective):
* Let `y₀ = z`, `y_{i+1} = h^{(i)}` (`artIndep_jets`) and let `m + 1` be the largest number with
  `y₀, …, y_m` algebraically independent. Then `y_{m+1}` is a simple root of a polynomial `P`
  over `B = ℚ[y₀, …, y_m]`, with separant `S = P'(y_{m+1}) ≠ 0`, and differentiating
  `P(y_{m+1}) = 0` gives `S · y_{m+2} ∈ ℚ[y₀, …, y_{m+1}]`.
* On `ℚ[y₀, …, y_{m+1}]` the box filtration (`ArtIndepHilbert`) has `dim = O((D + 1)^{m+1})`
  and `S · d(box(D)) ⊆ box(D + c₀)`. With `c = 2s + c₀ + 1` (`S ∈ box(s)`) the spaces
  `𝓕_j = {x : S^{2j} x ∈ box(c j)}` are multiplicative and stable under `x ↦ x'` (raising `j`
  by one); they contain `z`, `h` and, by the recursion `(j + 1) a_{j+1} = a_j' + h a_j`, the
  jets `a_j = ∂^{[j]} g / g`. Hence every monomial of weight `≤ N` lies in `𝓕_N`, of dimension
  `≤ dim box(c N)` (`artIndep_weight_upper_rat`).
* Reduction modulo two does not increase dimensions: `F₂`-independent reductions of integral
  series are `ℤ`-, hence `ℚ`-independent (`artIndep_finrank_modTwo_le`).
-/

noncomputable section

open PowerSeries
open scoped Polynomial

namespace Ising3D

/-! ## The jets `z, h, h', h'', …` -/

/-- The jets `y₀ = z`, `y_{i+1} = h^{(i)}` of a power series `h`. -/
def artIndep_jets (h : ℚ⟦X⟧) (i : ℕ) : ℚ⟦X⟧ :=
  if i = 0 then X else (fun f : ℚ⟦X⟧ ↦ PowerSeries.derivative f)^[i - 1] h

/-- `y₀ = z`. -/
theorem artIndep_jets_zero (h : ℚ⟦X⟧) : artIndep_jets h 0 = X := by
  simp [artIndep_jets]

/-- `y_{i+1} = h^{(i)}`. -/
theorem artIndep_jets_succ (h : ℚ⟦X⟧) (i : ℕ) :
    artIndep_jets h (i + 1) = (fun f : ℚ⟦X⟧ ↦ PowerSeries.derivative f)^[i] h := by
  simp [artIndep_jets]

/-- `y₀' = 1`. -/
theorem artIndep_derivative_jets_zero (h : ℚ⟦X⟧) :
    PowerSeries.derivative (artIndep_jets h 0) = 1 := by
  rw [artIndep_jets_zero, PowerSeries.derivative_X]

/-- `y_{i+1}' = y_{i+2}`. -/
theorem artIndep_derivative_jets_succ (h : ℚ⟦X⟧) (i : ℕ) :
    PowerSeries.derivative (artIndep_jets h (i + 1)) = artIndep_jets h (i + 2) := by
  rw [artIndep_jets_succ, artIndep_jets_succ, Function.iterate_succ_apply']

/-- The variable `z` is transcendental over `ℚ` in `ℚ⟦z⟧`. -/
theorem artIndep_transcendental_X : Transcendental ℚ (X : ℚ⟦X⟧) := by
  have h : algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = (X : ℚ⟦X⟧) := by
    rw [algebraMap_polynomial_eq_coe, Polynomial.coe_X]
  rw [← h, transcendental_algebraMap_iff]
  · exact Polynomial.transcendental_X ℚ
  · intro p q hpq
    rw [algebraMap_polynomial_eq_coe, algebraMap_polynomial_eq_coe] at hpq
    exact Polynomial.coe_injective ℚ hpq

/-! ## Hasse derivatives and the jet recursion -/

/-- `(∂^{[j]} f)' = (j + 1) ∂^{[j+1]} f`. -/
theorem artIndep_derivative_hasseObsDeriv (j : ℕ) (f : ℚ⟦X⟧) :
    PowerSeries.derivative (hasseObsDeriv j f) = ((j + 1 : ℕ) : ℚ) • hasseObsDeriv (j + 1) f := by
  ext n
  rw [PowerSeries.coeff_derivative, hasseObs_coeff_deriv, PowerSeries.coeff_smul,
    hasseObs_coeff_deriv, show n + (j + 1) = n + 1 + j by ring]
  have h := Nat.choose_succ_right_eq (n + 1 + j) j
  rw [show n + 1 + j - j = n + 1 by omega] at h
  have h' : ((n + 1 + j).choose j : ℚ) * (n + 1) = (n + 1 + j).choose (j + 1) * (j + 1) := by
    exact_mod_cast h.symm
  push_cast
  linear_combination (PowerSeries.coeff (n + 1 + j) f) * h'

/-- **The jet recursion.** If `a_j g = ∂^{[j]} g` and `h = g'/g`, then
`(j + 1) a_{j+1} = a_j' + h a_j`. -/
theorem artIndep_jet_rec (g : ℚ⟦X⟧) (hg : constantCoeff g = 1) (a : ℕ → ℚ⟦X⟧)
    (ha : ∀ j, a j * g = hasseObsDeriv j g) (j : ℕ) :
    ((j + 1 : ℕ) : ℚ) • a (j + 1) =
      PowerSeries.derivative (a j) + artIndepLogDeriv g * a j := by
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  have hh : artIndepLogDeriv g * g = PowerSeries.derivative g := by
    rw [artIndepLogDeriv, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hg]; exact one_ne_zero),
      mul_one]
  refine mul_right_cancel₀ hg0 ?_
  have h1 := congrArg (fun f ↦ PowerSeries.derivative f) (ha j)
  simp only [Derivation.leibniz, smul_eq_mul, artIndep_derivative_hasseObsDeriv] at h1
  rw [smul_mul_assoc, ha (j + 1), ← h1, add_mul, mul_comm (artIndepLogDeriv g) (a j), mul_assoc,
    hh]
  ring

/-! ## Algebraic tools -/

/-- A polynomial over a subalgebra `B ⊆ C`, evaluated at `a ∈ C`, lies in `C`. -/
theorem artIndep_aeval_mem {A : Type*} [CommRing A] [Algebra ℚ A] (B C : Subalgebra ℚ A)
    (hBC : B ≤ C) {a : A} (ha : a ∈ C) (Q : Polynomial B) : Polynomial.aeval a Q ∈ C := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hBC b.2) (pow_mem ha n)

/-- **Differentiating a polynomial relation.** For a derivation `d` with `d(B) ⊆ C`,
`a ∈ C` and `Q` over `B`: `d(Q(a)) - Q'(a) · d(a) ∈ C`. -/
theorem artIndep_derivation_aeval_poly_mem {A : Type*} [CommRing A] [Algebra ℚ A]
    (d : Derivation ℚ A A) (B C : Subalgebra ℚ A) (hdB : ∀ b ∈ B, d b ∈ C)
    {a : A} (ha : a ∈ C) (Q : Polynomial B) :
    d (Polynomial.aeval a Q) - Polynomial.aeval a (Polynomial.derivative Q) * d a ∈ C := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have : d (Polynomial.aeval a (p + q)) -
        Polynomial.aeval a (Polynomial.derivative (p + q)) * d a =
          (d (Polynomial.aeval a p) - Polynomial.aeval a (Polynomial.derivative p) * d a) +
            (d (Polynomial.aeval a q) - Polynomial.aeval a (Polynomial.derivative q) * d a) := by
      simp only [map_add]
      ring
    rw [this]
    exact add_mem hp hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    have : (algebraMap B A b) • (n • a ^ (n - 1) • d a) + a ^ n • d (algebraMap B A b) -
        algebraMap B A (b * n) * a ^ (n - 1) * d a = a ^ n * d (algebraMap B A b) := by
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
    rw [this]
    exact mul_mem (pow_mem ha n) (hdB _ b.2)

/-! ## The filtration argument over `ℚ` -/

/-- **Core of Lemma 7.2 over `ℚ`.** If `y₀, …, y_m` are algebraically independent and
`y₀, …, y_{m+1}` are not (`y = artIndep_jets (g'/g)`), and `a_j g = ∂^{[j]} g` with `a₀ = 1`,
then all monomials `z^k Π_j a_j^{e_j}` of weight `≤ N` lie in a subspace of dimension
`O((N + 1)^{m+1})`. -/
theorem artIndep_weight_core (g : ℚ⟦X⟧) (hg : constantCoeff g = 1) (m : ℕ)
    (hind : AlgebraicIndependent ℚ fun i : Fin (m + 1) ↦ artIndep_jets (artIndepLogDeriv g) i)
    (hdep : ¬ AlgebraicIndependent ℚ
      fun i : Fin (m + 2) ↦ artIndep_jets (artIndepLogDeriv g) i)
    (a : ℕ → ℚ⟦X⟧) (ha0 : a 0 = 1) (ha : ∀ j, a j * g = hasseObsDeriv j g) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ V : Submodule ℚ ℚ⟦X⟧, Module.Finite ℚ V ∧
      Module.finrank ℚ V ≤ C * (N + 1) ^ (m + 1) ∧
      ∀ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j n ↦ j * n) ≤ N →
        (X : ℚ⟦X⟧) ^ k * e.prod (fun j n ↦ a j ^ n) ∈ V := by
  classical
  set h := artIndepLogDeriv g with hh
  set y := artIndep_jets h with hy
  set d : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := PowerSeries.derivative with hd
  set yv : Fin (m + 2) → ℚ⟦X⟧ := fun i ↦ y i with hyv
  set B := Algebra.adjoin ℚ (Set.range fun i : Fin (m + 1) ↦ y i) with hB
  set Cc := Algebra.adjoin ℚ (Set.range yv) with hCc
  -- `y_{m+1}` is algebraic over `B`
  have hsnoc : yv = Fin.snoc (fun i : Fin (m + 1) ↦ y i) (y (m + 1)) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [yv]
    · simp [yv]
  have halg : IsAlgebraic B (y (m + 1)) := by
    have h1 := hdep
    change ¬ AlgebraicIndependent ℚ yv at h1
    rw [hsnoc, artIndep_snoc_iff] at h1
    by_contra hc
    exact h1 ⟨hind, hc⟩
  obtain ⟨P, hP, hP'⟩ := artIndep_exists_simple_root B halg
  set S := Polynomial.aeval (y (m + 1)) (Polynomial.derivative P) with hS
  -- the jets and their derivatives
  have hyC : ∀ i, i ≤ m + 1 → y i ∈ Cc := fun i hi ↦
    Algebra.subset_adjoin ⟨⟨i, by omega⟩, rfl⟩
  have hBC : B ≤ Cc := Algebra.adjoin_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩)
  have hdy0 : d (y 0) = 1 := artIndep_derivative_jets_zero h
  have hdy : ∀ i, d (y (i + 1)) = y (i + 2) := artIndep_derivative_jets_succ h
  have hdB : ∀ b ∈ B, d b ∈ Cc := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rcases Nat.eq_zero_or_eq_succ_pred (i : ℕ) with h0 | h0
      · change d (y (i : ℕ)) ∈ Cc
        rw [h0, hdy0]
        exact one_mem _
      · change d (y (i : ℕ)) ∈ Cc
        rw [h0, hdy]
        exact hyC _ (by omega)
    | algebraMap q => rw [Derivation.map_algebraMap]; exact zero_mem _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | mul x z hx' hz' hx hz =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hBC hx') hz) (mul_mem (hBC hz') hx)
  have hSC : S ∈ Cc := artIndep_aeval_mem B Cc hBC (hyC _ le_rfl) _
  have hS0 : S ≠ 0 := hP'
  have hSy : S * y (m + 2) ∈ Cc := by
    have h1 := artIndep_derivation_aeval_poly_mem d B Cc hdB (hyC _ le_rfl) P
    rw [hP, map_zero, zero_sub, hdy] at h1
    simpa using neg_mem h1
  -- the box filtration on `y₀, …, y_{m+1}`
  have hSd : ∀ i : Fin (m + 2), S * d (yv i) ∈ Cc := by
    intro i
    change S * d (y (i : ℕ)) ∈ Cc
    rcases Nat.eq_zero_or_eq_succ_pred (i : ℕ) with h0 | h0
    · rw [h0, hdy0, mul_one]
      exact hSC
    · rw [h0, hdy]
      by_cases him : (i : ℕ) = m + 1
      · rw [show (i : ℕ).pred + 2 = m + 2 by omega]
        exact hSy
      · exact mul_mem hSC (hyC _ (by omega))
  choose D₀ hD₀ using fun i ↦ artIndep_exists_mem_box yv (hSd i)
  set c₀ := Finset.univ.sup D₀ with hc₀def
  have hc₀ : ∀ i, S * d (yv i) ∈ artIndep_box yv c₀ := fun i ↦
    artIndep_box_mono yv (Finset.le_sup (Finset.mem_univ i)) (hD₀ i)
  obtain ⟨s, hs⟩ := artIndep_exists_mem_box yv hSC
  obtain ⟨K, hK⟩ := artIndep_box_finrank_le yv hdep
  have hdS : S * d S ∈ artIndep_box yv (s + c₀) := artIndep_box_deriv yv d S c₀ hc₀ hs
  set c := 2 * s + c₀ + 1 with hc
  -- the filtration `𝓕_j = {x : S^{2j} x ∈ box(c j)}`
  set F : ℕ → Submodule ℚ ℚ⟦X⟧ := fun j ↦
    Submodule.comap (LinearMap.mulLeft ℚ (S ^ (2 * j))) (artIndep_box yv (c * j)) with hF
  have hFiff : ∀ {j : ℕ} {x : ℚ⟦X⟧}, x ∈ F j ↔ S ^ (2 * j) * x ∈ artIndep_box yv (c * j) :=
    Iff.rfl
  have hFmul : ∀ {i j : ℕ} {x w : ℚ⟦X⟧}, x ∈ F i → w ∈ F j → x * w ∈ F (i + j) := by
    intro i j x w hx hw
    rw [hFiff] at hx hw ⊢
    have := artIndep_box_mul yv hx hw
    rw [show c * i + c * j = c * (i + j) by ring] at this
    convert this using 1
    ring
  have hFsucc : ∀ {j : ℕ} {x : ℚ⟦X⟧}, x ∈ F j → x ∈ F (j + 1) := by
    intro j x hx
    rw [hFiff] at hx ⊢
    have := artIndep_box_mul yv hs (artIndep_box_mul yv hs hx)
    have h2 : S ^ (2 * (j + 1)) * x = S * (S * (S ^ (2 * j) * x)) := by ring
    rw [h2]
    exact artIndep_box_mono yv (by rw [hc]; nlinarith) this
  have hFmono : ∀ {i j : ℕ} {x : ℚ⟦X⟧}, i ≤ j → x ∈ F i → x ∈ F j := by
    intro i j x hij hx
    induction j, hij using Nat.le_induction with
    | base => exact hx
    | succ j _ ih => exact hFsucc ih
  have hFone : (1 : ℚ⟦X⟧) ∈ F 0 := by
    rw [hFiff]
    simpa using artIndep_one_mem_box yv
  have hFvar : ∀ i : Fin (m + 2), yv i ∈ F 1 := by
    intro i
    rw [hFiff]
    have := artIndep_box_mul yv hs (artIndep_box_mul yv hs (artIndep_mem_box_var yv i))
    have h2 : S ^ (2 * 1) * yv i = S * (S * yv i) := by ring
    rw [h2]
    exact artIndep_box_mono yv (by rw [hc]; omega) this
  have hpowd : ∀ n : ℕ, S * d (S ^ n) = (n : ℚ⟦X⟧) * (S ^ n * d S) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm S
        (S) (d (S ^ n)), ih]
      push_cast
      ring
  have hFd : ∀ {j : ℕ} {x : ℚ⟦X⟧}, x ∈ F j → d x ∈ F (j + 1) := by
    intro j x hx
    rw [hFiff] at hx ⊢
    set e := S ^ (2 * j) * x with he
    have h1 : d e = S ^ (2 * j) * d x + x * d (S ^ (2 * j)) := by
      rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h2 := hpowd (2 * j)
    have key : S ^ (2 * (j + 1)) * d x =
        S * (S * d e) - ((2 * j : ℕ) : ℚ⟦X⟧) * ((S * d S) * e) := by
      rw [h1, he]
      linear_combination (-(S * x)) * h2
    rw [key]
    refine sub_mem ?_ ?_
    · have h3 := artIndep_box_mul yv hs (artIndep_box_deriv yv d S c₀ hc₀ hx)
      exact artIndep_box_mono yv (by rw [hc]; nlinarith) h3
    · have h3 := artIndep_box_mul yv hdS hx
      have h4 : ((2 * j : ℕ) : ℚ⟦X⟧) * ((S * d S) * e) = ((2 * j : ℕ) : ℚ) • ((S * d S) * e) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      rw [h4]
      exact Submodule.smul_mem _ _ (artIndep_box_mono yv (by rw [hc]; nlinarith) h3)
  have hFa : ∀ j, a j ∈ F j := by
    intro j
    induction j with
    | zero => rw [ha0]; exact hFone
    | succ j ih =>
      have hrec := artIndep_jet_rec g hg a ha j
      rw [← hh] at hrec
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hrec' : a (j + 1) = ((j + 1 : ℕ) : ℚ)⁻¹ • (d (a j) + h * a j) := by
        rw [← hrec, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [hrec']
      refine Submodule.smul_mem _ _ (add_mem (hFd ih) ?_)
      have hh1 : h = yv ⟨1, by omega⟩ := by
        change h = artIndep_jets h 1
        rw [artIndep_jets_succ]
        rfl
      have := hFmul (hFvar ⟨1, by omega⟩) ih
      rwa [← hh1, add_comm] at this
  have hFpow : ∀ {j : ℕ} {x : ℚ⟦X⟧} (n : ℕ), x ∈ F j → x ^ n ∈ F (j * n) := by
    intro j x n hx
    induction n with
    | zero => simpa using hFone
    | succ n ih => rw [pow_succ, mul_add, mul_one]; exact hFmul ih hx
  have hFprod : ∀ (e : ℕ →₀ ℕ) (t : Finset ℕ),
      ∏ j ∈ t, a j ^ e j ∈ F (∑ j ∈ t, j * e j) := by
    intro e t
    induction t using Finset.induction_on with
    | empty => simpa using hFone
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hFmul (hFpow _ (hFa i)) ih
  have hX : (X : ℚ⟦X⟧) ∈ F 1 := by
    have := hFvar 0
    simpa [yv, y, artIndep_jets_zero] using this
  have hFmon : ∀ (k : ℕ) (e : ℕ →₀ ℕ),
      (X : ℚ⟦X⟧) ^ k * e.prod (fun j n ↦ a j ^ n) ∈ F (k + e.sum (fun j n ↦ j * n)) := by
    intro k e
    have h1 := hFpow k hX
    rw [one_mul] at h1
    exact hFmul h1 (hFprod e e.support)
  -- dimension count
  refine ⟨K * c ^ (m + 1), fun N ↦ ⟨F N, ?_, ?_, fun k e hke ↦ hFmono hke (hFmon k e)⟩⟩
  all_goals
    let ψ : F N →ₗ[ℚ] artIndep_box yv (c * N) :=
      LinearMap.codRestrict _ ((LinearMap.mulLeft ℚ (S ^ (2 * N))).comp (F N).subtype)
        fun x ↦ x.2
    have hψ : Function.Injective ψ := by
      intro x x' hxx
      have h1 : S ^ (2 * N) * (x : ℚ⟦X⟧) = S ^ (2 * N) * x' := congrArg Subtype.val hxx
      exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hS0) h1)
  · exact Module.Finite.of_injective ψ hψ
  · refine (LinearMap.finrank_le_finrank_of_injective hψ).trans ((hK (c * N)).trans ?_)
    rw [mul_assoc, ← mul_pow]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    rw [hc]
    nlinarith

/-- **Rational form of Lemma 7.2.** If `z, h, …, h^{(r)}` (`h = g'/g`) are algebraically
dependent and `a_j g = ∂^{[j]} g` with `a₀ = 1`, then the monomials `z^k Π_j a_j^{e_j}` of
weight `≤ N` lie in a subspace of dimension `O((N + 1)^{r+1})`. -/
theorem artIndep_weight_upper_rat (g : ℚ⟦X⟧) (hg : constantCoeff g = 1) (r : ℕ)
    (hdep : ¬ AlgebraicIndependent ℚ (artIndepJetFamily (artIndepLogDeriv g) r))
    (a : ℕ → ℚ⟦X⟧) (ha0 : a 0 = 1) (ha : ∀ j, a j * g = hasseObsDeriv j g) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ V : Submodule ℚ ℚ⟦X⟧, Module.Finite ℚ V ∧
      Module.finrank ℚ V ≤ C * (N + 1) ^ (r + 1) ∧
      ∀ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j n ↦ j * n) ≤ N →
        (X : ℚ⟦X⟧) ^ k * e.prod (fun j n ↦ a j ^ n) ∈ V := by
  classical
  set y := artIndep_jets (artIndepLogDeriv g) with hy
  have hex : ∃ m, ¬ AlgebraicIndependent ℚ fun i : Fin (m + 2) ↦ y i := ⟨r, hdep⟩
  have hmdep := Nat.find_spec hex
  have hmr : Nat.find hex ≤ r := Nat.find_min' hex hdep
  have hind : AlgebraicIndependent ℚ fun i : Fin (Nat.find hex + 1) ↦ y i := by
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | h0
    · rw [h0]
      change AlgebraicIndependent ℚ fun i : Fin 1 ↦ y i
      refine algebraicIndependent_unique_type_iff.mpr ?_
      change Transcendental ℚ (artIndep_jets (artIndepLogDeriv g) 0)
      rw [artIndep_jets_zero]
      exact artIndep_transcendental_X
    · have := Nat.find_min hex (show (Nat.find hex).pred < Nat.find hex by omega)
      rw [not_not] at this
      rw [h0]
      exact this
  obtain ⟨C, hC⟩ := artIndep_weight_core g hg (Nat.find hex) hind hmdep a ha0 ha
  refine ⟨C, fun N ↦ ?_⟩
  obtain ⟨V, hV1, hV2, hV3⟩ := hC N
  refine ⟨V, hV1, hV2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)), hV3⟩
  omega

/-! ## Reduction modulo two -/

/-- **Two-adic descent.** If the reductions modulo two of integral series are linearly
independent over `F₂`, the series are linearly independent over `ℤ`. -/
theorem artIndep_linearIndependent_int_of_modTwo {κ : Type*} (w : κ → ℤ⟦X⟧)
    (hw : LinearIndependent (ZMod 2) fun i ↦ (HahnSeries.ofPowerSeries ℤ (ZMod 2)
      (map (Int.castRingHom (ZMod 2)) (w i)) : LaurentSeries (ZMod 2))) :
    LinearIndependent ℤ w := by
  classical
  rw [linearIndependent_iff'] at hw ⊢
  intro s g hg i hi
  have key : ∀ k : ℕ, ∀ i ∈ s, (2 : ℤ) ^ k ∣ g i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      choose! g' hg' using ih
      have h2k : (2 : ℤ⟦X⟧) ^ k ≠ 0 := pow_ne_zero _ (fun h0 ↦ by
        have := congrArg (PowerSeries.constantCoeff (R := ℤ)) h0
        rw [map_ofNat, map_zero] at this
        norm_num at this)
      have h1 : ∑ i ∈ s, g' i • w i = 0 := by
        have h3 : (2 : ℤ⟦X⟧) ^ k * ∑ i ∈ s, g' i • w i = 0 := by
          rw [Finset.mul_sum, ← hg]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hg' i hi, zsmul_eq_mul, zsmul_eq_mul]
          push_cast
          ring
        exact (mul_eq_zero.mp h3).resolve_left h2k
      have h4 := hw s (fun i ↦ (g' i : ZMod 2)) (by
        have := congrArg (fun F : ℤ⟦X⟧ ↦ (HahnSeries.ofPowerSeries ℤ (ZMod 2)
          (map (Int.castRingHom (ZMod 2)) F) : LaurentSeries (ZMod 2))) h1
        simpa [map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using this)
      intro i hi
      have h5 : (2 : ℤ) ∣ g' i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h4 i hi)
      rw [hg' i hi, pow_succ]
      exact mul_dvd_mul_left _ h5
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (key (g i).natAbs i hi) ?_
  rw [Int.natAbs_pow]
  simpa using Nat.lt_two_pow_self

/-- **Reduction does not increase dimensions.** If the images in `ℚ⟦z⟧` of integral series
`v_i` lie in a finite-dimensional subspace `V`, the `F₂`-span of their reductions has dimension
at most `dim V`. -/
theorem artIndep_finrank_modTwo_le {ι : Type*} (v : ι → ℤ⟦X⟧) (V : Submodule ℚ ℚ⟦X⟧)
    [Module.Finite ℚ V] (hv : ∀ i, map (Int.castRingHom ℚ) (v i) ∈ V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i ↦
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) (map (Int.castRingHom (ZMod 2)) (v i)) :
        LaurentSeries (ZMod 2)))) ≤ Module.finrank ℚ V := by
  classical
  set v₂ : ι → LaurentSeries (ZMod 2) := fun i ↦
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (map (Int.castRingHom (ZMod 2)) (v i)) with hv₂
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (ZMod 2) (Set.range v₂)
  have hlift : ∀ x : b, ∃ i, v₂ i = x := fun x ↦ hbsub x.2
  choose ι' hι' using hlift
  set u : b → V := fun x ↦ ⟨map (Int.castRingHom ℚ) (v (ι' x)), hv _⟩ with hu
  have hZ : LinearIndependent ℤ fun x : b ↦ v (ι' x) := by
    refine artIndep_linearIndependent_int_of_modTwo _ ?_
    convert hbli using 1
    funext x
    exact hι' x
  have hui : LinearIndependent ℚ u := by
    refine LinearIndependent.of_comp V.subtype ?_
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    have hinj : Function.Injective (map (Int.castRingHom ℚ) : ℤ⟦X⟧ →+* ℚ⟦X⟧) := by
      intro p q hpq
      ext n
      have := congrArg (PowerSeries.coeff n) hpq
      simpa using this
    have := hZ.map' (map (Int.castRingHom ℚ)).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.mpr hinj)
    exact this
  have hfin : Finite b := hui.finite
  have := Fintype.ofFinite b
  rw [← hbspan, finrank_span_set_eq_ncard hbli, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hui.fintype_card_le_finrank

/-- The reduction modulo two of an integral monomial in the jets `z^k Π_j a_j^{e_j}` is the
corresponding monomial in the reduced jets `∂^{[j]} ḡ / ḡ`. -/
theorem artIndep_modTwo_monomial (g : ℤ⟦X⟧) (hg : constantCoeff g = 1) (k : ℕ)
    (e : ℕ →₀ ℕ) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 2) (map (Int.castRingHom (ZMod 2))
      ((X : ℤ⟦X⟧) ^ k * e.prod fun j n ↦ hasseObsJet g j ^ n)) : LaurentSeries (ZMod 2)) =
      ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k *
        e.prod fun j n ↦ modTwoJet (map (Int.castRingHom (ZMod 2)) g) j ^ n := by
  have h : ∀ j, (HahnSeries.ofPowerSeries ℤ (ZMod 2) (map (Int.castRingHom (ZMod 2))
      (hasseObsJet g j)) : LaurentSeries (ZMod 2)) =
        modTwoJet (map (Int.castRingHom (ZMod 2)) g) j := fun j ↦
    hasseObsJetBar_eq_div 2 g hg j
  rw [map_mul, map_mul, map_pow, map_pow, map_X, map_finsuppProd, map_finsuppProd]
  simp only [map_pow, h]

/-- **Stage Z1 (Lemma 7.2, weighted Hilbert bound).** If `g ∈ 1 + zℤ⟦z⟧` and the jets
`z, h, …, h^{(r)}` of `h = g'/g` are algebraically dependent over `ℚ` (equivalently
`trdeg_{ℚ(z)} ℚ(z)⟨h⟩ ≤ r`), then `dim_{F₂} 𝒲_{ḡ}(N) = O((N + 1)^{r+1})`. -/
theorem artIndep_weight_upper (g : ℤ⟦X⟧) (hg : constantCoeff g = 1) (r : ℕ)
    (hdep : ¬ AlgebraicIndependent ℚ
      (artIndepJetFamily (artIndepLogDeriv (map (Int.castRingHom ℚ) g)) r)) :
    ∃ C : ℕ, ∀ N : ℕ, Module.finrank (ZMod 2)
      (artIndepWeightSpan (map (Int.castRingHom (ZMod 2)) g) N) ≤ C * (N + 1) ^ (r + 1) := by
  classical
  set gQ := map (Int.castRingHom ℚ) g with hgQdef
  have hgQ : constantCoeff gQ = 1 := by
    rw [hgQdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_one]
  set a : ℕ → ℚ⟦X⟧ := fun j ↦ map (Int.castRingHom ℚ) (hasseObsJet g j) with hadef
  have ha0 : a 0 = 1 := by simp [hadef, hasseObsJet_zero g hg]
  have ha : ∀ j, a j * gQ = hasseObsDeriv j gQ := hasseObsJet_map_mul_self _ g hg
  obtain ⟨C, hC⟩ := artIndep_weight_upper_rat gQ hgQ r hdep a ha0 ha
  refine ⟨C, fun N ↦ ?_⟩
  obtain ⟨V, hVf, hVr, hVmem⟩ := hC N
  set I := {p : ℕ × (ℕ →₀ ℕ) // p.1 + p.2.sum (fun j n ↦ j * n) ≤ N}
  set v : I → ℤ⟦X⟧ := fun p ↦ (X : ℤ⟦X⟧) ^ p.1.1 * p.1.2.prod (fun j n ↦ hasseObsJet g j ^ n)
    with hvdef
  have hspan : artIndepWeightSpan (map (Int.castRingHom (ZMod 2)) g) N =
      Submodule.span (ZMod 2) (Set.range fun p ↦ (HahnSeries.ofPowerSeries ℤ (ZMod 2)
        (map (Int.castRingHom (ZMod 2)) (v p)) : LaurentSeries (ZMod 2))) := by
    rw [artIndepWeightSpan]
    congr 1
    ext w
    constructor
    · rintro ⟨k, e, hke, rfl⟩
      exact ⟨⟨(k, e), hke⟩, artIndep_modTwo_monomial g hg k e⟩
    · rintro ⟨⟨⟨k, e⟩, hke⟩, rfl⟩
      exact ⟨k, e, hke, artIndep_modTwo_monomial g hg k e⟩
  rw [hspan]
  refine (artIndep_finrank_modTwo_le v V fun p ↦ ?_).trans hVr
  have := hVmem p.1.1 p.1.2 p.2
  rw [hvdef]
  simp only [map_mul, map_pow, map_X, map_finsuppProd]
  exact this

end Ising3D
