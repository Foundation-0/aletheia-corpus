import Ising.PaperII.DifferentialAlgebra.Layers.Operator
import Ising.Shared.Anisotropic.DifferentialEquations.Taylor

set_option autoImplicit false

/-!
# Paper II, Appendix I: the degree-gap lemma (lem:degreegap)

Let `k` be a field of characteristic zero and `g = Σ_s C_s(t) y^s` with `C_s ∈ k[t]`, seen in
`k⟦y⟧⟦t⟧` (`p2Q_ofLayers C`). If `deg C_s ≤ φ(s)` for a nondecreasing convex `φ` with
`φ(0) = 0`, with equality along a sequence on which `φ(s) - φ(s-1) → ∞`, then `g` is
differentially transcendental in `t` over `k((y))(t)`.

* `p2Q_degreegap_nat` — the general discrete form (`φ : ℕ → ℝ` with nondecreasing
  increments; the gap hypothesis in the weak form "for every `B` some index has equality
  and gap at least `B`"), conclusion in the cleared form: no nonzero polynomial in
  `Y_0, Y_1, …` with coefficients in `k⟦y⟧[t]` vanishes on the jet of `g`.
* `p2Q_degreegap` — the hypotheses of the paper (`φ : [0,∞) → ℝ` convex and nondecreasing,
  equality along a sequence `σ`, gaps tending to infinity).
* `p2Q_degreegap_field` — the conclusion of the paper: no nonzero polynomial with
  coefficients in `k((y))(t)`, read in `k((y))((t))`.
* `p2Q_degreegap_toy` — the gap hypothesis cannot be dropped: `1/(1 - yt) = Σ_s t^s y^s`
  has `deg C_s = s = φ(s)` and is differentially algebraic.

The proof steps of the paper are separate statements: `p2Q_gap_relation` (the minimal
relation, its separants, `h_0`), `p2Q_truncate` (eq:truncate), `p2Q_degreeL` in
`P2QOperator.lean` (eq:degreeL) and `p2Q_truncation_degree` (the convexity bound).
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-- Derivatives of zero. -/
theorem p2Q_iterDeriv_zero {R : Type*} [CommRing R] (i : ℕ) :
    spread_iterDeriv i (0 : R⟦X⟧) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [spread_iterDeriv_succ, ih, map_zero]

/-- The coercion `k[t] → k⟦t⟧` of the value of an operator `Σ_i A_i ∂^i` on a polynomial. -/
theorem p2Q_coe_operator {k : Type*} [CommRing k] (V : Finset ℕ) (a : ℕ → k[X]) (C : k[X]) :
    ((∑ i ∈ V, a i * Polynomial.derivative^[i] C : k[X]) : k⟦X⟧) =
      ∑ i ∈ V, (a i : k⟦X⟧) * spread_iterDeriv i (C : k⟦X⟧) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, p2Q_iterDeriv_coe]

/-! ## The minimal relation (App. I l.94-109) -/

/-- **The relation of minimal degree, its separants and `h_0`** (App. I l.94-109). If
`g ∈ k⟦y⟧⟦t⟧` satisfies an algebraic differential equation in `t` with coefficients in
`k⟦y⟧[t]`, there are a nonzero relation `P(Jg) = 0` and `h_0 ∈ ℕ` such that every separant
`S_i = P_{Y_i}(Jg)` vanishes to order at least `h_0` in `y`, and `A_i = [y^{h_0}] S_i ≠ 0` for
some `i` (so `𝓛 = Σ_i A_i ∂_t^i ≠ 0`). -/
theorem p2Q_gap_relation {k : Type*} [Field k] [CharZero k] (g : k⟦X⟧⟦X⟧)
    (h : p2Q_DAlg g) :
    ∃ (P : MvPolynomial ℕ (k⟦X⟧)[X]) (h₀ : ℕ), P ≠ 0 ∧
      MvPolynomial.aeval (fun j ↦ spread_iterDeriv j g) P = 0 ∧
      (∀ h < h₀, ∀ i ∈ P.vars, p2Q_layer h
        (MvPolynomial.aeval (fun j ↦ spread_iterDeriv j g) (MvPolynomial.pderiv i P)) = 0) ∧
      ∃ i ∈ P.vars, p2Q_layer h₀
        (MvPolynomial.aeval (fun j ↦ spread_iterDeriv j g) (MvPolynomial.pderiv i P)) ≠ 0 := by
  classical
  have : CharZero (k⟦X⟧)[X] :=
    charZero_of_injective_ringHom
      (f := (algebraMap k⟦X⟧ (k⟦X⟧)[X]).comp (algebraMap k k⟦X⟧))
      ((Polynomial.C_injective).comp (PowerSeries.C_injective))
  have hinj : Function.Injective (algebraMap (k⟦X⟧)[X] (k⟦X⟧⟦X⟧)) := fun p q hpq ↦ by
    rw [spread_algebraMap_coe, spread_algebraMap_coe] at hpq
    exact Polynomial.coe_injective _ hpq
  obtain ⟨P, hP0, hP, ⟨i, hi⟩, hsep⟩ :=
    exists_relation_with_nonzero_separants hinj (fun j ↦ spread_iterDeriv j g) h
  have hiv : i ∈ P.vars := by
    by_contra hni
    exact hi (MvPolynomial.pderiv_eq_zero_of_notMem_vars hni)
  have hex : ∃ h₀, ∃ i ∈ P.vars, p2Q_layer h₀
      (MvPolynomial.aeval (fun j ↦ spread_iterDeriv j g) (MvPolynomial.pderiv i P)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hsep i hi (p2Q_layer_ext fun s ↦ ?_)
    rw [hcon s i hiv, p2Q_layer_zero]
  refine ⟨P, Nat.find hex, hP0, hP, fun h hh i hi ↦ ?_, Nat.find_spec hex⟩
  by_contra hne
  exact Nat.find_min hex hh ⟨i, hi, hne⟩

/-! ## eq:truncate (App. I l.110-120) -/

/-- **eq:truncate.** Let `g = Σ_s C_s y^s`, `P(Jg) = 0`, and suppose all separants
`S_i = P_{Y_i}(Jg)` vanish to order at least `h_0` in `y`; put `A_i = [y^{h_0}] S_i`. Then for
`s > h_0`
`Σ_i A_i ∂_t^i C_s = -[y^{s+h_0}] P(J g_{<s})`, where `g_{<s} = Σ_{i<s} C_i y^i`. -/
theorem p2Q_truncate {k : Type*} [CommRing k] (C : ℕ → k[X])
    (P : MvPolynomial ℕ (k⟦X⟧)[X])
    (hP : MvPolynomial.aeval (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) P = 0) (h₀ : ℕ)
    (hlow : ∀ h < h₀, ∀ i ∈ P.vars, p2Q_layer h (MvPolynomial.aeval
      (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) (MvPolynomial.pderiv i P)) = 0)
    (s : ℕ) (hs : h₀ < s) :
    ∑ i ∈ P.vars, p2Q_layer h₀ (MvPolynomial.aeval
        (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) (MvPolynomial.pderiv i P)) *
        spread_iterDeriv i ((C s : k[X]) : k⟦X⟧) =
      -p2Q_layer (s + h₀) (MvPolynomial.aeval (fun j ↦ spread_iterDeriv j
        (p2Q_ofLayers fun j ↦ if j < s then C j else 0)) P) := by
  classical
  set g := p2Q_ofLayers C with hg
  set gs := p2Q_ofLayers (fun j ↦ if j < s then C j else 0) with hgs
  set Y : ℕ → k⟦X⟧⟦X⟧ := fun j ↦ spread_iterDeriv j g with hY
  set Z : ℕ → k⟦X⟧⟦X⟧ := fun j ↦ spread_iterDeriv j (gs - g) with hZdef
  have hZ : ∀ i, Z i ∈ p2Q_yIdeal k s := fun i ↦
    p2Q_iterDeriv_mem_yIdeal (p2Q_truncation_sub_mem_yIdeal C s) i
  have hYZ : Y + Z = fun j ↦ spread_iterDeriv j gs := by
    funext j
    simp only [Pi.add_apply, hY, hZdef]
    rw [p2Q_iterDeriv_sub]
    ring
  have ht := p2Q_yIdeal_sq (k := k) s (mvPolynomial_aeval_add_sub_linear_mem_sq
    (p2Q_yIdeal k s) Y Z hZ P P.vars subset_rfl)
  have hlay := ht (s + h₀) (by omega)
  rw [hYZ, hP, sub_zero, p2Q_layer_sub, p2Q_layer_sum, sub_eq_zero] at hlay
  rw [hlay, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmem : (h₀, s) ∈ Finset.HasAntidiagonal.antidiagonal (s + h₀) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_comm h₀ s
  rw [p2Q_layer_mul, Finset.sum_eq_single_of_mem (h₀, s) hmem]
  · have h1 : p2Q_layer s (Z i) = -spread_iterDeriv i ((C s : k[X]) : k⟦X⟧) := by
      simp only [hZdef]
      rw [p2Q_layer_iterDeriv, p2Q_layer_sub, hgs, hg, p2Q_layer_ofLayers,
        p2Q_layer_ofLayers]
      simp only [lt_irrefl, ↓reduceIte, Polynomial.coe_zero, zero_sub]
      rw [← sub_zero (spread_iterDeriv i (-(C s : k⟦X⟧))), ← p2Q_iterDeriv_zero (R := k) i,
        ← p2Q_iterDeriv_sub, sub_zero]
      have h2 : (-(C s : k⟦X⟧)) = 0 - (C s : k⟦X⟧) := by ring
      rw [h2, p2Q_iterDeriv_sub, p2Q_iterDeriv_zero, zero_sub]
    rw [h1, mul_neg, neg_neg]
  · intro p hp hne
    have hsum : p.1 + p.2 = s + h₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases lt_trichotomy p.1 h₀ with h1 | h1 | h1
    · rw [hlow p.1 h1 i hi, zero_mul]
    · exfalso
      apply hne
      ext
      · exact h1
      · simp only
        omega
    · rw [hZ i p.2 (by omega), mul_zero]

/-! ## The convexity bound (App. I l.140-157) -/

/-- The series `g = Σ_s C_s y^s` with `deg C_s ≤ φ(s)` has bound `0` for the weight `φ`. -/
theorem p2Q_degLE_ofLayers {k : Type*} [CommRing k] (φ : ℕ → ℝ) (C : ℕ → k[X])
    (hdeg : ∀ s, ((C s).natDegree : ℝ) ≤ φ s) (M : ℕ) :
    p2Q_degLE φ M 0 (p2Q_ofLayers C) := by
  intro s _ n hn
  rw [p2Q_layer_ofLayers, Polynomial.coeff_coe] at hn
  have h1 : (n : ℝ) ≤ (C s).natDegree := Nat.cast_le.mpr (Polynomial.le_natDegree_of_ne_zero hn)
  linarith [hdeg s]

/-- **The degree of the right-hand side of eq:truncate** (App. I l.140-155). With `D` the
common `t`-degree bound of the coefficients of `P`, and `s ≥ h_0 + 2`:
`deg_t [y^{s+h_0}] P(J g_{<s}) ≤ D + φ(s-1) + φ(h_0+1)`. Here `φ` is nondecreasing with
`φ(0) = 0` and nondecreasing increments, and `deg C_s ≤ φ(s)`. -/
theorem p2Q_truncation_degree {k : Type*} [CommRing k] (φ : ℕ → ℝ) (C : ℕ → k[X])
    (hφ0 : φ 0 = 0) (hmono : Monotone φ)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1))
    (hdeg : ∀ s, ((C s).natDegree : ℝ) ≤ φ s) (P : MvPolynomial ℕ (k⟦X⟧)[X]) (h₀ s : ℕ)
    (hs : h₀ + 2 ≤ s) (n : ℕ)
    (hn : PowerSeries.coeff n (p2Q_layer (s + h₀) (MvPolynomial.aeval
      (fun j ↦ spread_iterDeriv j (p2Q_ofLayers fun j ↦ if j < s then C j else 0)) P)) ≠ 0) :
    (n : ℝ) ≤ p2Q_coeffDeg P + φ (s - 1) + φ (h₀ + 1) := by
  have hφnn : ∀ s, 0 ≤ φ s := fun s ↦ by
    have := hmono (Nat.zero_le s)
    rwa [hφ0] at this
  have hgs : p2Q_degLE (p2Q_cap φ (s - 1)) (2 * (s - 1)) 0
      (p2Q_ofLayers fun j ↦ if j < s then C j else 0) := by
    intro σ _ m hm
    rw [p2Q_layer_ofLayers, Polynomial.coeff_coe] at hm
    by_cases hσ : σ < s
    · simp only [hσ, ↓reduceIte] at hm
      have h1 : (m : ℝ) ≤ (C σ).natDegree :=
        Nat.cast_le.mpr (Polynomial.le_natDegree_of_ne_zero hm)
      rw [p2Q_cap_of_le φ (by omega : σ ≤ s - 1)]
      linarith [hdeg σ]
    · simp only [hσ, ↓reduceIte, Polynomial.coeff_zero, ne_eq, not_true_eq_false] at hm
  have h := p2Q_degLE_aeval (p2Q_cap_superadd φ hφ0 hconv (s - 1))
    (fun σ _ ↦ p2Q_cap_nonneg φ hφnn (s - 1) σ) _ P
    (fun i _ ↦ p2Q_degLE_iterDeriv hgs i) (s + h₀) (by omega) n hn
  rw [p2Q_cap_of_lt φ (by omega : s - 1 < s + h₀)] at h
  have e1 : s + h₀ - (s - 1) = h₀ + 1 := by omega
  rw [e1] at h
  linarith

/-! ## The lemma -/

/-- **lem:degreegap, discrete form** (App. I l.85-157). Let `k` be a field of characteristic
zero, `C_s ∈ k[t]`, and `φ : ℕ → ℝ` nondecreasing with `φ 0 = 0` and nondecreasing increments
(discrete convexity), with `deg C_s ≤ φ(s)` for all `s`. Suppose that for every `B` there is
an index `s + 1` with `deg C_{s+1} = φ(s+1)` and `φ(s+1) - φ(s) ≥ B`. Then
`g = Σ_s C_s(t) y^s ∈ k⟦y⟧⟦t⟧` satisfies no algebraic differential equation in `t` with
coefficients in `k⟦y⟧[t]`. -/
theorem p2Q_degreegap_nat {k : Type*} [Field k] [CharZero k] (φ : ℕ → ℝ) (C : ℕ → k[X])
    (hφ0 : φ 0 = 0) (hmono : Monotone φ)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1))
    (hdeg : ∀ s, ((C s).natDegree : ℝ) ≤ φ s)
    (hgap : ∀ B : ℝ, ∃ s, ((C (s + 1)).natDegree : ℝ) = φ (s + 1) ∧ B ≤ φ (s + 1) - φ s) :
    ¬ p2Q_DAlg (p2Q_ofLayers C) := by
  classical
  intro hDA
  obtain ⟨P, h₀, -, hP, hlow, ⟨i₀, hi₀, hA⟩⟩ := p2Q_gap_relation _ hDA
  have hφnn : ∀ s, 0 ≤ φ s := fun s ↦ by
    have := hmono (Nat.zero_le s)
    rwa [hφ0] at this
  -- the coefficients `A_i` are polynomials
  have hpoly : ∀ i, ∃ p : k[X], (p : k⟦X⟧) = p2Q_layer h₀ (MvPolynomial.aeval
      (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) (MvPolynomial.pderiv i P)) := fun i ↦
    p2Q_layer_polynomial (p2Q_degLE_aeval
      (fun i j _ ↦ p2Q_convex_superadd φ hφ0 hconv i j) (fun s _ ↦ hφnn s) _
      (MvPolynomial.pderiv i P)
      (fun j _ ↦ p2Q_degLE_iterDeriv (p2Q_degLE_ofLayers φ C hdeg h₀) j)) h₀ le_rfl
  choose a ha using hpoly
  have hane : ∃ i ∈ P.vars, a i ≠ 0 :=
    ⟨i₀, hi₀, fun h0 ↦ hA (by rw [← ha, h0, Polynomial.coe_zero])⟩
  have hr : ∀ i ∈ P.vars, i ≤ P.vars.sup id := fun i hi ↦ Finset.le_sup (f := id) hi
  obtain ⟨E, N₀, -, -, hop⟩ := p2Q_operator_natDegree P.vars a hane _ hr
  set r := P.vars.sup id with hrdef
  -- an index with a large gap
  obtain ⟨s, hseq, hsgap⟩ := hgap (max (max ((r : ℝ) + p2Q_coeffDeg P + φ (h₀ + 1) + 1)
    (φ (h₀ + 1) - φ h₀ + 1)) N₀)
  have hB1 : (r : ℝ) + p2Q_coeffDeg P + φ (h₀ + 1) + 1 ≤ φ (s + 1) - φ s :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsgap
  have hB2 : φ (h₀ + 1) - φ h₀ + 1 ≤ φ (s + 1) - φ s :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsgap
  have hB3 : (N₀ : ℝ) ≤ φ (s + 1) - φ s := le_trans (le_max_right _ _) hsgap
  have hs : h₀ + 1 ≤ s := by
    by_contra hlt
    have h1 := p2Q_convex_gap_mono φ hconv (show s ≤ h₀ by omega)
    simp only at h1
    linarith
  have hCdeg : (N₀ : ℝ) ≤ (C (s + 1)).natDegree ∧ (1 : ℝ) ≤ (C (s + 1)).natDegree := by
    rw [hseq]
    refine ⟨by linarith [hφnn s], ?_⟩
    have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h2 : (0 : ℝ) ≤ p2Q_coeffDeg P := Nat.cast_nonneg _
    linarith [hφnn s, hφnn (h₀ + 1)]
  have hN : N₀ ≤ (C (s + 1)).natDegree := by exact_mod_cast hCdeg.1
  have hC1 : 1 ≤ (C (s + 1)).natDegree := by exact_mod_cast hCdeg.2
  have hdegL := hop (C (s + 1)) hN
  set L : k[X] := ∑ i ∈ P.vars, a i * Polynomial.derivative^[i] (C (s + 1)) with hL
  have hLne : L ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Polynomial.natDegree_zero] at hdegL
    omega
  rw [Polynomial.natDegree_X_pow_mul _ hLne] at hdegL
  -- eq:truncate
  have htr := p2Q_truncate C P hP h₀ hlow (s + 1) (by omega)
  have hLser : (L : k⟦X⟧) = -p2Q_layer (s + 1 + h₀) (MvPolynomial.aeval
      (fun j ↦ spread_iterDeriv j (p2Q_ofLayers fun j ↦ if j < s + 1 then C j else 0)) P) := by
    rw [← htr, hL, p2Q_coe_operator]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
  have hcoeff : PowerSeries.coeff L.natDegree (p2Q_layer (s + 1 + h₀) (MvPolynomial.aeval
      (fun j ↦ spread_iterDeriv j (p2Q_ofLayers fun j ↦ if j < s + 1 then C j else 0)) P))
      ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff L.natDegree) hLser
    rw [Polynomial.coeff_coe, map_neg, h0, neg_zero] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hLne h1
  have hbound := p2Q_truncation_degree φ C hφ0 hmono hconv hdeg P h₀ (s + 1) (by omega)
    L.natDegree hcoeff
  rw [Nat.add_sub_cancel] at hbound
  have h3 : ((C (s + 1)).natDegree : ℝ) + E = (L.natDegree : ℝ) + r := by
    exact_mod_cast hdegL.symm
  have h4 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  linarith

/-- **The bound on the gaps** (App. I l.153-157, last step of the proof of lem:degreegap). Under
the degree hypotheses, if `g = Σ_s C_s y^s` does satisfy an algebraic differential equation in
`t`, then the gaps `φ(s+1) - φ(s)` at the indices with `deg C_{s+1} = φ(s+1)` are bounded (the
paper: "comparing forces `φ(s) - φ(s-1) ≤ D + φ(h_0+1) - e` along the given subsequence"; the bound
with these constants is `p2X_gap_explicit`). -/
theorem p2Q_gap_bounded {k : Type*} [Field k] [CharZero k] (φ : ℕ → ℝ) (C : ℕ → k[X])
    (hφ0 : φ 0 = 0) (hmono : Monotone φ)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1))
    (hdeg : ∀ s, ((C s).natDegree : ℝ) ≤ φ s) (h : p2Q_DAlg (p2Q_ofLayers C)) :
    ∃ B : ℝ, ∀ s, ((C (s + 1)).natDegree : ℝ) = φ (s + 1) → φ (s + 1) - φ s ≤ B := by
  by_contra hcon
  push Not at hcon
  refine p2Q_degreegap_nat φ C hφ0 hmono hconv hdeg (fun B ↦ ?_) h
  obtain ⟨s, hs, hB⟩ := hcon B
  exact ⟨s, hs, hB.le⟩

/-- **lem:degreegap** (App. I l.85-92), hypotheses as in the paper, cleared-denominator
conclusion. Let `g = Σ_{s ≥ 0} C_s(t) y^s` with `C_s ∈ k[t]` and `deg_t C_s ≤ φ(s)` for a
nondecreasing convex function `φ : [0,∞) → ℝ` with `φ(0) = 0`. If equality holds along a
sequence `σ` on which `φ(s) - φ(s-1) → ∞`, then no nonzero polynomial in `Y_0, Y_1, …` with
coefficients in `k⟦y⟧[t]` vanishes on `(g, ∂_t g, ∂_t² g, …)`. -/
theorem p2Q_degreegap {k : Type*} [Field k] [CharZero k] (φ : ℝ → ℝ) (C : ℕ → k[X])
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) φ)
    (hdeg : ∀ s : ℕ, ((C s).natDegree : ℝ) ≤ φ s) (σ : ℕ → ℕ)
    (heq : ∀ i, ((C (σ i)).natDegree : ℝ) = φ (σ i))
    (hgap : Filter.Tendsto (fun i ↦ φ (σ i) - φ ((σ i : ℝ) - 1)) Filter.atTop Filter.atTop) :
    ¬ p2Q_DAlg (p2Q_ofLayers C) := by
  refine p2Q_degreegap_nat (fun s ↦ φ s) C (by simpa using hφ0) ?_ ?_ hdeg ?_
  · intro s t hst
    exact hmono (Set.mem_Ici.mpr (Nat.cast_nonneg s)) (Set.mem_Ici.mpr (Nat.cast_nonneg t))
      (Nat.cast_le.mpr hst)
  · intro s
    have h := hconv.2 (Set.mem_Ici.mpr (Nat.cast_nonneg s))
      (Set.mem_Ici.mpr (show (0 : ℝ) ≤ (s : ℝ) + 2 by positivity))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • (s : ℝ) + (1 / 2 : ℝ) • ((s : ℝ) + 2) = (s : ℝ) + 1 := by
      simp only [smul_eq_mul]
      ring
    rw [e] at h
    simp only [smul_eq_mul] at h
    push_cast
    linarith
  · intro B
    obtain ⟨i, hi⟩ := (hgap.eventually_ge_atTop (max B (φ 0 - φ (0 - 1) + 1))).exists
    have h1 : B ≤ φ (σ i) - φ ((σ i : ℝ) - 1) := le_trans (le_max_left _ _) hi
    have h2 : φ 0 - φ (0 - 1) + 1 ≤ φ (σ i) - φ ((σ i : ℝ) - 1) :=
      le_trans (le_max_right _ _) hi
    rcases Nat.eq_zero_or_pos (σ i) with h0 | hpos
    · rw [h0, Nat.cast_zero] at h2
      linarith
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      refine ⟨s, ?_, ?_⟩
      · have := heq i
        rwa [hs] at this
      · rw [hs] at h1
        have e : ((s.succ : ℕ) : ℝ) - 1 = (s : ℝ) := by
          rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
          ring
        rw [e] at h1
        exact h1

/-- **lem:degreegap, conclusion as in the paper** (App. I l.85-92): under the same
hypotheses, `g` is differentially transcendental in `t` over `k((y))(t)`: no nonzero
polynomial in `Y_0, Y_1, …` with coefficients in the field `k((y))(t)` vanishes on the jet of
`g` in `k((y))((t))`. -/
theorem p2Q_degreegap_field {k : Type*} [Field k] [CharZero k] (φ : ℝ → ℝ) (C : ℕ → k[X])
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) φ)
    (hdeg : ∀ s : ℕ, ((C s).natDegree : ℝ) ≤ φ s) (σ : ℕ → ℕ)
    (heq : ∀ i, ((C (σ i)).natDegree : ℝ) = φ (σ i))
    (hgap : Filter.Tendsto (fun i ↦ φ (σ i) - φ ((σ i : ℝ) - 1)) Filter.atTop Filter.atTop) :
    ¬ p2Q_DAlgField
      (PowerSeries.map (algebraMap k⟦X⟧ (LaurentSeries k)) (p2Q_ofLayers C)) := by
  rw [p2Q_DAlgField_fraction_iff k⟦X⟧ (LaurentSeries k)]
  exact p2Q_degreegap φ C hφ0 hmono hconv hdeg σ heq hgap

/-! ## The gap hypothesis is needed -/

/-- **Sanity check of lem:degreegap.** The series `1/(1 - yt) = Σ_s t^s y^s` satisfies the
degree hypotheses with the convex function `φ(s) = s` and equality at every `s`, but its gaps
`φ(s) - φ(s-1) = 1` are bounded; it is differentially algebraic in `t`, since
`(1 - yt) g' = y g`. So the hypothesis `φ(s) - φ(s-1) → ∞` cannot be dropped. -/
theorem p2Q_degreegap_toy (k : Type*) [Field k] :
    (∀ s : ℕ, (((Polynomial.X : k[X]) ^ s).natDegree : ℝ) = s) ∧
      p2Q_DAlg (p2Q_ofLayers fun s ↦ (Polynomial.X : k[X]) ^ s) := by
  refine ⟨fun s ↦ by rw [Polynomial.natDegree_X_pow], ?_⟩
  set g := p2Q_ofLayers fun s ↦ (Polynomial.X : k[X]) ^ s with hg
  have hcoeff : ∀ n, PowerSeries.coeff n g = (X : k⟦X⟧) ^ n := by
    intro n
    ext s
    rw [hg, p2Q_ofLayers, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_X_pow,
      PowerSeries.coeff_X_pow]
    simp only [eq_comm]
  refine p2Q_DAlg_of_dfinite g 1
    ![-Polynomial.C (X : k⟦X⟧), 1 - Polynomial.C (X : k⟦X⟧) * Polynomial.X] ?_ ?_
  · intro h0
    have h1 := congrArg (fun q : (k⟦X⟧)[X] ↦ q.coeff 0) (congrFun h0 1)
    simp at h1
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
    change _ * g + _ * d⁄dX g = 0
    ext1 n
    push_cast
    rw [sub_mul, one_mul, neg_mul, map_add, map_neg, map_sub, PowerSeries.coeff_C_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, map_zero]
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul, hcoeff, hcoeff]
      push_cast
      ring
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hcoeff, hcoeff]
      push_cast
      ring

end

end Ising3D
