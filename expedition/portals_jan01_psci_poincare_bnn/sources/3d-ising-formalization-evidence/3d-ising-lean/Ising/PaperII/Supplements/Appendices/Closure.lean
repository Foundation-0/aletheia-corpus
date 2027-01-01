import Ising.PaperII.DifferentialAlgebra.Layers.Gap
import Ising.PaperII.DifferentialAlgebra.Closure.Classes

set_option autoImplicit false

/-!
# Paper II, appendix I: steps of the closure and gap arguments

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

universe u

open Polynomial IntermediateField

/-- (Appendix I, l.110-115) "All `t`-derivatives of `R_s` vanish to order at least `s` in `y`.
Expanding `P(Jg - JR_s)` about `Jg` and using `P(Jg) = 0` gives `P(Jg_{<s}) = -Σ_j S_j ∂_t^j R_s
+ O(y^{2s})`", `R_s = g - g_{<s}`, `S_j = P_{Y_j}(Jg)`. -/
theorem p2X_truncated_relation {k : Type*} [CommRing k] (C : ℕ → k[X])
    (P : MvPolynomial ℕ (PowerSeries k)[X])
    (hP : MvPolynomial.aeval (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) P = 0) (s : ℕ) :
    (∀ j, spread_iterDeriv j (p2Q_ofLayers C - p2Q_ofLayers fun j ↦ if j < s then C j else 0) ∈
      p2Q_yIdeal k s) ∧
    MvPolynomial.aeval (fun j ↦ spread_iterDeriv j
        (p2Q_ofLayers fun j ↦ if j < s then C j else 0)) P -
      -∑ i ∈ P.vars, MvPolynomial.aeval (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C))
          (MvPolynomial.pderiv i P) *
        spread_iterDeriv i (p2Q_ofLayers C - p2Q_ofLayers fun j ↦ if j < s then C j else 0) ∈
      p2Q_yIdeal k (2 * s) := by
  classical
  set g := p2Q_ofLayers C with hg
  set gs := p2Q_ofLayers (fun j ↦ if j < s then C j else 0) with hgs
  set Y : ℕ → PowerSeries (PowerSeries k) := fun j ↦ spread_iterDeriv j g with hY
  set Z : ℕ → PowerSeries (PowerSeries k) := fun j ↦ spread_iterDeriv j (gs - g) with hZdef
  have hZ : ∀ i, Z i ∈ p2Q_yIdeal k s := fun i ↦
    p2Q_iterDeriv_mem_yIdeal (p2Q_truncation_sub_mem_yIdeal C s) i
  have hneg : ∀ i, spread_iterDeriv i (g - gs) = -Z i := by
    intro i
    simp only [hZdef]
    rw [p2Q_iterDeriv_sub, p2Q_iterDeriv_sub, neg_sub]
  have hYZ : Y + Z = fun j ↦ spread_iterDeriv j gs := by
    funext j
    simp only [Pi.add_apply, hY, hZdef]
    rw [p2Q_iterDeriv_sub]
    ring
  have ht := p2Q_yIdeal_sq (k := k) s (mvPolynomial_aeval_add_sub_linear_mem_sq
    (p2Q_yIdeal k s) Y Z hZ P P.vars subset_rfl)
  rw [hYZ, hP, sub_zero] at ht
  refine ⟨fun j ↦ hneg j ▸ neg_mem (hZ j), ?_⟩
  have h2 : -∑ i ∈ P.vars, MvPolynomial.aeval Y (MvPolynomial.pderiv i P) *
      spread_iterDeriv i (g - gs) =
        ∑ i ∈ P.vars, MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * Z i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hneg, mul_neg, neg_neg]
  rw [h2]
  exact ht

/-- (Appendix I, l.152-157) "Comparing with (eq:degreeL) forces `φ(s) - φ(s-1) ≤ D + φ(h_0+1) - e`
along the given subsequence": with the explicit constants `D` (the common `t`-degree bound of
the coefficients of `P`), `h_0` and `e = max_{A_j ≠ 0} (deg A_j - j)`, `A_j = [y^{h_0}] S_j`. -/
theorem p2X_gap_explicit {k : Type*} [Field k] [CharZero k] (φ : ℕ → ℝ) (C : ℕ → k[X])
    (hφ0 : φ 0 = 0) (hmono : Monotone φ)
    (hconv : ∀ s, φ (s + 1) - φ s ≤ φ (s + 2) - φ (s + 1))
    (hdeg : ∀ s, ((C s).natDegree : ℝ) ≤ φ s) (h : p2Q_DAlg (p2Q_ofLayers C)) :
    ∃ (P : MvPolynomial ℕ (PowerSeries k)[X]) (h₀ : ℕ) (a : ℕ → k[X]) (e : ℤ) (N₀ : ℕ),
      P ≠ 0 ∧ MvPolynomial.aeval (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) P = 0 ∧
      (∀ i, (a i : PowerSeries k) = p2Q_layer h₀ (MvPolynomial.aeval
        (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) (MvPolynomial.pderiv i P))) ∧
      (∀ i ∈ P.vars, a i ≠ 0 → ((a i).natDegree : ℤ) - i ≤ e) ∧
      (∃ i ∈ P.vars, a i ≠ 0 ∧ ((a i).natDegree : ℤ) - i = e) ∧
      ∀ s, h₀ + 2 ≤ s → N₀ ≤ (C s).natDegree → ((C s).natDegree : ℝ) = φ s →
        φ s - φ (s - 1) ≤ p2Q_coeffDeg P + φ (h₀ + 1) - e := by
  classical
  obtain ⟨P, h₀, hP0, hP, hlow, ⟨i₀, hi₀, hA⟩⟩ := p2Q_gap_relation _ h
  have hφnn : ∀ s, 0 ≤ φ s := fun s ↦ by
    have := hmono (Nat.zero_le s)
    rwa [hφ0] at this
  have hpoly : ∀ i, ∃ p : k[X], (p : PowerSeries k) = p2Q_layer h₀ (MvPolynomial.aeval
      (fun j ↦ spread_iterDeriv j (p2Q_ofLayers C)) (MvPolynomial.pderiv i P)) := fun i ↦
    p2Q_layer_polynomial (p2Q_degLE_aeval
      (fun i j _ ↦ p2Q_convex_superadd φ hφ0 hconv i j) (fun s _ ↦ hφnn s) _
      (MvPolynomial.pderiv i P)
      (fun j _ ↦ p2Q_degLE_iterDeriv (p2Q_degLE_ofLayers φ C hdeg h₀) j)) h₀ le_rfl
  choose a ha using hpoly
  have hane : ∃ i ∈ P.vars, a i ≠ 0 :=
    ⟨i₀, hi₀, fun h0 ↦ hA (by rw [← ha, h0, Polynomial.coe_zero])⟩
  obtain ⟨e, N₀, he1, he2, hop⟩ := p2Q_degreeL P.vars a hane
  refine ⟨P, h₀, a, e, N₀, hP0, hP, ha, he1, he2, fun s hs hN hseq ↦ ?_⟩
  have hdegL := hop (C s) hN
  set L : k[X] := ∑ i ∈ P.vars, a i * Polynomial.derivative^[i] (C s) with hL
  have hbound : (L.natDegree : ℝ) ≤ p2Q_coeffDeg P + φ (s - 1) + φ (h₀ + 1) := by
    by_cases hLne : L = 0
    · rw [hLne, Polynomial.natDegree_zero, Nat.cast_zero]
      have := hφnn (s - 1)
      have := hφnn (h₀ + 1)
      positivity
    have htr := p2Q_truncate C P hP h₀ hlow s (by omega)
    have hLser : (L : PowerSeries k) = -p2Q_layer (s + h₀) (MvPolynomial.aeval
        (fun j ↦ spread_iterDeriv j (p2Q_ofLayers fun j ↦ if j < s then C j else 0)) P) := by
      rw [← htr, hL, p2Q_coe_operator]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i]
    refine p2Q_truncation_degree φ C hφ0 hmono hconv hdeg P h₀ s hs L.natDegree fun h0 ↦ ?_
    have h1 := congrArg (PowerSeries.coeff L.natDegree) hLser
    rw [Polynomial.coeff_coe, map_neg, h0, neg_zero] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hLne h1
  have h3 : (L.natDegree : ℝ) = (C s).natDegree + e := by exact_mod_cast hdegL
  linarith

/-- The derivative of a polynomial relation. -/
theorem p2X_aux_deriv_aeval {F K : Type*} [Field F] [Field K] [Algebra F K] (D : Derivation ℤ K K)
    (d : F → F) (hd : ∀ a, D (algebraMap F K a) = algebraMap F K (d a)) (x : K) (p : F[X]) :
    D (aeval x p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      algebraMap F K (d (p.coeff i)) * x ^ i + aeval x (derivative p) * D x := by
  rw [aeval_eq_sum_range, map_sum, derivative_apply, Polynomial.sum_over_range _ (by simp),
    map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hd, map_mul, map_pow, aeval_C,
    aeval_X, map_mul, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

/-- A derivation of an algebraic extension commutes with every embedding over the base field. -/
theorem p2X_aux_embed {F K Ω : Type*} [Field F] [CharZero F] [Field K] [Field Ω] [Algebra F K]
    [Algebra F Ω] [Algebra.IsAlgebraic F K] (d : F → F) (D : Derivation ℤ K K)
    (D' : Derivation ℤ Ω Ω) (hD : ∀ a, D (algebraMap F K a) = algebraMap F K (d a))
    (hD' : ∀ a, D' (algebraMap F Ω a) = algebraMap F Ω (d a)) (φ : K →ₐ[F] Ω) (x : K) :
    D' (φ x) = φ (D x) := by
  obtain ⟨q, hq, hqs⟩ : ∃ q : F[X], aeval x q = 0 ∧ aeval x (derivative q) ≠ 0 := by
    have hint : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    exact ⟨minpoly F x, minpoly.aeval _ _,
      (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)⟩
  have h1 := p2X_aux_deriv_aeval D d hD x q
  have h2 := p2X_aux_deriv_aeval D' d hD' (φ x) q
  rw [hq, map_zero] at h1
  rw [aeval_algHom_apply, hq, map_zero, map_zero, aeval_algHom_apply] at h2
  have h3 := congrArg φ h1
  rw [map_zero, map_add, map_mul, map_sum] at h3
  simp only [map_mul, map_pow, AlgHom.commutes] at h3
  have hsep : φ (aeval x (derivative q)) ≠ 0 := (map_ne_zero φ).2 hqs
  exact mul_left_cancel₀ hsep (add_left_cancel (h2.symm.trans h3))

/-- (Appendix I, l.232-237) "In characteristic zero the derivation extends uniquely to algebraic
extensions and commutes with each embedding over `E(ξ)`. Every conjugate would therefore have
derivative `𝓑_V/ξ`": `F = E(ξ)`, `φ` an embedding over `F` of the algebraic extension `K` in
`Ω`; for `φ = id` this is the uniqueness. -/
theorem p2X_derivation_embedding {F K Ω : Type*} [Field F] [CharZero F] [Field K] [Field Ω]
    [Algebra F K] [Algebra F Ω]
    [Algebra.IsAlgebraic F K] (d : F → F) (D : Derivation ℤ K K) (D' : Derivation ℤ Ω Ω)
    (hD : ∀ a, D (algebraMap F K a) = algebraMap F K (d a))
    (hD' : ∀ a, D' (algebraMap F Ω a) = algebraMap F Ω (d a)) (φ : K →ₐ[F] Ω) :
    (∀ x, D' (φ x) = φ (D x)) ∧
    (∀ D₁ : Derivation ℤ K K, (∀ a, D₁ (algebraMap F K a) = algebraMap F K (d a)) → D₁ = D) ∧
    ∀ (f : K) (b : F), D f = algebraMap F K b → D' (φ f) = algebraMap F Ω b := by
  refine ⟨p2X_aux_embed d D D' hD hD' φ, fun D₁ h₁ ↦ Derivation.ext fun x ↦
    p2X_aux_embed d D D₁ hD h₁ (AlgHom.id F K) x,
    fun f b hb ↦ ?_⟩
  rw [p2X_aux_embed d D D' hD hD' φ, hb, AlgHom.commutes]

section Torus

variable {E : Type u} [Field E] {𝒦 : p2R_GermField E} {m : ℕ} (S : p2R_TorusInt 𝒦 m)

/-- (Appendix I, l.391-397) "The rational factor leaves the mixed derivative span
finite-dimensional": a multiple `g = r Φ` of a jointly D-finite integrand by a rational function
`r ∈ E(ξ, z)`, in particular `g = Φ/(z_1 ⋯ z_m)`, is jointly D-finite. -/
theorem p2X_rational_factor [CharZero E] (Φ : S.H) (hΦ : p2R_JointDFin S Φ) :
    (∀ (g : S.H) (r : p2R_angRat S), p2R_fr S g = r * p2R_fr S Φ → p2R_JointDFin S g) ∧
      p2R_JointDFin S (Φ * p2R_zinv S) := by
  classical
  have h1 : ∀ (g : S.H) (r : p2R_angRat S), p2R_fr S g = r * p2R_fr S Φ →
      p2R_JointDFin S g := by
    intro g r hg
    obtain ⟨κ, _, G, d, M, p, hd, hG, hp⟩ := p2R_exists_system S Φ hΦ g r hg
    set V : Submodule (p2R_angRat S) (FractionRing S.H) :=
      Submodule.span (p2R_angRat S) (Set.range fun j ↦ p2R_fr S (G j)) with hV
    have hfin : FiniteDimensional (p2R_angRat S) V :=
      FiniteDimensional.span_of_finite _ (Set.finite_range _)
    have hsm : ∀ a ∈ p2R_angRat S, ∀ v ∈ V, a * v ∈ V := fun a ha v hv ↦
      V.smul_mem (⟨a, ha⟩ : p2R_angRat S) hv
    have hGV : ∀ j, p2R_fr S (G j) ∈ V := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
    have hdiv : ∀ (q : MvPolynomial (Option (Fin m)) E) (h : S.H), q ≠ 0 →
        p2R_fr S (p2R_ev S q * h) ∈ V → p2R_fr S h ∈ V := by
      intro q h hq hh
      have h2 := hsm _ (inv_mem (p2R_ev_mem S q)) _ hh
      rwa [map_mul, inv_mul_cancel_left₀ (p2R_fr_ev_ne_zero S hq)] at h2
    have hcomb : ∀ (c : κ → MvPolynomial (Option (Fin m)) E),
        p2R_fr S (∑ l, p2R_ev S (c l) * G l) ∈ V := by
      intro c
      rw [map_sum]
      refine V.sum_mem fun l _ ↦ ?_
      rw [map_mul]
      exact hsm _ (p2R_ev_mem S _) _ (hGV l)
    have hDG : ∀ i j, p2R_fr S (S.D i (G j)) ∈ V := fun i j ↦
      hdiv d _ hd (by rw [hG]; exact hcomb _)
    have hst : ∀ i, ∀ h ∈ {h : S.H | p2R_fr S h ∈ V}, S.D i h ∈ {h : S.H | p2R_fr S h ∈ V} := by
      intro i h hh
      rw [Set.mem_ofPred_eq] at hh ⊢
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hh
      obtain ⟨q, p', hq, hp'⟩ := p2R_angRat_common_denominator S Finset.univ c
      have hrel : p2R_ev S q * h = ∑ l, p2R_ev S (p' l) * G l := by
        apply p2R_fr_injective S
        rw [map_mul, ← hc, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [map_mul, ← hp' l hl, mul_assoc]
        rfl
      refine hdiv q _ hq ?_
      have hder := congrArg (S.D i) hrel
      rw [Derivation.leibniz, map_sum] at hder
      simp only [Derivation.leibniz, p2R_D_ev, smul_eq_mul] at hder
      rw [eq_sub_of_add_eq hder, map_sub, map_sum]
      refine V.sub_mem (V.sum_mem fun l _ ↦ ?_) ?_
      · rw [map_add, map_mul, map_mul]
        exact V.add_mem (hsm _ (p2R_ev_mem S _) _ (hDG i l))
          (by rw [mul_comm]; exact hsm _ (p2R_ev_mem S _) _ (hGV l))
      · rw [map_mul, mul_comm]
        exact hsm _ (p2R_ev_mem S _) _ hh
    have hgV : g ∈ {h : S.H | p2R_fr S h ∈ V} := hdiv d g hd (by rw [hp]; exact hcomb _)
    refine Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    exact p2R_mixed_mem S _ hst a hgV
  refine ⟨h1, h1 _ ⟨p2R_fr S (p2R_zinv S), ?_⟩ (by rw [map_mul, mul_comm])⟩
  have h2 := congrArg (p2R_fr S) (p2R_zinv_mul S)
  rw [map_mul, map_one, map_prod] at h2
  rw [eq_inv_of_mul_eq_one_left h2]
  exact inv_mem (prod_mem fun j _ ↦ subset_adjoin _ _ ⟨some j, rfl⟩)

/-- (Appendix I, l.478-485) "The integrand on the right is algebraic. All its mixed derivatives lie
in a finite algebraic extension of the rational function field": `R = ∂_ξ P/P` for an algebraic
`P`. -/
theorem p2X_log_derivative_algebraic [CharZero E] (P R : S.H) (hP : p2R_AlgFun S P) (hP0 : P ≠ 0)
    (hR : P * R = S.D none P) :
    p2R_AlgFun S R ∧ (∀ a, p2R_fr S (p2R_mixed S a R) ∈ p2R_algField S P) ∧
      FiniteDimensional (p2R_angRat S) (p2R_algField S P) ∧ p2R_JointDFin S R := by
  have hfin : FiniteDimensional (p2R_angRat S) (p2R_algField S P) :=
    IntermediateField.adjoin.finiteDimensional hP.isIntegral
  have hne : p2R_fr S P ≠ 0 := fun h ↦ hP0 (p2R_fr_injective S (by rw [h, map_zero]))
  have hRm : p2R_fr S R ∈ p2R_algField S P := by
    have h1 := congrArg (p2R_fr S) hR
    rw [map_mul] at h1
    rw [eq_div_of_mul_eq hne ((mul_comm _ _).trans h1)]
    exact div_mem (p2R_D_self_mem S P hP none) (p2R_self_mem_algField S P)
  refine ⟨?_, fun a ↦ ?_, hfin, p2R_algebraic_jointDFin S P hP R hRm⟩
  · have h2 : IsAlgebraic (p2R_angRat S) (⟨p2R_fr S R, hRm⟩ : p2R_algField S P) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact h2.algebraMap
  · exact p2R_mixed_mem S {h | p2R_fr S h ∈ p2R_algField S P}
      (fun i h hh ↦ p2R_D_mem_algField S P hP i h hh) a hRm

end Torus

section Closure

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {δ : Derivation k K K}
  {F : IntermediateField k K}

/-- (Appendix I, l.446-451) "Differentiating the relation expresses the next derivative rationally
in the preceding ones": for some `m` all the derivatives of `g` lie in the field `F(g, δg, …,
δ^m g)`, and `δ^m g` is algebraic over `F(g, …, δ^{m-1} g)`. -/
theorem p2X_next_derivative_rational [CharZero k] (hF : p2R_Stable δ F) {g : K} (h : p2R_DA δ F g) :
    ∃ m : ℕ, IsAlgebraic (Algebra.adjoin F (Set.range fun i : Fin m ↦ (⇑δ)^[i] g)) ((⇑δ)^[m] g) ∧
      ∀ n : ℕ, (⇑δ)^[n] g ∈ F ⊔ adjoin k (Set.range fun i : Fin (m + 1) ↦ (⇑δ)^[i] g) := by
  obtain ⟨m, hm⟩ := p2R_exists_algebraic h
  refine ⟨m, hm, ?_⟩
  set T : Set K := Set.range fun i : Fin m ↦ (⇑δ)^[i] g with hT
  set T' : Set K := Set.range fun i : Fin (m + 1) ↦ (⇑δ)^[i] g with hT'
  set L : IntermediateField k K := F ⊔ adjoin k T with hL
  set M : IntermediateField k K := F ⊔ adjoin k T' with hM
  have hjet : ∀ i, i ≤ m → (⇑δ)^[i] g ∈ M := fun i hi ↦
    (le_sup_right : adjoin k T' ≤ M) (subset_adjoin k T' ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩)
  have hLs : L = adjoin k ((F : Set K) ∪ T) := by rw [hL, adjoin_union, adjoin_self]
  have hMs : M = adjoin k ((F : Set K) ∪ T') := by rw [hM, adjoin_union, adjoin_self]
  have hFM : ∀ t ∈ F, t ∈ M := fun t ht ↦ (le_sup_left : F ≤ M) ht
  have hLM : ∀ a ∈ L, a ∈ M ∧ δ a ∈ M := by
    intro a ha
    refine ⟨?_, p2R_deriv_adjoin δ ((F : Set K) ∪ T) M ?_ a (hLs ▸ ha)⟩
    · refine (sup_le le_sup_left ?_ : L ≤ M) ha
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hjet i i.2.le
    · rintro t (ht | ⟨i, rfl⟩)
      · exact ⟨hFM t ht, hFM _ (hF t ht)⟩
      · refine ⟨hjet i i.2.le, ?_⟩
        have h1 := hjet (i + 1) i.2
        rwa [Function.iterate_succ_apply'] at h1
  -- the next derivative
  set a := (⇑δ)^[m] g with ha
  have haL : IsAlgebraic L a := (p2R_isAlgebraic_sup_iff F T _).mpr hm
  have haM : a ∈ M := hjet m le_rfl
  have hint : IsIntegral L a := haL.isIntegral
  have hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hsep : aeval a (derivative (minpoly L a)) ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hmem : ∀ p : L[X], aeval a p ∈ M := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact mul_mem (hLM _ (p.coeff i).2).1 (pow_mem haM i)
  have hrel : ∑ i ∈ Finset.range ((minpoly L a).natDegree + 1),
      δ ((minpoly L a).coeff i : K) * a ^ i + aeval a (derivative (minpoly L a)) * δ a = 0 := by
    have h1 := congrArg δ (minpoly.aeval L a)
    rw [map_zero, aeval_eq_sum_range, map_sum] at h1
    rw [← h1, derivative_apply, Polynomial.sum_over_range _ (by simp), map_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, map_mul, map_pow, aeval_C,
      aeval_X, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]
    change δ ((minpoly L a).coeff i : K) * a ^ i + ((minpoly L a).coeff i : K) * i *
      a ^ (i - 1) * δ a = ((minpoly L a).coeff i : K) * (i * (a ^ (i - 1) * δ a)) +
        a ^ i * δ ((minpoly L a).coeff i : K)
    ring
  have hda : δ a ∈ M := by
    have h2 := (eq_div_iff hsep).mpr ((mul_comm _ _).trans
      (eq_neg_of_add_eq_zero_right hrel))
    rw [h2]
    refine div_mem (neg_mem (sum_mem fun i _ ↦ ?_)) (hmem _)
    exact mul_mem (hLM _ ((minpoly L a).coeff i).2).2 (pow_mem haM i)
  have hst : p2R_Stable δ M := by
    refine fun b hb ↦ p2R_deriv_adjoin δ ((F : Set K) ∪ T') M ?_ b (hMs ▸ hb)
    rintro t (ht | ⟨i, rfl⟩)
    · exact ⟨hFM t ht, hFM _ (hF t ht)⟩
    · refine ⟨hjet i (Nat.lt_succ_iff.1 i.2), ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 i.2) with hi | hi
      · have h1 := hjet (i + 1) hi
        rwa [Function.iterate_succ_apply'] at h1
      · dsimp only
        rw [hi]
        exact hda
  exact fun n ↦ p2R_iterate_mem hst (hjet 0 (Nat.zero_le m)) n

/-- The coefficients of the change from the `cδ`-derivatives to the `δ`-derivatives. -/
def p2X_aux_change (δ : Derivation k K K) (c : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => c * δ (p2X_aux_change δ c j 0)
  | j + 1, i + 1 => c * (δ (p2X_aux_change δ c j (i + 1)) + p2X_aux_change δ c j i)

/-- (Appendix I, l.461-468) "`D_b = (∂_ξ b)^{-1} ∂_ξ`. The change from these derivatives to `∂_ξ`
derivatives is triangular with nonzero diagonal" (`c = (∂_ξ b)^{-1} ≠ 0`); the coefficients lie
in every differential field that contains `c`, in particular in the one generated by `b`. -/
theorem p2X_triangular_change (δ : Derivation k K K) (c : K) (hc : c ≠ 0) :
    ∃ A : ℕ → ℕ → K, (∀ j, A j j = c ^ j ∧ A j j ≠ 0) ∧ (∀ j i, j < i → A j i = 0) ∧
      (∀ M : IntermediateField k K, p2R_Stable δ M → c ∈ M → ∀ j i, A j i ∈ M) ∧
      ∀ (g : K) (j : ℕ), (⇑(c • δ))^[j] g =
        ∑ i ∈ Finset.range (j + 1), A j i * (⇑δ)^[i] g := by
  have hlt : ∀ j i, j < i → p2X_aux_change δ c j i = 0 := by
    intro j
    induction j with
    | zero =>
      rintro (_ | i) hi
      · omega
      · rfl
    | succ j ih =>
      rintro (_ | i) hi
      · omega
      · rw [p2X_aux_change, ih _ (by omega), ih _ (by omega), map_zero, add_zero, mul_zero]
  have hdiag : ∀ j, p2X_aux_change δ c j j = c ^ j := by
    intro j
    induction j with
    | zero => rw [p2X_aux_change, pow_zero]
    | succ j ih =>
      rw [p2X_aux_change, hlt _ _ (Nat.lt_succ_self j), map_zero, zero_add, ih, pow_succ']
  refine ⟨p2X_aux_change δ c, fun j ↦ ⟨hdiag j, by rw [hdiag]; exact pow_ne_zero _ hc⟩, hlt,
    fun M hM hcM j ↦ ?_, fun g j ↦ ?_⟩
  · induction j with
    | zero =>
      rintro (_ | i)
      · exact M.one_mem
      · exact M.zero_mem
    | succ j ih =>
      rintro (_ | i)
      · exact M.mul_mem hcM (hM _ (ih 0))
      · exact M.mul_mem hcM (M.add_mem (hM _ (ih _)) (ih _))
  · induction j with
    | zero => simp [p2X_aux_change]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sum, Finset.sum_range_succ' _ (j + 1)]
      have h1 : ∀ i, (c • δ) (p2X_aux_change δ c j i * (⇑δ)^[i] g) =
          c * δ (p2X_aux_change δ c j i) * (⇑δ)^[i] g +
            c * p2X_aux_change δ c j i * (⇑δ)^[i + 1] g := by
        intro i
        rw [smul_apply, Derivation.leibniz, Function.iterate_succ_apply']
        simp only [smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_range_succ' _ j]
      have h2 : ∑ i ∈ Finset.range (j + 1), p2X_aux_change δ c (j + 1) (i + 1) * (⇑δ)^[i + 1] g =
          ∑ i ∈ Finset.range j, c * δ (p2X_aux_change δ c j (i + 1)) * (⇑δ)^[i + 1] g +
            ∑ i ∈ Finset.range (j + 1), c * p2X_aux_change δ c j i * (⇑δ)^[i + 1] g := by
        have h3 : ∑ i ∈ Finset.range j, c * δ (p2X_aux_change δ c j (i + 1)) * (⇑δ)^[i + 1] g =
            ∑ i ∈ Finset.range (j + 1), c * δ (p2X_aux_change δ c j (i + 1)) * (⇑δ)^[i + 1] g := by
          rw [Finset.sum_range_succ, hlt _ _ (Nat.lt_succ_self j), map_zero]
          ring
        rw [h3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [p2X_aux_change]
        ring
      rw [h2, p2X_aux_change]
      ring

/-- (Appendix I, l.470) "Constant inner arguments give constants on any compatible branch." -/
theorem p2X_constant_inner {E : Type u} [Field E] [CharZero E] {𝒦₁ 𝒦₂ : p2R_GermField E}
    (φ : p2R_Comp 𝒦₁ 𝒦₂)
    (hb : 𝒦₂.d (φ.map ⟨𝒦₁.x, φ.x_mem⟩) = 0) (a : φ.dom) :
    𝒦₂.d (φ.map a) = 0 ∧ p2R_DAx 𝒦₂ (φ.map a) := by
  have h : 𝒦₂.d (φ.map a) = 0 := by rw [φ.chain a, hb, mul_zero]
  exact ⟨h, (p2R_closure 𝒦₂).2.2.2.2.1 _ h⟩

end Closure

end Ising3D
