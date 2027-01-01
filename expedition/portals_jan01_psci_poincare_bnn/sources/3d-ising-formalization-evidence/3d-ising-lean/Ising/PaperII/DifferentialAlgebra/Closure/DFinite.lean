import Ising.PaperII.DifferentialAlgebra.Closure.Closure

set_option autoImplicit false

/-!
# Paper II, Appendix I: D-finite elements of a differential field (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.77-81 (D-finite implies differentially
algebraic), l.478-490 (sums, antiderivatives of D-finite periods) and l.499-505 (products).

`K/k` is a field extension with a `k`-linear derivation `δ`, `F` an intermediate field stable
under `δ`.

* `p2R_DFin_iff_span`: `g` satisfies a nontrivial linear differential equation over `F` if and
  only if its derivatives span a finite-dimensional `F`-space; `p2R_DFin_iff_stable`: if and only
  if `g` lies in a finite-dimensional `F`-subspace stable under `δ`.
* `p2R_dfinSubalgebra`: the D-finite elements form an `F`-subalgebra of `K` (sums: union of the
  spans; products: the Leibniz rule puts the derivatives in the span of the products).
* `p2R_DFin_prim`: an antiderivative of a D-finite element is D-finite.
* `p2R_DA_of_DFin`: D-finite elements are differentially algebraic.
* `p2R_DFinx_iff_poly`: over `E(ξ)` the coefficients can be taken in `E[ξ]`.
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {δ : Derivation k K K}
  {F : IntermediateField k K}

/-- The Leibniz rule for a coefficient in a stable field: the derivative of `a v` lies in every
`F`-subspace that contains `v` and `δ v`. -/
theorem p2R_deriv_smul_mem (hF : p2R_Stable δ F) (V : Submodule F K) (a : F) {v : K}
    (hv : v ∈ V) (hdv : δ v ∈ V) : δ (a • v) ∈ V := by
  have h1 : δ (a • v) = a • δ v + (⟨δ a, hF a a.2⟩ : F) • v := by
    change δ ((a : K) * v) = (a : K) * δ v + δ (a : K) * v
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v]
  rw [h1]
  exact V.add_mem (V.smul_mem _ hdv) (V.smul_mem _ hv)

/-- The span of a set is stable under `δ` as soon as `δ` maps the set into the span. -/
theorem p2R_deriv_span (hF : p2R_Stable δ F) (T : Set K)
    (hT : ∀ t ∈ T, δ t ∈ Submodule.span F T) :
    ∀ v ∈ Submodule.span F T, δ v ∈ Submodule.span F T := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x hx hdx => exact p2R_deriv_smul_mem hF _ a hx hdx

/-- An element of a finite-dimensional stable subspace has finite-dimensional derivative
span. -/
theorem p2R_span_le_of_stable (V : Submodule F K) (hV : ∀ v ∈ V, δ v ∈ V) {g : K}
    (hg : g ∈ V) : Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g) ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hg
  | succ n ih =>
    change (⇑δ)^[n + 1] g ∈ V
    rw [Function.iterate_succ_apply']
    exact hV _ ih

/-- The derivative span is stable under `δ`. -/
theorem p2R_jetSpan_stable (hF : p2R_Stable δ F) (g : K) :
    ∀ v ∈ Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g),
      δ v ∈ Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g) := by
  refine p2R_deriv_span hF _ ?_
  rintro _ ⟨n, rfl⟩
  refine Submodule.subset_span ⟨n + 1, ?_⟩
  exact Function.iterate_succ_apply' _ _ _

/-- If the derivatives of `g` span a finite-dimensional space, then `g` is D-finite. -/
theorem p2R_DFin_of_span {g : K}
    (h : FiniteDimensional F (Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g))) :
    p2R_DFin δ F g := by
  classical
  have hdep : ¬ LinearIndependent F (fun n : ℕ ↦ (⇑δ)^[n] g) := by
    intro hind
    have h1 := hind
    have h2 : LinearIndependent F (fun n : ℕ ↦
        (⟨(⇑δ)^[n] g, Submodule.subset_span ⟨n, rfl⟩⟩ :
          Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g))) := by
      refine LinearIndependent.of_comp (Submodule.subtype _) ?_
      exact h1
    exact absurd h2.lt_aleph0_of_finiteDimensional (by simp)
  rw [linearIndependent_iff'] at hdep
  push Not at hdep
  obtain ⟨s, c, hsum, i, hi, hci⟩ := hdep
  refine ⟨s.sup id, fun j ↦ if (j : ℕ) ∈ s then c j else 0, fun h0 ↦ hci ?_, ?_⟩
  · have hle : i < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have h1 := congrFun h0 ⟨i, hle⟩
    simpa only [hi, ↓reduceIte, Pi.zero_apply] using h1
  · rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ ((if j ∈ s then c j else 0 : F) : K) * (⇑δ)^[j] g) (s.sup id + 1), ← hsum]
    symm
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    rw [← Finset.sum_subset hsub fun j _ hj ↦ by simp only [hj, ↓reduceIte, ZeroMemClass.coe_zero,
      zero_mul]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceIte, Algebra.smul_def]
    rfl

/-- If `g` is D-finite, then its derivatives span a finite-dimensional space: the equation
expresses the derivative of highest order rationally in the lower ones. -/
theorem p2R_span_of_DFin (hF : p2R_Stable δ F) {g : K} (h : p2R_DFin δ F g) :
    FiniteDimensional F (Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g)) := by
  classical
  obtain ⟨r, p, hp0, hp⟩ := h
  -- the highest index with a nonzero coefficient
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp0
  have hne : (Finset.univ.filter fun j : Fin (r + 1) ↦ p j ≠ 0).Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun j : Fin (r + 1) ↦ j) hne
  have hpn : p n ≠ 0 := (Finset.mem_filter.mp hn).2
  set T : Set K := (fun i : ℕ ↦ (⇑δ)^[i] g) '' Set.Iio (n : ℕ) with hT
  have hTfin : T.Finite := (Set.finite_Iio _).image _
  have hlead : (⇑δ)^[n] g ∈ Submodule.span F T := by
    have h1 : (p n : K) * (⇑δ)^[n] g = -∑ j ∈ Finset.univ.erase n, (p j : K) * (⇑δ)^[j] g := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at hp
      exact eq_neg_of_add_eq_zero_left hp
    have h2 : (⇑δ)^[n] g = (p n)⁻¹ • -∑ j ∈ Finset.univ.erase n, (p j : K) * (⇑δ)^[j] g := by
      have hpn' : (p n : K) ≠ 0 := fun h0 ↦ hpn (Subtype.ext h0)
      rw [← h1, Algebra.smul_def]
      change _ = ((p n)⁻¹ : K) * _
      rw [inv_mul_cancel_left₀ hpn']
    rw [h2]
    refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_))
    by_cases hpj : p j = 0
    · rw [hpj, ZeroMemClass.coe_zero, zero_mul]
      exact Submodule.zero_mem _
    · have hle := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩)
      have hlt : (j : ℕ) < n := lt_of_le_of_ne hle fun h0 ↦
        (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      exact Submodule.smul_mem _ (p j) (Submodule.subset_span ⟨j, hlt, rfl⟩)
  have hst : ∀ v ∈ Submodule.span F T, δ v ∈ Submodule.span F T := by
    refine p2R_deriv_span hF T ?_
    rintro _ ⟨i, hi, rfl⟩
    change δ ((⇑δ)^[i] g) ∈ _
    rw [← Function.iterate_succ_apply' (⇑δ) i g]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (Set.mem_Iio.mp hi)) with hlt | heq
    · exact Submodule.subset_span ⟨i + 1, hlt, rfl⟩
    · rw [heq]
      exact hlead
  have hg : g ∈ Submodule.span F T := by
    rcases Nat.eq_zero_or_pos (n : ℕ) with h0 | h0
    · have h1 := hlead
      rw [h0] at h1
      exact h1
    · exact Submodule.subset_span ⟨0, h0, rfl⟩
  have hfg : FiniteDimensional F (Submodule.span F T) := FiniteDimensional.span_of_finite F hTfin
  exact Submodule.finiteDimensional_of_le (p2R_span_le_of_stable _ hst hg)

/-- **D-finite elements and finite-dimensional derivative spans** (compare eq:periods): `g`
satisfies a nontrivial homogeneous linear differential equation over `F` if and only if its
derivatives span a finite-dimensional vector space over `F`. -/
theorem p2R_DFin_iff_span (hF : p2R_Stable δ F) (g : K) :
    p2R_DFin δ F g ↔
      FiniteDimensional F (Submodule.span F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g)) :=
  ⟨p2R_span_of_DFin hF, p2R_DFin_of_span⟩

/-- `g` is D-finite if and only if it lies in a finite-dimensional `F`-subspace stable under
`δ`. -/
theorem p2R_DFin_iff_stable (hF : p2R_Stable δ F) (g : K) :
    p2R_DFin δ F g ↔
      ∃ V : Submodule F K, V.FG ∧ (∀ v ∈ V, δ v ∈ V) ∧ g ∈ V := by
  constructor
  · intro h
    exact ⟨_, Module.Finite.iff_fg.mp (p2R_span_of_DFin hF h), p2R_jetSpan_stable hF g,
      Submodule.subset_span ⟨0, rfl⟩⟩
  · rintro ⟨V, hfg, hst, hg⟩
    have : FiniteDimensional F V := Module.Finite.iff_fg.mpr hfg
    exact p2R_DFin_of_span (Submodule.finiteDimensional_of_le (p2R_span_le_of_stable V hst hg))

/-- Elements of the base field are D-finite. -/
theorem p2R_DFin_of_mem (hF : p2R_Stable δ F) {f : K} (hf : f ∈ F) : p2R_DFin δ F f := by
  refine (p2R_DFin_iff_stable hF f).mpr ⟨Submodule.span F {1}, Submodule.fg_span_singleton _,
    p2R_deriv_span hF _ ?_, ?_⟩
  · rintro t rfl
    rw [δ.map_one_eq_zero]
    exact Submodule.zero_mem _
  · exact Submodule.mem_span_singleton.mpr ⟨⟨f, hf⟩, by
      rw [Algebra.smul_def, mul_one]
      rfl⟩

/-- Sums of D-finite elements are D-finite (l.487-488). -/
theorem p2R_DFin_add (hF : p2R_Stable δ F) {f g : K} (hf : p2R_DFin δ F f)
    (hg : p2R_DFin δ F g) : p2R_DFin δ F (f + g) := by
  obtain ⟨V, hV, hVs, hfV⟩ := (p2R_DFin_iff_stable hF f).mp hf
  obtain ⟨W, hW, hWs, hgW⟩ := (p2R_DFin_iff_stable hF g).mp hg
  refine (p2R_DFin_iff_stable hF _).mpr ⟨V ⊔ W, hV.sup hW, ?_, Submodule.add_mem_sup hfV hgW⟩
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (hVs a ha) (hWs b hb)

/-- **Products of D-finite elements are D-finite** (audit I.52, l.500-504): by the Leibniz rule
every derivative of `f g` is in the span of the products of the elements of the two
finite-dimensional spaces. -/
theorem p2R_DFin_mul (hF : p2R_Stable δ F) {f g : K} (hf : p2R_DFin δ F f)
    (hg : p2R_DFin δ F g) : p2R_DFin δ F (f * g) := by
  obtain ⟨V, hV, hVs, hfV⟩ := (p2R_DFin_iff_stable hF f).mp hf
  obtain ⟨W, hW, hWs, hgW⟩ := (p2R_DFin_iff_stable hF g).mp hg
  refine (p2R_DFin_iff_stable hF _).mpr ⟨V * W, hV.mul hW, ?_, Submodule.mul_mem_mul hfV hgW⟩
  intro v hv
  induction hv using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul ha (hWs b hb))
      (Submodule.mul_mem_mul (hVs a ha) hb)
  | add a _ b _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- **The D-finite elements form an `F`-subalgebra** of `K`. -/
def p2R_dfinSubalgebra (hF : p2R_Stable δ F) : Subalgebra F K where
  carrier := {g | p2R_DFin δ F g}
  mul_mem' := p2R_DFin_mul hF
  add_mem' := p2R_DFin_add hF
  algebraMap_mem' a := p2R_DFin_of_mem hF a.2

/-- **Antiderivatives of D-finite elements are D-finite** (l.484-486: compose the annihilating
operator with `∂_ξ` on the right). -/
theorem p2R_DFin_prim {g : K} (h : p2R_DFin δ F (δ g)) : p2R_DFin δ F g := by
  obtain ⟨r, p, hp0, hp⟩ := h
  refine ⟨r + 1, Fin.cons 0 p, fun h0 ↦ hp0 ?_, ?_⟩
  · funext j
    have h1 := congrFun h0 j.succ
    rwa [Fin.cons_succ] at h1
  · rw [Fin.sum_univ_succ, Fin.cons_zero, ZeroMemClass.coe_zero, zero_mul, zero_add, ← hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.cons_succ, Fin.val_succ, Function.iterate_succ_apply]

/-- **D-finite implies differentially algebraic** (App. I l.79-81). -/
theorem p2R_DA_of_DFin {g : K} (h : p2R_DFin δ F g) : p2R_DA δ F g := by
  classical
  obtain ⟨r, p, hp0, hp⟩ := h
  refine ⟨∑ j : Fin (r + 1), MvPolynomial.C (p j) * MvPolynomial.X (j : ℕ), fun h0 ↦ hp0 ?_, ?_⟩
  · funext i
    have h1 := congrArg (fun q : MvPolynomial ℕ F ↦ q.coeff (Finsupp.single (i : ℕ) 1)) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), Fin.val_inj] at h1
    simpa using h1
  · rw [map_sum, ← hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl

end

/-! ## Fields of germs: polynomial coefficients -/

section Germs

universe u

variable {E : Type u} [Field E] {𝒦 : p2R_GermField E}

/-- The coordinate `ξ` is transcendental over the constants `E` (characteristic zero): a
derivation vanishes on algebraic elements, and `∂_ξ ξ = 1`. -/
theorem p2R_x_transcendental [CharZero E] (𝒦 : p2R_GermField E) : Transcendental E 𝒦.x := by
  intro hx
  have h1 := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval E 𝒦.x)
  have h2 : 𝒦.d (Polynomial.aeval 𝒦.x (minpoly E 𝒦.x)) =
      Polynomial.aeval 𝒦.x (Polynomial.derivative (minpoly E 𝒦.x)) * 𝒦.d 𝒦.x := by
    rw [Derivation.map_aeval, smul_eq_mul]
  rw [minpoly.aeval, map_zero, 𝒦.d_x, mul_one] at h2
  exact h1 h2.symm

/-- A finite family of elements of `E(ξ)` has a common denominator in `E[ξ]`. -/
theorem p2R_rat_common_denominator [CharZero E] {ι : Type*} (s : Finset ι)
    (a : ι → p2R_rat 𝒦) :
    ∃ (q : E[X]) (p : ι → E[X]), q ≠ 0 ∧
      ∀ i ∈ s, Polynomial.aeval 𝒦.x q * (a i : 𝒦.K) = Polynomial.aeval 𝒦.x (p i) := by
  classical
  have h1 : ∀ i, ∃ p q : E[X], q ≠ 0 ∧
      Polynomial.aeval 𝒦.x q * (a i : 𝒦.K) = Polynomial.aeval 𝒦.x p := by
    intro i
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff E (a i : 𝒦.K)).mp (a i).2
    by_cases hq : Polynomial.aeval 𝒦.x q = 0
    · exact ⟨0, 1, one_ne_zero, by rw [hpq, hq, div_zero, mul_zero, map_zero]⟩
    · refine ⟨p, q, fun h0 ↦ hq (by rw [h0, map_zero]), ?_⟩
      rw [hpq, mul_div_cancel₀ _ hq]
  choose p q hq hpq using h1
  refine ⟨∏ i ∈ s, q i, fun i ↦ p i * ∏ j ∈ s.erase i, q j,
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq i, fun i hi ↦ ?_⟩
  rw [← Finset.mul_prod_erase s q hi, map_mul, map_mul, ← hpq i]
  ring

/-- **The definition of D-finiteness in the paper's wording** (l.77-79): over `E(ξ)` the
coefficients of the linear differential equation can be taken in `E[ξ]`. -/
theorem p2R_DFinx_iff_poly [CharZero E] (g : 𝒦.K) :
    p2R_DFinx 𝒦 g ↔ ∃ (r : ℕ) (p : Fin (r + 1) → E[X]), p ≠ 0 ∧
      ∑ j, Polynomial.aeval 𝒦.x (p j) * (⇑𝒦.d)^[j] g = 0 := by
  have hinj := (transcendental_iff_injective.mp (p2R_x_transcendental 𝒦))
  constructor
  · rintro ⟨r, a, ha0, ha⟩
    obtain ⟨q, p, hq, hp⟩ := p2R_rat_common_denominator Finset.univ a
    have hq' : Polynomial.aeval 𝒦.x q ≠ 0 := fun h0 ↦ hq (hinj (by rw [h0, map_zero]))
    refine ⟨r, p, fun h0 ↦ ha0 ?_, ?_⟩
    · funext j
      have h1 := hp j (Finset.mem_univ j)
      rw [h0, Pi.zero_apply, map_zero] at h1
      exact Subtype.ext ((mul_eq_zero.mp h1).resolve_left hq')
    · rw [← mul_zero (Polynomial.aeval 𝒦.x q), ← ha, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hp j (Finset.mem_univ j), mul_assoc]
  · rintro ⟨r, p, hp0, hp⟩
    have hmem : ∀ q : E[X], Polynomial.aeval 𝒦.x q ∈ p2R_rat 𝒦 := fun q ↦ by
      have h1 : 𝒦.x ∈ p2R_rat 𝒦 := IntermediateField.mem_adjoin_simple_self E 𝒦.x
      have h2 := (Polynomial.aeval (⟨𝒦.x, h1⟩ : p2R_rat 𝒦) q).2
      rwa [show ((Polynomial.aeval (⟨𝒦.x, h1⟩ : p2R_rat 𝒦) q : p2R_rat 𝒦) : 𝒦.K) =
        Polynomial.aeval 𝒦.x q from (Polynomial.aeval_algHom_apply (p2R_rat 𝒦).val _ q).symm]
        at h2
    refine ⟨r, fun j ↦ ⟨Polynomial.aeval 𝒦.x (p j), hmem _⟩, fun h0 ↦ hp0 ?_, hp⟩
    funext j
    exact hinj ((congrArg Subtype.val (congrFun h0 j)).trans (map_zero _).symm)

end Germs

end Ising3D
