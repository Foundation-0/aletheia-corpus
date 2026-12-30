import AbcConjecture.NumberFields.Elimination.Algebra

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

section Graded

variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]

private def monomialOver (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K

private lemma monomialOver_apply (k : ℕ) (u : O) :
    monomialOver K k u = Polynomial.monomial k u := rfl

variable {K}

private lemma monomialOver_mul (a b : ℕ) (x y : O) :
    monomialOver K (a + b) (x * y) = monomialOver K a x * monomialOver K b y := by
  simp [monomialOver_apply, Polynomial.monomial_mul_monomial]

private lemma map_mul_monomialOver (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (monomialOver K (a + b)) = P.map (monomialOver K a) * Q.map (monomialOver K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, monomialOver_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← monomialOver_mul]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)

private lemma map_monomialOver_pow (U : Submodule K O) (k : ℕ) :
    U.map (monomialOver K 1) ^ k = (U ^ k).map (monomialOver K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [monomialOver_apply]
  | succ k ih => rw [pow_succ, pow_succ, ih, map_mul_monomialOver]

private lemma coeff_eq_zero_of_mem_iSup (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (monomialOver K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (monomialOver K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [map_monomialOver_pow, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, monomialOver_apply, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz

end Graded

theorem reductionOf : ReductionOf := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (monomialOver K 1)
  have hVfg : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, hV'V, hV'rank, -, hpow⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) hVfg (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at hpow
  have hinj : Function.Injective (monomialOver K 1 : MvPolynomial σ K → Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (monomialOver K 1)
  have hU'map : U'.map (monomialOver K 1) = V' :=
    Submodule.map_comap_eq_of_le (hV'V.trans (LinearMap.map_le_range (f := monomialOver K 1)))
  have hU'U : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hV'V (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), hU'map]
    exact hV'rank
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : monomialOver K (s + 1) u ∈ V ^ (s + 1) := by
      rw [map_monomialOver_pow]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hpow h1)
    rw [← hU'map, map_monomialOver_pow, ← map_mul_monomialOver] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hz0 := coeff_eq_zero_of_mem_iSup U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [monomialOver_apply, Polynomial.coeff_monomial, hz0, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have hiter : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hU'U
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have hU'I : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have hpowI : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hU'I hy)
  have hUJ : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have hJU : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have hResidue_embedding_map_pow : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hJU).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => hUJ (hU'U (hg i)), fun j => (hResidue_embedding_map_pow (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (hpowI j hy)
  exact hfin (hiter j hx)

end AbcNumberFields.Elimination
