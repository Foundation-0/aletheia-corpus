import Ising.Shared.Theta.Poles.IntegralityAndPoles

/-!
# Stage C5 of Theorem 6.4: monomial independence and the selection of a relative basis

The algebraic part of the proof of Theorem 6.4 of the article on the cubic Ising model, for an
element `Z ∈ F₂⸨y⸩` integral over `F₂[y]` with minimal polynomial `Q` over `F₂[y]`
(`e = deg_T Q`, `h = deg_y Q(0)`):

* `artTowerC5_monomial_indep`: the monomials `yⁱ Zᵃ`, `i < h`, are linearly independent over
  `F₂`. A relation is a polynomial `R ∈ F₂[y][T]` with all coefficients of degree `< h`; it is a
  multiple `Q B` (`minpoly.isIntegrallyClosed_dvd`), and the lowest nonzero coefficient of `Q B`
  is `Q(0)` times that of `B`, of degree `≥ h`; so `R = 0`.
* `artTowerC5_norm_degree`: for `x ∈ L_n`, `e · deg N_{L_n/F₂(y)}(x) = 2ⁿ · h` (the norm is
  `(± Q(0))^{2ⁿ/e}`, `Algebra.norm_eq_norm_adjoin`).
* `artTowerC5_select`: a subfamily of `S_0, …, S_{D-1}` (`D = 2^m`) linearly independent over
  `F₂(y, Z)` with at least `D/e` members (tower law for the `F₂(y, Z)`-span of the `S_k`).
* `artTowerC5_product_indep`: the products `yⁱ Zᵃ v_l` of the monomials with such a family are
  linearly independent over `F₂`.
-/

open PowerSeries IntermediateField

namespace Ising3D

/-- `F₂[y]` acts on `F₂⸨y⸩` without torsion. -/
theorem artTowerC5_torsionFree :
    Module.IsTorsionFree (Polynomial (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (Polynomial.algebraMap_hahnSeries_injective ℤ)

/-- The image of the monomial `c yⁱ ∈ F₂[y]` in `F₂⸨y⸩`. -/
theorem artTowerC5_algebraMap_monomial (i : ℕ) (c : ZMod 2) :
    algebraMap (Polynomial (ZMod 2)) (LaurentSeries (ZMod 2)) (Polynomial.monomial i c) =
      c • ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ i := by
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_monomial]
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
  · rw [map_zero, map_zero, zero_smul]
  · rw [show (monomial i (1 : ZMod 2)) = X ^ i from (PowerSeries.X_pow_eq i).symm, map_pow]
    exact (one_smul _ _).symm

/-- **Monomial independence.** If `Z ∈ F₂⸨y⸩` is integral over `F₂[y]` and the constant
coefficient of its minimal polynomial over `F₂[y]` is a nonzero polynomial of degree `h`, the
monomials `yⁱ Zᵃ`, `i < h`, are linearly independent over `F₂` (any `F₂[y]`-relation is a multiple
of the minimal polynomial, whose lowest nonzero coefficient has degree at least `h`). -/
theorem artTowerC5_monomial_indep {Z : LaurentSeries (ZMod 2)}
    (hZ : IsIntegral (Polynomial (ZMod 2)) Z)
    (hc : (minpoly (Polynomial (ZMod 2)) Z).coeff 0 ≠ 0) (A : ℕ) :
    LinearIndependent (ZMod 2) (fun p : Fin ((minpoly (Polynomial (ZMod 2)) Z).coeff 0).natDegree ×
      Fin A ↦ ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ (p.1 : ℕ) * Z ^ (p.2 : ℕ)) := by
  have := artTowerC5_torsionFree
  set Q := minpoly (Polynomial (ZMod 2)) Z with hQ
  set h := (Q.coeff 0).natDegree with hh
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set R : Polynomial (Polynomial (ZMod 2)) := ∑ p : Fin h × Fin A,
    Polynomial.monomial (p.2 : ℕ) (Polynomial.monomial (p.1 : ℕ) (g p)) with hR
  have hcoeff : ∀ a i, (R.coeff a).coeff i =
      ∑ p : Fin h × Fin A, if (p.2 : ℕ) = a ∧ (p.1 : ℕ) = i then g p else 0 := by
    intro a i
    rw [hR, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Polynomial.coeff_monomial]
    by_cases h1 : (p.2 : ℕ) = a
    · by_cases h2 : (p.1 : ℕ) = i
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  have haeval : Polynomial.aeval Z R = 0 := by
    rw [hR, map_sum, ← hg]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Polynomial.aeval_monomial, artTowerC5_algebraMap_monomial, smul_mul_assoc]
  have hR0 : R = 0 := by
    by_contra hR0
    obtain ⟨B, hB⟩ := minpoly.isIntegrallyClosed_dvd hZ haeval
    have hB0 : B ≠ 0 := by rintro rfl; rw [mul_zero] at hB; exact hR0 hB
    have ht := Polynomial.trailingCoeff_mul Q B
    rw [← hB] at ht
    have hQt : Q.trailingCoeff = Q.coeff 0 := by
      rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc)]
    rw [hQt] at ht
    have hBt : B.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hB0
    have hge : h ≤ R.trailingCoeff.natDegree := by
      rw [ht, Polynomial.natDegree_mul hc hBt]
      exact Nat.le_add_right _ _
    have hRt : R.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hR0
    have hlt : R.trailingCoeff.natDegree < h := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hRt, Polynomial.degree_lt_iff_coeff_zero]
      intro i hi
      rw [Polynomial.trailingCoeff, hcoeff]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have : (p.1 : ℕ) ≠ i := by have := p.1.2; omega
      simp [this]
    omega
  intro p
  have h1 := hcoeff p.2 p.1
  rw [hR0, Polynomial.coeff_zero, Polynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by
    have : ¬ ((q.2 : ℕ) = p.2 ∧ (q.1 : ℕ) = p.1) := fun h2 ↦
      hq (Prod.ext (Fin.ext h2.2) (Fin.ext h2.1))
    simp only [this, ↓reduceIte]) (by simp)] at h1
  simpa using h1.symm


/-- `deg (x^f) = f deg x` for a nonzero rational function. -/
theorem artTowerC5_intDegree_pow {x : RatFunc (ZMod 2)} (hx : x ≠ 0) (f : ℕ) :
    (x ^ f).intDegree = f * x.intDegree := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero f hx) hx, ih]
    push_cast
    ring

/-- The minimal polynomial over `F₂(y)` of an element of `F₂⸨y⸩` integral over `F₂[y]` is the
image of its minimal polynomial over `F₂[y]` (Gauss's lemma). -/
theorem artTowerC5_minpoly_eq {Z : LaurentSeries (ZMod 2)}
    (hZ : IsIntegral (Polynomial (ZMod 2)) Z) :
    minpoly (RatFunc (ZMod 2)) Z = (minpoly (Polynomial (ZMod 2)) Z).map
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) :=
  minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc (ZMod 2)) hZ

/-- The degree over `F₂(y)` of an element integral over `F₂[y]` is the degree of its minimal
polynomial over `F₂[y]`. -/
theorem artTowerC5_natDegree_minpoly {Z : LaurentSeries (ZMod 2)}
    (hZ : IsIntegral (Polynomial (ZMod 2)) Z) :
    (minpoly (RatFunc (ZMod 2)) Z).natDegree = (minpoly (Polynomial (ZMod 2)) Z).natDegree := by
  rw [artTowerC5_minpoly_eq hZ]
  exact Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _

/-- **Norm and minimal polynomial.** For a nonzero `x ∈ L_n`, `N = 2ⁿ`, integral over `F₂[y]`,
with minimal polynomial `Q` over `F₂[y]` of degree `e`:
`e · deg N_{L_n/F₂(y)}(x) = N · deg Q(0)` (the norm is `(± Q(0))^{N/e}`). Also `Q(0) ≠ 0`. -/
theorem artTowerC5_norm_degree (n : ℕ) (x : artTower_Ly n)
    (hx : IsIntegral (Polynomial (ZMod 2)) (x : LaurentSeries (ZMod 2))) (hx0 : x ≠ 0) :
    (minpoly (Polynomial (ZMod 2)) (x : LaurentSeries (ZMod 2))).coeff 0 ≠ 0 ∧
      ((minpoly (Polynomial (ZMod 2)) (x : LaurentSeries (ZMod 2))).natDegree : ℤ) *
          (Algebra.norm (RatFunc (ZMod 2)) x).intDegree =
        2 ^ n * ((minpoly (Polynomial (ZMod 2)) (x : LaurentSeries (ZMod 2))).coeff 0).natDegree
        := by
  set Q := minpoly (Polynomial (ZMod 2)) (x : LaurentSeries (ZMod 2)) with hQ
  have hfin : FiniteDimensional (RatFunc (ZMod 2)) (artTower_Ly n) :=
    Module.finite_of_finrank_pos (by rw [(artIndep_S_basis n).1]; positivity)
  have hxK : IsIntegral (RatFunc (ZMod 2)) x := IsIntegral.of_finite _ x
  have hmin : minpoly (RatFunc (ZMod 2)) x =
      Q.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) := by
    rw [← minpoly.algebraMap_eq (algebraMap (artTower_Ly n) (LaurentSeries (ZMod 2))).injective x]
    exact artTowerC5_minpoly_eq hx
  have hdeg : (minpoly (RatFunc (ZMod 2)) x).natDegree = Q.natDegree := by
    rw [hmin]
    exact Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
  have hcK : (minpoly (RatFunc (ZMod 2)) x).coeff 0 =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Q.coeff 0) := by
    rw [hmin, Polynomial.coeff_map]
  have hc0K : (minpoly (RatFunc (ZMod 2)) x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxK hx0
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h
    rw [hcK, h, map_zero] at hc0K
    exact hc0K rfl
  refine ⟨hc0, ?_⟩
  have hnorm := Algebra.norm_eq_norm_adjoin (RatFunc (ZMod 2)) x
  have hgen : Algebra.norm (RatFunc (ZMod 2)) (IntermediateField.AdjoinSimple.gen
      (RatFunc (ZMod 2)) x) = (-1) ^ Q.natDegree *
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Q.coeff 0) := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hxK)
    rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, hdeg, hcK] at h
    exact h
  have htower := Module.finrank_mul_finrank (RatFunc (ZMod 2))
    (RatFunc (ZMod 2))⟮x⟯ (artTower_Ly n)
  rw [adjoin.finrank hxK, hdeg, (artIndep_S_basis n).1] at htower
  have hne : (-1 : RatFunc (ZMod 2)) ^ Q.natDegree *
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Q.coeff 0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (fun h ↦ hc0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h))
  have hsign : ((-1 : RatFunc (ZMod 2)) ^ Q.natDegree *
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Q.coeff 0)).intDegree =
        (Q.coeff 0).natDegree := by
    rcases neg_one_pow_eq_or (RatFunc (ZMod 2)) Q.natDegree with h | h
    · rw [h, one_mul, RatFunc.intDegree_polynomial]
    · rw [h, neg_one_mul, RatFunc.intDegree_neg, RatFunc.intDegree_polynomial]
  rw [hnorm, hgen, artTowerC5_intDegree_pow hne, hsign, ← mul_assoc]
  exact_mod_cast congrArg (· * (Q.coeff 0).natDegree) htower

set_option synthInstance.maxHeartbeats 400000 in
/-- **Selection of a basis over `F₂(y, Z)`.** For `Z` integral over `F₂[y]` with minimal
polynomial of degree `e`, and `D = 2^m`, some subfamily `S_{a(l)}` of `S_0, …, S_{D-1}` is
linearly independent over `F₂(y, Z)` and has at least `D/e` members. -/
theorem artTowerC5_select {Z : LaurentSeries (ZMod 2)} (hZ : IsIntegral (Polynomial (ZMod 2)) Z)
    (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → Fin (2 ^ m)),
      LinearIndependent (IntermediateField.adjoin (RatFunc (ZMod 2)) {Z})
          (fun l ↦ artTower_S (a l)) ∧
        2 ^ m ≤ (minpoly (Polynomial (ZMod 2)) Z).natDegree * Fintype.card κ := by
  set E := IntermediateField.adjoin (RatFunc (ZMod 2)) {Z} with hEdef
  have hZK : IsIntegral (RatFunc (ZMod 2)) Z := hZ.tower_top
  set v : Fin (2 ^ m) → LaurentSeries (ZMod 2) := fun k ↦ artTower_S k with hv
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' E v
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, a, hli, ?_⟩
  set W := Submodule.span E (Set.range v) with hW
  have h1 : Module.finrank E W = Fintype.card κ := by
    rw [← hspan]
    exact finrank_span_eq_card hli
  have hE : Module.finrank (RatFunc (ZMod 2)) E = (minpoly (Polynomial (ZMod 2)) Z).natDegree := by
    rw [hEdef, adjoin.finrank hZK, artTowerC5_natDegree_minpoly hZ]
  have hfinE : FiniteDimensional (RatFunc (ZMod 2)) E := adjoin.finiteDimensional hZK
  have hfinW : FiniteDimensional E W := FiniteDimensional.span_of_finite E (Set.finite_range v)
  have hfinKW : Module.Finite (RatFunc (ZMod 2)) W := Module.Finite.trans E W
  have htower := Module.finrank_mul_finrank (RatFunc (ZMod 2)) E W
  let ι : W →ₗ[RatFunc (ZMod 2)] LaurentSeries (ZMod 2) :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hv' : LinearIndependent (RatFunc (ZMod 2))
      (fun k : Fin (2 ^ m) ↦ (⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ : W)) :=
    LinearIndependent.of_comp ι (artIndep_S_basis m).2.2
  have h2 := hv'.fintype_card_le_finrank
  rw [Fintype.card_fin, ← htower, hE, h1] at h2
  exact h2

/-- `y ∈ F₂(y, Z)`. -/
theorem artTowerC5_y_mem_adjoin (Z : LaurentSeries (ZMod 2)) :
    ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∈
      IntermediateField.adjoin (RatFunc (ZMod 2)) {Z} := by
  rw [HahnSeries.ofPowerSeries_X, ← modTwo_algebraMap_X]
  exact IntermediateField.algebraMap_mem _ _

/-- **Independent products.** With `Z` as in `artTowerC5_monomial_indep` (`h = deg Q(0)`) and a
family `c` linearly independent over `F₂(y, Z)`, the products `yⁱ Zᵃ c_l`, `i < h`, `a < A`, are
linearly independent over `F₂`. -/
theorem artTowerC5_product_indep {Z : LaurentSeries (ZMod 2)}
    (hZ : IsIntegral (Polynomial (ZMod 2)) Z)
    (hc : (minpoly (Polynomial (ZMod 2)) Z).coeff 0 ≠ 0) (A : ℕ) {κ : Type}
    (c : κ → LaurentSeries (ZMod 2))
    (hli : LinearIndependent (IntermediateField.adjoin (RatFunc (ZMod 2)) {Z}) c) :
    LinearIndependent (ZMod 2) (fun p : (Fin ((minpoly (Polynomial (ZMod 2)) Z).coeff 0).natDegree ×
      Fin A) × κ ↦ ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ (p.1.1 : ℕ) * Z ^ (p.1.2 : ℕ) *
        c p.2) := by
  set E := IntermediateField.adjoin (RatFunc (ZMod 2)) {Z} with hEdef
  have hmem : ∀ i a : ℕ, ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ i * Z ^ a ∈ E :=
    fun i a ↦ mul_mem (pow_mem (artTowerC5_y_mem_adjoin Z) i)
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ Z) a)
  let b : Fin ((minpoly (Polynomial (ZMod 2)) Z).coeff 0).natDegree × Fin A → E :=
    fun p ↦ ⟨_, hmem p.1 p.2⟩
  let ι : E →ₗ[ZMod 2] LaurentSeries (ZMod 2) :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hb : LinearIndependent (ZMod 2) b :=
    LinearIndependent.of_comp ι (artTowerC5_monomial_indep hZ hc A)
  have h := linearIndependent_smul hb hli
  have hfun : (fun p : (Fin ((minpoly (Polynomial (ZMod 2)) Z).coeff 0).natDegree × Fin A) × κ ↦
      b p.1 • c p.2) = fun p ↦ ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ (p.1.1 : ℕ) *
        Z ^ (p.1.2 : ℕ) * c p.2 := by
    funext p
    rw [Algebra.smul_def]
    rfl
  rw [hfun] at h
  exact h

end Ising3D
