import AbcConjecture.NumberFields.Elimination.Algebra

open MvPolynomial
noncomputable section
namespace AbcNumberFields.Elimination

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

abbrev BaseField (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

def toFibre : MvPolynomial σ K →ₐ[K] MvPolynomial φ (BaseField f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

theorem toFibre_X (v : φ) : toFibre f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [toFibre, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

private theorem toFibre_X_of_notMem {s : σ} (h : s ∉ Set.range f) :
    toFibre f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [toFibre, aeval_X, dite_eq_right h]

private theorem algebraMap_base_C (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (BaseField f K) (C r) =
      algebraMap K (BaseField f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (BaseField f K),
    MvPolynomial.algebraMap_eq]

private def toBasePoly :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

private def ofBasePoly :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

private theorem ofBasePoly_toBasePoly (p : MvPolynomial σ K) : ofBasePoly f (toBasePoly f p) = p := by
  have key : (ofBasePoly f).comp (toBasePoly f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [toBasePoly, ofBasePoly, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          toBasePoly, aeval_X, dite_eq_left h, ofBasePoly, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [toBasePoly, aeval_X, dite_eq_right h, ofBasePoly]
  exact DFunLike.congr_fun key p

private theorem toFibre_eq_map_toBasePoly (p : MvPolynomial σ K) :
    toFibre f p = MvPolynomial.map (algebraMap _ (BaseField f K)) (toBasePoly f p) := by
  have key : (toFibre f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (BaseField f K))).comp (toBasePoly f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, algebraMap_base_C]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [toFibre, toBasePoly, aeval_X, dite_eq_left h]
      · simp [toFibre, toBasePoly, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

theorem toFibre_injective : Function.Injective (toFibre f (K := K)) := by
  intro p q h
  rw [toFibre_eq_map_toBasePoly, toFibre_eq_map_toBasePoly] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (BaseField f K)) h
  rw [← ofBasePoly_toBasePoly f p, ← ofBasePoly_toBasePoly f q, h']

private theorem toFibre_rename_val (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    toFibre f (rename Subtype.val q) = C (algebraMap _ (BaseField f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toFibre, MvPolynomial.algebraMap_eq, algebraMap_base_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, toFibre_X_of_notMem f s.2]

theorem isUnit_toFibre {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (toFibre f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (BaseField f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (BaseField f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [toFibre_rename_val f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

def shiftExt (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (BaseField f K) →ₐ[BaseField f K] MvPolynomial φ (MvPolynomial φ (BaseField f K)) :=
  aeval fun v => MvPolynomial.map (toFibre f (K := K)).toRingHom (τ (X (f v)))

theorem shiftExt_toFibre (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    shiftExt f τ (toFibre f Q) = MvPolynomial.map (toFibre f (K := K)).toRingHom (τ Q) := by
  have key : (shiftExt f τ).toRingHom.comp (toFibre f (K := K)).toRingHom =
      (MvPolynomial.map (toFibre f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, shiftExt, toFibre]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [toFibre_X, shiftExt]
      · simp [toFibre_X_of_notMem f h, shiftExt, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

def liftFibre : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (BaseField f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (toFibre f (K := K)).toRingHom)

private theorem exists_mul_eq_polynomialMap {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

private theorem exists_mul_eq_mvPolynomialMap {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

private theorem exists_mul_eq_of_mem_span_image {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

private abbrev baseDenominators (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

private theorem exists_mul_eq_toFibre (y : MvPolynomial φ (BaseField f K)) :
    ∃ d ∈ baseDenominators f K, ∃ x, (toFibre f (K := K)).toRingHom x = (toFibre f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [toFibre_rename_val, toFibre_rename_val, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, toFibre_X, mul_assoc]⟩

theorem exists_of_monic_mem_span_liftFibre (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (BaseField f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (BaseField f K)))) ∈ Ideal.span (liftFibre f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := exists_mul_eq_of_mem_span_image (liftFibre f) _
    (exists_mul_eq_mvPolynomialMap _ _ (exists_mul_eq_polynomialMap _ _ (exists_mul_eq_toFibre f))) G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := toFibre f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      liftFibre f (C M) = C (M.map (toFibre f (K := K)).toRingHom) := by
    intro M
    simp [liftFibre]
  have hd : liftFibre f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have hxM : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (toFibre f (K := K)).toRingHom)
      (Polynomial.map_injective _ (toFibre_injective f))
    change liftFibre f x = liftFibre f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [liftFibre, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have hMmap : M.map (toFibre f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [hxM, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply toFibre_injective f
    have h1 := Polynomial.leadingCoeff_map_of_injective (toFibre_injective f (K := K)) M
    rw [hMmap, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, hxM ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end AbcNumberFields.Elimination
