import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree homogenisationEta kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

namespace HomogenisedRelationsVanish

section Hom
variable {ι : Type} {s : ℕ}

theorem aeval_monomial_scale {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem homogenisation_eq_sum_rename {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    homR (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (tT : Tw' ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold homR
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aeval_homogenisation {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : Tw' ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x tT ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (homR (s := s) w E U) = x tT ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x tT ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [homogenisation_eq_sum_rename, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_scale, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_coe (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def point (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : Tw' ι Unit s → F :=
  fun l => (homogenisedNumerators n k q J z u c l : F) / (q : F) ^ homogenisedDenominatorExp n k q J τ z u l

theorem point_tT (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    point (s := s) n k q J τ z u c tT = 1 / (q : F) ^ iQ n k q J := by
  simp [point, homogenisedNumerators, homogenisedDenominatorExp, tT]

theorem point_inl (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    point (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * point (s := s) n k q J τ z u c tT ^ kap n k τ l := by
  rw [point_tT, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aeval_point_homogenisation_eq_zero {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (point (s := s) n k q J τ z u c) (homR (s := s) (kap n k τ) (relWeight n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (kap n k τ) a ≤ relWeight n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (kap n k τ) a) ha
  rw [aeval_homogenisation (kap n k τ) (relWeight n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (point_inl n k q J τ z u c) hE,
    aeval_coe, hρ i]
  simp

theorem aeval_point_sig {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (point (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (qT j () 0) * X (qT j () 1) : MvPolynomial (Tw' ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [point, homogenisedNumerators, homogenisedDenominatorExp, qT]
  field_simp
  ring

theorem aeval_point_bezoutRelation {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (point (s := s) n k q J τ z u c)
      (X (qT j () 2) * X tT + X (qT j () 3) * X (qT j () 0) - 1 : MvPolynomial (Tw' ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, point_tT]
  simp [point, homogenisedNumerators, homogenisedDenominatorExp, qT]
  field_simp
  ring

end Field

end HomogenisedRelationsVanish

open HomogenisedRelationsVanish in
theorem relVanish : RelVanish := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have hq0 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (point n k q J τ z u c) (relH n k τ (relWeight n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aeval_point_homogenisation_eq_zero hρ i
    · cases f
      fin_cases a
      · exact aeval_point_sig hq0 j
      · exact aeval_point_bezoutRelation hq0 j
  · simp only [placeTower, pl', hj, ↓reduceDIte]
    rfl

end AbcNumberFields.DegreeFree.Homog
