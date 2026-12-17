/- Reading edition
Establishes algebraic span descent, bounded polynomial representations and theta section
vanishing, then relates Galois actions on torsion to certificate data.
-/

import P.Periods.B.BoundedSeparatingRelationsAndFixedFields
import P.Periods.T.ThetaCertificateSearchCriteria

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses Transcendence.K Matrix Module NumberField Height

theorem mem_span_of_map_mem_span2 (e : AlgNumbers →+* ℂ) {ι : Type} {v : ι → AlgNumbers} {S : Set (ι → AlgNumbers)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span AlgNumbers S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap AlgNumbers ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → AlgNumbers) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span AlgNumbers S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem exists_bounded_witness {K : Type} [Field K] [NumberField K] (i : K →+* AlgNumbers) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mul_height_le_three_pow_of_log_height (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, hdLe, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (hdLe.trans hx) ((norm_embedding_le_mul_height4 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (hdLe.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem IsWeightedAutomorphic.eq_zero_of_vanishing_torsion {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : IsWeightedAutomorphic N Ω r F) (h : CellAssignment Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : LayeredIndex (Fin g) (N * M), F (scaledShiftPoint M (PiIExponential.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.exists_torsion_representation h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := PiIExponential.reduce2 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show PiIExponential.up (0 : LayeredIndex (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (scaledShiftPoint M (PiIExponential.up a))
  rw [z, translateWitt, show scaledShiftPoint M (PiIExponential.up a) + _ = scaledShiftPoint M l by
    rw [hq, scaledShiftPoint, scaledShiftPoint, PiIExponential.latticePoint_add, PiIExponential.latticePoint_zsmul, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : ComplexSubfield} {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ} {F : UniformizationData A e g}
  {X : ThetaCoverData g k (AbelianVarietyGalois.CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (AbelianVarietyGalois.Invariant2 (e '' K))}

theorem UniformizationData.IsUniformizedBy.exp_ker_compatible (c : F.IsUniformizedBy X) : IsPeriodLatticeCommensurable F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have hOmegaMul (m : symplecticIndex g → ℤ) :
      remaining_condition X.Ω (localShiftPoint (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, Transcendence.K.remaining_condition]
    rfl
  refine ⟨X.siegelProof, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (hOmegaMul (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (hOmegaMul m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem UniformizationData.IsUniformizedBy.action_map (c : F.IsUniformizedBy X) {σ : AbelianVarietyGalois.Invariant2 (e '' K)} {γ : AbelianVarietyGalois.absoluteGaloisGroup K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : AbelianVarietyGalois.GeometricPoint2 A) :
    X.action σ (AbelianVarietyGalois.CoordinateFamily.map A e rfl P) = AbelianVarietyGalois.CoordinateFamily.map A e rfl (γ • P) := by
  refine AbelianVarietyGalois.CoordinateFamily.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (AbelianVarietyGalois.specMap2 e) P.schemeHom) =
    CategoryTheory.CategoryStruct.comp (AbelianVarietyGalois.specMap2 e)
      (CategoryTheory.CategoryStruct.comp (AbelianVarietyGalois.specMap2 (γ.1 : AlgNumbers →+* AlgNumbers)) P.schemeHom)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : AlgNumbers →+* AlgNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem UniformizationData.IsUniformizedBy.fix_target_keys (c : F.IsUniformizedBy X) {ψ} (h : ∀ σ, X.IntertwinesGalois σ ψ ψ) {x} (hx : X.map x = 0) {z : AlgNumbers}
    (hz : e z = ψ (4 • x)) (s : AbelianVarietyGalois.absoluteGaloisGroup K) (fix : ∀ P : AbelianVarietyGalois.GeometricPoint2 A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.exists_torsion_point_lift (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.action_map (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem inertiaFixes_of_torsion_fixed [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, IsFixedByLargePrimeInertia n z)
    (good : ∀ (w : AbelianVarietyGalois.FinitePlace6 K) (E : AbelianVarietyGalois.CoordinateRankEmbedding w), n < E.p → AbelianVarietyGalois.GoodReduction3 A w) {z : AlgNumbers}
    (h : ∀ s : AbelianVarietyGalois.absoluteGaloisGroup K, (∀ P : AbelianVarietyGalois.GeometricPoint2 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : IsFixedByLargePrimeInertia n z := by
  intro p _ ι γ lt fr
  let E : CoordinateRankEmbedding (ArithmeticAuxiliaries.embeddingPrime (ι.comp (algebraMap K AlgNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : AbelianVarietyGalois.absoluteGaloisGroup K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ placeDividesInt (ArithmeticAuxiliaries.embeddingPrime (ι.comp (algebraMap K AlgNumbers))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private importedCharts.comap2 importedCharts.has_chart_coordinates_comap_iff from P.Periods.P.PeriodEquivalenceAndProjectivePresentations in
open CategoryTheory in
theorem ThetaCertificate.PresentsVariety.of_isomorphic {m : ℕ} {C : ThetaCertificate g k m} {A' : AbelianVarietyGalois.AbelianVariety3 K} (h : C.PresentsVariety A')
    (i : Isomorphic2 A A') : C.PresentsVariety A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : AbelianVarietyGalois.GeometricPoint2 A, (φ P).schemeHom = P.schemeHom ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨importedCharts.comap2 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [importedCharts.has_chart_coordinates_comap_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (importedCharts.has_chart_coordinates_comap_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (importedCharts.has_chart_coordinates_comap_iff c f _ y).2 ?_⟩
    have : P.schemeHom = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end PeriodLatticeRealization
