/- Reading edition
Derives a strict p-adic norm bound from a polynomial relation and shows that homogeneous
polynomial evaluation preserves lattice sections with the corresponding change of level.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality
import P.Periods.L.LatticeSectionVanishingAndHeightCounts
import P.AdditionalResults.N.NineteenModuleImportBundle

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField MvPolynomial Transcendence.K Torsion5

variable {K : ComplexSubfield} {B : AbelianVariety3 K} {ι F : Type} [Field F] {c : importedCharts B.X ι} {R : Subring F}

theorem importedCharts.IsChartCoordinates.conjProportional_smul_iff {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.IsChartCoordinates P x) : c.IsChartCoordinates P y ↔ ∃ a : Fˣ, y = a • x :=
  ProjectiveCoordCover.FieldInequalityAt.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem importedCharts.IsChartCoordinates.exists_factor_of_surjective {e : AlgNumbers →+* ℂ} {P : CoordinateFamily B (e.comp (algebraMap K AlgNumbers))} {x : ι → ℂ} {y : ι → AlgNumbers}
    (h : c.IsChartCoordinates P.schemeHom x) (hy : ∀ i, e (y i) = x i) : ∃ Q : GeometricPoint2 B, c.IsChartCoordinates Q.schemeHom y := by
  obtain rfl := funext hy
  exact (ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K AlgNumbers) e (P := P.hom) h).imp
    fun _ => And.left

theorem mem_valuationSubring_iff_norm_le_one [NumberField K] {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (z : K) : z ∈ valuationSubringOfPlace w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = AbelianVarietyArithmetic.ArithmeticAuxiliaries.embeddingPrime (E.e.comp (algebraMap K AlgNumbers)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ valuationSubringOfPlace ·) this).to_iff.trans (AbelianVarietyArithmetic.ArithmeticAuxiliaries.valuation_le_one_iff_norm_le_one _)

private theorem norm_eval_lt_one_of_pow_relation {p : ℕ} [Fact p.Prime] {ε : AlgNumbers →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K AlgNumbers z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → AlgNumbers}
    (int : ∀ i, y i ∈ padicValuationSubring ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K AlgNumbers).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K AlgNumbers π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (mem_padicValuationSubring_iff.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (mem_padicValuationSubring_iff.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem generates_smul_one_iff {x : ι → F} {a : Fˣ} : IsContentGenerator R (a • x) 1 ↔ IsContentGenerator R x (a⁻¹ : Fˣ) := by
  simp [IsContentGenerator, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem isSection_of_isLatticeSection {q : ℕ} {F : V (Fin g) → ℂ} (h : IsLatticeSection X.Ω X.lattice q F) :
    IsWeightedAutomorphic (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : RatCharSpace (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ intLattice (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • localShiftPoint l = withTensor (2 • k • m) := by
    ext <;> simp [withTensor, localShiftPoint, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem lattice_section_eval_homogeneous {q : ℕ} (h : ∀ l, IsLatticeSection X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : IsLatticeSection X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(IsWeightedAutomorphic.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => isSection_of_isLatticeSection (h l)) fun d hd => ?_).holomorphic,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (withTensor l) a) • (ψ · (a + withTensor l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_smul_of_isHomogeneous hQ, translateWitt, ← zpow_natCast, ← ex_int_mul]
    push_cast
    rw [mul_assoc]

private theorem lattice_section_eval2_and_smul {q n : ℕ} (h : ∀ i, IsLatticeSection X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : IsLatticeSection X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, IsLatticeSection X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := lattice_section_eval_homogeneous h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (latticeSectionSpace X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem conjugate_eval2_of_fixed_coeffs {σ : Γ} (h : ∀ i, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    ConjugateOnRationalClasses σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.conjugate_mul hp (h i)

end

theorem assemble_reduction_away_from_prime {r : ℕ} (hr : r.Prime) (scheme : ModelFromLocalLaw) (regular : LocalLawFromComplexCase)
    (iso : ModelInvariantUnderIso) (hInterpolate : ThetaIntegralityTransfer r) (retract : ExistsIntegralThetaEmbedding r) (basis : ThetaDivisibilityCriterion)
    (bounded : ExistsIntegralThetaScale r) (model : ThetaProjectiveModelExists) : GoodReductionGivesModel (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, hGood, model⟩ := model K A e
  replace hGood := hGood w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, hRetract, bal⟩ := retract K e _ k X E.p E.e nd hGood cont
  obtain ⟨hUpper, -, -, low⟩ := bounded K e _ k X E.p E.e nd hGood cont
  obtain ⟨π, hπ⟩ : ∃ π : (valuationSubringOfPlace w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (valuationSubringOfPlace w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) hRetract.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ hGood cont
    ⟨hUpper, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : LayeredIndex (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - hpq2 b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, hModel, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.hSpan35 F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := hInterpolate _ _ k _ X W N Q' Q q n κ _ R m ψ hRetract bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy hGen19 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx hGen19 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (hModel P) (hModel P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).conjProportional_smul_iff.1 hx) ((co a').conjProportional_smul_iff.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (generates_smul_one_iff.1 hGen19)).1 a' _ (generates_smul_one_iff.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).conjProportional_smul_iff.2 ⟨_, rfl⟩, generates_smul_one_iff.2 h⟩
  obtain ⟨a, rfl⟩ := hModel P
  obtain ⟨μ, rfl⟩ := (co a).conjProportional_smul_iff.1 hx
  let f := (e.comp (algebraMap K AlgNumbers)).comp (valuationSubringOfPlace w).toSubring.subtype
  have form := lattice_section_eval2_and_smul b.form f hΦ
  have low : X.HasIntegralTorsionValues r ((padicValuationSubring E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (withTensor t)).exists_factor_of_surjective hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : AbelianVarietyGalois.Invariant2 (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (withTensor t)) Φ = e (eval₂ ((algebraMap K AlgNumbers).comp (valuationSubringOfPlace w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (withTensor t)) from funext hy, ← RingHom.comp_assoc]
    have lt := norm_eval_lt_one_of_pow_relation (O := (valuationSubringOfPlace w).toSubring) (mem_valuationSubring_iff_norm_le_one E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => conjugate_eval2_of_fixed_coeffs (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (generates_smul_one_iff.1 hGen19)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, eval2_homogeneous_smul _ hΦ]

end PeriodLatticeRealization
