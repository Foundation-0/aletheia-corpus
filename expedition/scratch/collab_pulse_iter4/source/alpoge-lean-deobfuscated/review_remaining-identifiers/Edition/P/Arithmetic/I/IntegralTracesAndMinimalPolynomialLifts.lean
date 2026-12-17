/- Reading edition
Under the stated structural hypotheses, places traces in generated rings and lifts minimal
polynomials of integral elements to monic bivariate polynomials with valuation-integral
coefficients.
-/

import P.Arithmetic.C.ChartMembershipByTracePairings
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace ArithmeticCore.Pipeline.DiscriminantBasis
open coordinateData.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

omit [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] in
theorem top_toSubring_eq_top : (⊤ : ValuationSubring K).toSubring = ⊤ := by
  ext x
  simp

theorem trace_mem_gen_of_integral (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {y : L} (hy : y ∈ hScaleBound10 W.toSubring f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen W.toSubring {f} := by
  have hc := h.closure K L W hW f hf
  obtain ⟨p, hp, hpW⟩ := hc.2.2.2.2.2.1 y hy
  have hp' : ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) = aeval f p := hp
  rw [hp']
  exact aeval_mem_gen_of_coeff_mem (Set.mem_singleton f) hpW

theorem trace_mem_gen_top_of_integral (h : HypImportedCharts) {f : L} (hf : Transcendental K f) {y : L}
    (hy : y ∈ hScaleBound10 (⊤ : Subring K) f) :
    ((Algebra.trace K⟮f⟯ L y : K⟮f⟯) : L) ∈ gen (⊤ : Subring K) {f} := by
  rw [← top_toSubring_eq_top] at hy ⊢
  exact trace_mem_gen_of_integral h ⊤ (fun _ => trivial) hf hy

theorem exists_polynomial_of_integral (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (c : K⟮f⟯) (hc : (c : L) ∈ hScaleBound10 W.toSubring f) :
    ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ aeval f p = (c : L) := by
  have := finite_dimensional_of_transcendental hf
  obtain ⟨p, hp, hpW⟩ := (h.closure K L W hW f hf).2.2.2.2.2.1 _ hc
  have hp' : ((Algebra.trace K⟮f⟯ L (algebraMap K⟮f⟯ L c) : K⟮f⟯) : L) = aeval f p := hp
  rw [Algebra.trace_algebraMap] at hp'
  have hn : (finrank K⟮f⟯ L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hi : (finrank K⟮f⟯ L : K)⁻¹ ∈ W := by simpa using hW ((finrank K⟮f⟯ L : ℚ)⁻¹)
  refine ⟨Polynomial.C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact W.mul_mem _ _ hi (hpW j)
  · have e : ((finrank K⟮f⟯ L • c : K⟮f⟯) : L) = algebraMap K L (finrank K⟮f⟯ L : K) * (c : L) := by
      rw [map_natCast, ← nsmul_eq_mul]
      exact map_nsmul (algebraMap K⟮f⟯ L) _ c
    rw [map_mul, aeval_C, ← hp', e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem minpoly_coeff_mem_integral_closure (R : Subring K) {f : L} (hf : Transcendental K f) {z : L} (hz : z ∈ hScaleBound10 R f) (i : ℕ) :
    (((minpoly K⟮f⟯ z).coeff i : K⟮f⟯) : L) ∈ hScaleBound10 R f := by
  have := finite_dimensional_of_transcendental hf
  obtain ⟨p, hp, hpz⟩ := mem_integralClosureOfGenerator_iff.1 hz
  have hle : gen R {f} ≤ K⟮f⟯.toSubring :=
    gen_le_iff.2 ⟨fun a _ => K⟮f⟯.algebraMap_mem a, fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K f⟩
  let ι : gen R {f} →+* K⟮f⟯ := (gen R {f}).subtype.codRestrict K⟮f⟯ fun x => hle x.2
  have hι : (algebraMap K⟮f⟯ L).comp ι = algebraMap (gen R {f}) L := RingHom.ext fun _ => rfl
  have h1 : minpoly K⟮f⟯ z ∣ p.map ι := minpoly.dvd _ _ (by rw [aeval_def, eval₂_map, hι]; exact hpz)
  have h2 := Polynomial.map_dvd (algebraMap K⟮f⟯ L) h1
  rw [Polynomial.map_map, hι] at h2
  have h3 := isIntegral_coeff_of_dvd p _ hp
    ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map (algebraMap K⟮f⟯ L)) h2 i
  rw [coeff_map] at h3
  exact mem_integralClosureOfGenerator_iff.2 h3

theorem exists_monic_minpoly_lift (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ hScaleBound10 W.toSubring f) :
    ∃ G : K[X][Y], G.Monic ∧ (∀ i j, (G.coeff i).coeff j ∈ W) ∧
      G.map (aeval f).toRingHom = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  have := finite_dimensional_of_transcendental hf
  have key := fun i => exists_polynomial_of_integral h W hW hf _ (minpoly_coeff_mem_integral_closure W.toSubring hf hz i)
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮f⟯) z)).map (algebraMap K⟮f⟯ L)
  have hl : (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) ∈ lifts (aeval f : K[X] →ₐ[K] L).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨p, -, hp⟩ := key i
    exact ⟨p, by rw [coeff_map]; exact hp⟩
  obtain ⟨G, hG, -, hGMonic⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨G, hGMonic, fun i j => ?_, hG⟩
  obtain ⟨p, hpW, hp⟩ := key i
  have e : aeval f (G.coeff i) = aeval f p := by
    have := congrArg (fun g => Polynomial.coeff g i) hG
    simp only [coeff_map] at this
    rw [hp]
    exact this
  rw [transcendental_iff_injective.1 hf e]
  exact hpW j

theorem marked_valuation_le_one_and_ev_mem (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q) (hν : ν.HasSimpleMarkedFibersAndDivisor) (j : Fin m) :
    (Q j).1 f ≤ 1 ∧ (Q j).ev f ∈ W := by
  have hB := h.basic K L W hW
  obtain ⟨a, ha, ho⟩ := hν.1 (ν.points9 j) (.inr ⟨j, rfl⟩)
  have haMem : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
  obtain ⟨hab, hb⟩ := hB.2.2.2.1 (ν.points9 j)
  obtain ⟨hQMem, hQ⟩ := hB.2.2.2.2 (Q j)
  have hfMem : f ∈ (ν.points9 j).1.V := (ν.memCover j).1
  have h1 : f - algebraMap K L a ∈ (ν.points9 j).ring :=
    (hb _).2.1.2 ⟨sub_mem hfMem (((ν.points9 j).1.above a).2 haMem), (Place2.order_nonneg_iff_valuation_le_one2 _ _).1 (by rw [ho]; norm_num)⟩
  have h2 : f ∈ (ν.points9 j).ring := by simpa using add_mem h1 ((hab a).2 haMem)
  have hfc : f ∈ hScaleBound10 W.toSubring f :=
    mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨f, mem_gen_of_mem (Set.mem_singleton f)⟩ : gen W.toSubring {f})))
  have h3 : f ∈ (ν.points9 j).localizedCoordinateSubring f :=
    Subring.subset_closure ⟨f, by simp, h2, 1, one_mem _, map_one _, by rwa [one_mul]⟩
  rw [ν.centre j] at h3
  exact (hQ f).2.1.1 ((h.valuationBounds K L W hW f ν.tr _ hQMem).2.2.1 h3)

end ArithmeticCore.Pipeline.DiscriminantBasis
