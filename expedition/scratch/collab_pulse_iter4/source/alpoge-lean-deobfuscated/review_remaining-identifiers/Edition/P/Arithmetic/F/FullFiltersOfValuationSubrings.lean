/- Reading edition
Constructs a full filter of valuation subrings for algebraic extensions and establishes
eventual coefficient containment and comparison properties for transcendental generators.
-/

import P.Arithmetic.B.BivariateRelationsOverSimpleExtensions
import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline.GenericSequence
open coordinateData.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {K : Type} [Field K]

def denominatorFilter (A : Subring K) : Filter (ValuationSubring K) where
  sets := {S | ∃ σ ∈ A, σ ≠ 0 ∧ ∀ W : ValuationSubring K, A ≤ W.toSubring → (∀ q : ℚ, (q : K) ∈ W) → σ⁻¹ ∈ W → W ∈ S}
  univ_sets := ⟨1, one_mem _, one_ne_zero, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨σ, h, h0, H⟩ e => ⟨σ, h, h0, fun W a b c => e (H W a b c)⟩
  inter_sets := fun ⟨σ, h, h0, H⟩ ⟨σ', h', hSigmaNe, H'⟩ => ⟨σ * σ', mul_mem h h', mul_ne_zero h0 hSigmaNe, fun W a b c =>
    ⟨H W a b (by convert mul_mem (show σ' ∈ W from a h') c using 1; field_simp),
      H' W a b (by convert mul_mem (show σ ∈ W from a h) c using 1; field_simp)⟩⟩

structure IsRationalFilter (𝓕 : Filter (ValuationSubring K)) : Prop where
  mem : ∀ a, ∀ᶠ W in 𝓕, a ∈ W
  rat : ∀ᶠ W in 𝓕, ∀ q : ℚ, (q : K) ∈ W

theorem full_of_is_algebraic (A : Subring K) [Algebra.IsAlgebraic A K] : IsRationalFilter (denominatorFilter A) := by
  refine ⟨fun a => ?_, 1, one_mem _, one_ne_zero, fun _ _ h _ => h⟩
  obtain ⟨p, h0, h⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) a
  have i : Function.Injective (algebraMap A K) := Subtype.val_injective
  refine ⟨p.leadingCoeff, Subtype.property _, by simpa using h0, fun W hA _ hσ => ?_⟩
  refine mem_of_root W ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [eval_map_algebraMap, h])
  · rw [coeff_map]; exact hA (Subtype.property _)
  · rwa [leadingCoeff_map_of_injective i]

variable {𝓕 : Filter (ValuationSubring K)} (F : IsRationalFilter 𝓕)
include F

theorem IsRationalFilter.coeff (p : K[X]) : ∀ᶠ W in 𝓕, ∀ i, p.coeff i ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.mem (p.coeff i)] with W h i
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e)

theorem IsRationalFilter.coeff_coeff (p : K[X][Y]) : ∀ᶠ W in 𝓕, ∀ i j, (p.coeff i).coeff j ∈ W := by
  filter_upwards [(eventually_all_finset p.support).2 fun i _ => F.coeff (p.coeff i)] with W h i j
  by_cases e : p.coeff i = 0
  · rw [e]; exact zero_mem _
  · exact h i (Polynomial.mem_support_iff.2 e) j

theorem IsRationalFilter.wittForm {n : ℕ} (ρ : Fin n → K) (j : Fin n) : ∀ᶠ W in 𝓕, wittForm ρ j ≤ W.toSubring := by
  filter_upwards [F.rat, eventually_all.2 fun i => F.mem (ρ i / ρ j)] with W h h'
  refine Subring.closure_le.2 ?_
  rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
  exacts [h q, h' i]

variable {L : Type} [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L] (h : HypSpecialization) {f x : L}
include h

theorem IsRationalFilter.comp (hf : Transcendental K f) (z : L) : ∀ᶠ W in 𝓕, ∀ V ∈ residualTranscendenceLocus W f, z ∈ V.V := by
  obtain ⟨H, h0, r⟩ := exists_nonzero_bivariate_relation2 hf z
  have i : Function.Injective (aeval f : K[X] →ₐ[K] L).toRingHom := transcendental_iff_injective.1 hf
  have hLeadNe : H.leadingCoeff ≠ 0 := by simpa using h0
  filter_upwards [F.rat, F.coeff_coeff H, F.mem H.leadingCoeff.leadingCoeff⁻¹] with W hq hc hl V hV
  obtain ⟨-, v, -, g⟩ := (h.basic K L W hq).2.2.1 V
  have g := (g f hV).2
  refine mem_of_root V.V ((Polynomial.map_ne_zero_iff i).2 h0) (fun n => ?_) ?_ (by rw [← aevalAeval_eq_eval_map2, r])
  · rw [coeff_map]; exact (g _).2 (hc n)
  rw [leadingCoeff_map_of_injective i]
  change (aeval f H.leadingCoeff)⁻¹ ∈ V.V
  obtain ⟨a, e⟩ := v (aeval f H.leadingCoeff)
  have : aeval f (C a⁻¹ * H.leadingCoeff) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, map_mul, e, aeval_C, map_inv₀, map_inv₀]
    exact inv_mul_le_one_of_le₀ le_rfl zero_le
  have := mul_mem ((g _).1 this H.leadingCoeff.natDegree) hl
  rw [coeff_C_mul, coeff_natDegree, mul_inv_cancel_right₀ (by simpa using hLeadNe), ← V.above a⁻¹,
    ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← e, ← map_inv₀, V.V.valuation_le_one_iff] at this
  exact this

theorem IsRationalFilter.eventually_extension_set_subset (hf : Transcendental K f) (hx : Transcendental K x) : ∀ᶠ W in 𝓕, residualTranscendenceLocus W f ⊆ residualTranscendenceLocus W x := by
  have := finite_dimensional_over_parameter hf
  obtain ⟨d, hd⟩ := exists_derivation_apply_eq_one2 hf
  have d0 : d ≠ 0 := fun e => by simp [e] at hd
  filter_upwards [F.rat, F.comp h hf x, F.comp h hf (d x)⁻¹] with W hq h1 h2 V hV
  obtain ⟨c, -, b, -⟩ := h.basic K L W hq
  obtain ⟨_, -, b, -⟩ := b V
  obtain ⟨-, -, δ, -, e⟩ := h.derive K L W hq d d0 V f hV
  obtain ⟨m, e⟩ := e x (h1 V hV)
  rw [hd, div_one] at m e
  refine (b x).2 (transcendental_iff_not_constant.2 fun ⟨a, ha⟩ => ?_)
  have := V.residue_mul2 m (h2 V hV)
  rw [mul_inv_cancel₀ (derivation_ne_zero_of_transcendental3 d0 hx), V.reduce_one4, e, ← ha, δ.map_algebraMap, zero_mul] at this
  exact one_ne_zero this

theorem IsRationalFilter.compare_of_coordinate_dependence (hf : Transcendental K f) (Q : Place2 K L) (hx : Q.1 x ≤ 1) : ∀ᶠ W in 𝓕, x ∈ localizedCoordinateSubring W f (compositeValuationSubring W Q) := by
  obtain ⟨φ, m, tr, hφ⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), Transcendental K φ ∧ Q.1 φ ≤ 1 := by
    rcases le_total (Q.1 f) 1 with e | e
    · exact ⟨f, by simp, hf, e⟩
    · exact ⟨f⁻¹, by simp, transcendental_inv2 hf, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ e⟩
  obtain ⟨w, hw, H⟩ := exists_integral_multiplier tr Q hφ hx
  filter_upwards [F.rat, F.comp h tr w, F.comp h tr (w * x), F.mem (Q.ev φ), F.mem (Q.ev w), F.mem (Q.ev w⁻¹)]
    with W hq h1 h2 h3 h4 h5
  obtain ⟨-, -, -, c1, c2, -⟩ := h.closure K L W hq φ tr
  have s := fun z => (((h.basic K L W hq).2.2.2.2 Q).2 z).2.1
  refine Subring.subset_closure ⟨φ, m, (s φ).2 ⟨hφ, h3⟩, w, (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).1, h1⟩, ?_,
    (c2 _).2 ⟨(c1 _).2 fun P e => (H P e).2, h2⟩⟩
  have hwNe : w ≠ 0 := fun e => by simp [e] at hw
  have a := ((compositeValuationSubring W Q).valuation_le_one_iff _).2 ((s w⁻¹).2 ⟨by simp [hw], h5⟩)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hwNe)] at a
  exact (((compositeValuationSubring W Q).valuation_le_one_iff _).2 ((s w).2 ⟨hw.le, h4⟩)).antisymm a

end ArithmeticCore.Pipeline.GenericSequence
