/- Reading edition
Transports valuations, uniformizers and bad-prime bounds along field isomorphisms, builds
coordinate derivations from power-series expansions, and records basic algebraic facts
about chart witnesses, pullbacks and evaluations.
-/

import P.PureShimura.I.IntegralPowerSeriesResidueReduction
import P.PureShimura.R.ResidueInseparabilityAndDerivationBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open MvPowerSeries PureShimura2.MatrixGroup IsLocalRing Matrix
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem hasSpan_mono (h : HasSpanningSetOfCard K L N) (l : N ≤ N') : HasSpanningSetOfCard K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem hasSpan_map (h : HasSpanningSetOfCard K L N) : HasSpanningSetOfCard (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem comap_valuation_le_iff15 (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem badPrimesBound_transport {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : BadPrimesBound K L (w.comap e.toRingHom) p π t) :
    BadPrimesBound (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (comap_valuation_le_iff15 e _ _).1 (a y k ((AsympMonotone.T.valuation_comap_lt_one_iff2 w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (AsympMonotone.T.valuation_comap_lt_one_iff2 w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((AsympMonotone.T.valuation_comap_lt_one_iff2 w _ _).2 (by simpa using l))
theorem isUniformizer_transport {π : Ω} (h : isUniformizerFor K (w.comap e.toRingHom) π) : isUniformizerFor (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (AsympMonotone.T.valuation_comap_lt_one_iff2 w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (comap_valuation_le_iff15 e _ _).1 (h.2.2.2.1 y k ((AsympMonotone.T.valuation_comap_lt_one_iff2 w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem valuation_eq_one_of_mul2 {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (valuation_lt_one_of_ne_one x n) y).ne h, by_contra fun n => (small (valuation_lt_one_of_ne_one y n) x).ne (mul_comm a b ▸ h)⟩
theorem mem_of_mul_mem_of_valuation_eq_one2 {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (valuation_eq_one_iff6.1 x).1 b ▸ mul_mem (valuation_eq_one_iff6.1 x).2.2 h
def coordDerivation {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem coordDerivation_apply2 {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : coordDerivation Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : AuxiliaryBounds} {m m' : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[AlgNumbers] T.R} {P Q : IntermediateField ℚ ℂ → AlgNumbers → Prop} {f : T.R}
theorem boxInput_mono (h : EventuallyForUniformizers V P) (k : ∀ K π, P K π → Q K π) : EventuallyForUniformizers V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem boxInput_and (h : EventuallyForUniformizers V P) (k : EventuallyForUniformizers V Q) : EventuallyForUniformizers V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem valuation_prime_lt_one2 (G : TaggedIndex m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.exists_poly_derivation_extends.1
abbrev ex (Φ : T.R ≃ₐ[AlgNumbers] T.R) := T.ext Φ.toRingEquiv
theorem ext_iota2 (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := ext_iota _ f
theorem ext_algebraicNumber (a : AlgNumbers) : ex Φ (algToOmega T a) = algToOmega T a := (ext_iota2 _).trans (congrArg _ (Φ.commutes a))
theorem mem_pullback_iff : T.ι f ∈ scaledBoxBudget Φ w ↔ T.ι (Φ f) ∈ w := ext_iota2 (Φ := Φ) f ▸ Iff.rfl
theorem pullback_val_lt_one_iff : (scaledBoxBudget Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := ext_iota2 (Φ := Φ) f ▸ AsympMonotone.T.valuation_comap_lt_one_iff2 w _ _
theorem pullback_symm_pullback : scaledBoxBudget Φ.symm (scaledBoxBudget Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (ext_iota2 f)).trans ((ext_iota2 _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem map_adjoin_image (K) (u : Set T.R) : (HasCompatibleGaloisLift T K u).map (ex Φ).toRingHom = HasCompatibleGaloisLift T K (Φ '' u) := by
  rw [HasCompatibleGaloisLift, HasCompatibleGaloisLift, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => ext_iota2 f))
  rintro _ ⟨a, -, rfl⟩
  exact ext_algebraicNumber a
theorem iota_mem_closure {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ HasCompatibleGaloisLift T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem chartWitness_symm (h : encodedChartWitness s g Φ) : encodedChartWitness s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.stabilizer_proj_eq_of_cond_indep, smul_inv_smul, smul_inv_smul]
theorem chartWitness_refl : encodedChartWitness 1 (1 : T.G) .refl := fun x f => by simp
theorem fixed_of_mem_invariant (h : encodedChartWitness s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.fixedPoints m'.Γ) : T.ρ γ (Φ f) = Φ f := eq_of_agree_on_eigenvectors fun x => by
  rw [ev_rho, h, h, ← T.ev_smul_action (g * γ * g⁻¹), a _ k, T.stabilizer_proj_eq_of_cond_indep, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem conj_comap_mem_open (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem val_ev_lt_one_of_mem_ideal {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.toFamily2 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := AsympMonotone.T.exists_prime_of_valuation ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.ev_mem_of_coords_mem h a a.2
  have : m.toFamily2 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem ev_smul_coord2 (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.hOneLeZ2 i s x).trans (by rw [pow_one])
theorem exists_valuation_eq_one {x : T.X} (h : m.CoordinateFamily V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.mapSub.1.ne ((map_zero _).symm.trans (m.mapSub.2 _ hc)))
  rw [termModel.generatorMonomial, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (valuation_eq_one_of_mul2 (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem exists_unit_monomial_value (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (logHeight2 m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.ratIndicator
  exact ⟨c, hc, (chart2 G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.eq_one_of_unit (a := ⟨_, m.monomial_mem2 V c⟩) fun n => (val_ev_lt_one_of_mem_ideal h n).ne k)⟩
theorem counting_bound_on_lift_image (u : m.IsAdaptedValuation2 V w) {a : AlgNumbers} (h : V.valuation a.1 = 1) : w.valuation (algToOmega T a) = 1 :=
  (valuation_aeval_le_one ((u.constantLift a).2 (valuation_eq_one_iff6.1 h).2.1)).eq_of_not_lt (mt (u.valuation_const_lt_one_iff a).1 h.not_lt)

theorem map_zero11 : algToOmega T 0 = 0 := by simp only [algToOmega, map_zero]
theorem map_one7 : algToOmega T 1 = 1 := by simp only [algToOmega, map_one]
theorem product_theta_system (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) : w.valuation p < 1 := by simpa using (u.valuation_const_lt_one_iff p).2 (by simpa using valuation_prime_lt_one2 G)
theorem valuation_lt_one_iff_mem3 (ge : PrimeToPTorsionGeneration) (G : TaggedIndex m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : LayeredIndex m)
    (c : ∀ a (b : AlgNumbers), V.valuation b.1 < 1 → a.1 = algebraMap AlgNumbers T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (intCastMatrixHom m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.toFamily2 V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => residue_eq_zero_iff8 _
  have sp : m.toFamily2 V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (intCastMatrixHom m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (intCastMatrixHom m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem exists_scale_eventually_adapted_and_badPrimesBound_of_eq_one (ge : PrimeToPTorsionGeneration) (ja : existsUnitJacobianMinor) (le : uniformGeneralTypeBound) (can : T.IsCanonicalAction) (G : TaggedIndex m V p) (G' : TaggedIndex m' V p) (cp : m.MonomialRadical V) (l : finiteIndex m' m g ≤ p + 1)
    (b : encodedChartWitness s g Φ) {a : AlgNumbers} (ha : a.1 = s.1) (u : m'.IsAdaptedValuation2 V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (algToOmega T a * d ^ T.k) = 1 ∧ EventuallyForUniformizers V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.IsAdaptedValuation2 V (scaledBoxBudget Φ w) ∧ BadPrimesBound (HasCompatibleGaloisLift T K (.range m'.z))
        (HasCompatibleGaloisLift T K (.range m'.z ∪ traceOrthogonalCenter m Φ)) w p (algToOmega T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := exists_unit_monomial_value G' u
  obtain ⟨Θ, θ⟩ := exceptionRateNNReal T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.aLeM (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.constantLift c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (chart2 G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (chart2 G ψ hψ).1 c hc k
  have j : ∀ {m : T.termModel} (G : TaggedIndex m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, monomial_mem3 G c I⟩) = 1 →
      w.valuation (ψ ⟨_, jacobian_mem_coordAlgebra G I⟩) = 1 := fun {m} G ψ c I h e => (valuation_eq_one_of_mul2 (h (⟨_, m.monomial_mem2 V c⟩ * intCastMatrixHom m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can chartWitness_refl b rfl ha I' I (coordDerivation Θ θ.c0) (Matrix.ext fun i j => by
    simp [coordDerivation_apply2, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [map_one7, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[AlgNumbers] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have hEvalMem : ∀ i (a : m'.A V ⊤), coordDerivation Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact mem_of_mul_mem_of_valuation_eq_one2 (a := T.ι (logHeight2 m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [coordDerivation_apply2, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, boxInput_mono (le.2 T m' V p G' _ (conj_comap_mem_open (m' := m) g) (traceOrthogonalCenter m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_mem_invariant b q (m.z_mem_invariants i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := biquadratic_eval_difference_bounds T.Ω _ _ w _ p G.1 (hasSpan_mono d l) (q w u).1 (product_theta_system G' u) _ (coordDerivation Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [coordDerivation_apply2, θ.cs, coeff_C], iota_mem_closure (.inr ⟨I i, rfl⟩), h1 _, fun y hYLower y2 => by
      obtain ⟨a, b, hASpec, hBSpec2⟩ := (q w u).2 y hYLower y2
      have := hEvalMem i a
      rw [← hBSpec2, Derivation.leibniz] at this
      exact mem_of_mul_mem_of_valuation_eq_one2 (u.eq_one_of_unit hASpec) (by simpa using sub_mem this (mul_mem y2 (hEvalMem i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, hBSpec⟩, hPairSpec⟩ := H' e
  exact ⟨fun a => ⟨mem_pullback_iff.2 (hψ a), pullback_val_lt_one_iff.trans (valuation_lt_one_iff_mem3 ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.valuation_const_lt_one_iff c).2 l) hPairSpec a)⟩, r1, r2, I b, hBSpec⟩

theorem generatorInAdjoin (inducedMap : GoodReductionBound2) (binaryEncode : totalVGram) (ge : PrimeToPTorsionGeneration) (ja : existsUnitJacobianMinor) (le : uniformGeneralTypeBound) : correspondence_integrality_and_places := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := chartWitness_symm b
  have hExistsKPi : ∀ {P}, EventuallyForUniformizers V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (valuation_prime_lt_one2 G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have hValOneAux : ∀ {w}, m'.IsAdaptedValuation2 V w → ∀ (c : AlgNumbers) d, w.valuation (algToOmega T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (algToOmega T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := counting_bound_on_lift_image u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [algToOmega, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((binaryEncode T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (binaryEncode T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [map_zero11]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (inducedMap T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : algToOmega T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap AlgNumbers T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / algToOmega T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (eq_of_agree_on_eigenvectors fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, ev_smul_coord2, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := exists_scale_eventually_adapted_and_badPrimesBound_of_eq_one ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ coordWeight ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := hExistsKPi d2
    exact (hValOneAux u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := exists_scale_eventually_adapted_and_badPrimesBound_of_eq_one ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (valuation_aeval_le_one (u.int (int i))).eq_of_not_lt (by rw [pullback_val_lt_one_iff, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((hValOneAux u 1 d d1).symm.trans (by rw [map_one7, map_one]))
    refine ⟨(hExistsKPi d2).elim fun _ ⟨_, a⟩ => pullback_symm_pullback (Φ := Φ) (w := w) ▸ (a.2 d3).1, boxInput_mono d2 fun K π a => ?_⟩
    have := badPrimesBound_transport (ex Φ) (a.2 d3).2
    simp only [map_adjoin_image, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, ext_iota2, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := exists_valuation_eq_one h.1
  obtain ⟨N, hN⟩ := ((binaryEncode T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.mem_of_isIntegral (T.ev (s • g • x) : T.R →+* ℂ) V (m'.ev_mem_of_coords_mem h.2.1) (((binaryEncode T m' V p G').2.1
    (algebraMap AlgNumbers T.R (p : AlgNumbers)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine coordWeight ((map_pow _ _ N).trans_le (hN w u (valuation_lt_one_of_ne_one (u.int (int i)) fun e => H ⟨scaledBoxBudget Φ.symm w, ?_, i, ?_⟩)))
      · exact (pullback_symm_pullback (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (valuation_aeval_le_one (mem_pullback_iff.2 (u.int (int i)))).eq_of_not_lt (mt pullback_val_lt_one_iff.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (valuation_prime_lt_one2 G)

end PureShimura2.ModPFrobenius.P
