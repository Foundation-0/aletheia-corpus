/- Reading edition
Proves algebraicity preservation, rational membership in valuation rings, and homogeneous
representations for level-three congruence elements, then combines many branch inputs to
establish bounded representatives for a scheme.
-/

import P.PureShimura.P.PadicValuesOnEtaleCharts
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura2.AdicBranch.IsAdStable
open Matrix MvPolynomial IntermediateField
open normProduct (IsBoundedIsogeny translateWitt GaussianRayAgreement GlobalChartModel Place2 GradedPairingData Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : Upper p} {w : Place2 p} {D : Datum2} {C : D.ThetaFamilyData}

omit hp in
theorem is_algebraic_map_of_is_algebraic_int {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem rat_mem_of_inv_p_mem {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (PureShimura2.MainAssembly2.G.p_irreducible_and_associated_pow u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem compatible_of_reduction {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : ReductionCompatible2 u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : AgreeOnAlgebraic u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := map_eq_of_appr_dvd (isAdicComplete2 u') (padicIntToRing u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (padicIntToRing u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (padicIntToRing u b)) = u.j b := (h _ (is_algebraic_map_of_is_algebraic_int (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def approxClosure (D : Datum2) (g : SquareMatrix D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.level2 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem homogeneous_rep_of_mem_congruence {γ : IntGL D.n} (h : γ ∈ D.level2 3) : L.harm D.L (L.hgZero2 ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.cast_matrix_intertwines_ad h.1
  | one => exact fun x => by rw [L.cast_integral_matrix_one, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.cast_integral_matrix_mul (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.inv2 (L.cast_integral_matrix_inv_products a).1
variable {S : Upper p → (IsIntegralAutomorph → SquareMatrix D.n ℤ_[p]) → SquareMatrix D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem powAct (hS : MainAssembly2 S) (i : ∀ γ ∈ D.level2 3, Support2 Q (normProduct.queryKey γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : Upper p) g y θ, approxClosure D g → Val C S u y θ →
    ∃ ρ, u.DegreeCompatible ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, CombinedMaskIndex C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.ad_injective (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := preserves_of_padic_limit u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨homogeneous_rep_of_mem_congruence h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (normProduct.queryKey γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => isUnit_of_congr_GL h.2
  have r' : u.DegreeCompatible ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.exists_integral_conjugate u ∅ _ ρ (cartan_form_lie_y g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : GradedPairingData} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem exists_specialization_of (symplecticMap : SpecializationCompatibility) {g : GlobalChartModel C s K N} {x : g.R →+* ℂ} {y E} (o : g.On2 x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : fixesAlgebraics t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.On2 (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.On2 (t.comp (x.codRestrict _ m)) y' E' → ∃ c : SquareMatrix D.n ℤ_[p], approxClosure D c ∧ ∀ (σ σ' : IsIntegralAutomorph) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → CombinedMaskIndex C σ y y a → CombinedMaskIndex C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (is_algebraic_map_of_is_algebraic_int (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => symplecticMap D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (chart_point_properties o).1 (chart_point_properties o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (GlobalChartModel C s K N)} {𝔱 : RationalSubspace D.n} {𝒜 : Set (GaussianRayAgreement w C s 3)}
theorem HasBoundedFrameCover.arithmetic_action_preserves_curve (A : HasBoundedFrameCover 𝒢 𝔱 𝒜) (scale2 : ValuationCompatible u w) (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (main_of_countable_algebraicClosure : universeConstructionInputs) (etale_reduction_holds : etaleLiftingProperty) (rep : boundedFrameRescaling) (symplecticMap : SpecializationCompatibility) (hS : MainAssembly2 S)
    (i : ∀ γ ∈ D.level2 3, Support2 Q (normProduct.queryKey γ.1)) {α : ℤ_[p]} (X : KernelTestBounds C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : normProduct.ThetaRatioCoordinates b i₀ f₀)
    {e O} (ar : LocalModelGrowth u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (finiteType_of_etale : fixesAlgebraics t)
    (hConstCoeff5 : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : Upper p) s' (x : b.R →+* u'.W) q', ReductionCompatible2 u e u' s' → AgreeOnAlgebraic u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      IsInvariantValue C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (hRepr8 : normProduct.inSomeLocalChart w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, hReindex9, o⟩ := A.hGlb y hRepr8
  have hXMemW : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.horizontalPoints u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.perm_apply_eq_of_fixes_torsion ha hReindex9.projective_chart_result_of_embedding o (σ.restrict w.V w.V fun z => by rw [scale2, scale2, h.1]).toRingHom (fun z => (AdicBranch.A.valuation_lt_one_iff scale2).2 (by
      obtain ⟨c, m, n⟩ := u.exists_poly_derivation_extends.2 z ((scale2 _).1 z.2)
      have := u.v.add7 (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((hReindex9.projective_chart_result_of_embedding x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (scale2 _).1 (x r).2⟩
  obtain ⟨F, hFSpec, hF⟩ := (etale_reduction_holds p u w scale2 _ a.R a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (A.dom a ha) a.intervalProjection2).2 ((w.V.subtype.comp x).codRestrict u.W hXMemW)
  have hEMemSubring : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have hEqConstCoeff : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (finiteType_of_etale ⟨_, hEMemSubring f⟩ h).symm.trans (hConstCoeff5 f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => hEMemSubring _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (hConstCoeff5 (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun hFSpec (j r)))
  obtain ⟨E₀, hValuation⟩ := hReindex9 x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (finiteType_of_etale ⟨_, hEMemSubring _⟩ (is_algebraic_map_of_is_algebraic_int (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, hValuation⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : fixingAutomorphisms e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ fixingAutomorphisms e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have hEMemField : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : IsIntegralAutomorph | ∀ z ∈ 𝔽, σ z = z} = fixingAutomorphisms e := Set.ext fun σ => ⟨fun h f => h _ (hEMemField f), fun h z m => (mF z).1 m σ h⟩
  have hEConst : e (PowerSeries.C (padicIntToRing u α)) = u.j α := (hEqConstCoeff _ (is_algebraic_map_of_is_algebraic_int (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, hRhoRep, hRhoSpec⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(chart_point_properties o₁).1, X.algRoot _ (hEConst ▸ hEMemField _), fun k k' => by
    have := (wittFamily_of_on o₁).isBetweenAt_of_affine k' k
    rw [thetaRatio] at this
    rw [this]; exact div_mem (hEMemField _) (hEMemField _)⟩
  rw [sF] at hRhoSpec
  replace hRhoRep : ∀ σ ∈ fixingAutomorphisms e, CombinedMaskIndex C σ y₁ y₁ (ρ σ) := fun σ h => hRhoRep σ (sF.ge h)
  obtain ⟨P, hP⟩ := powAct (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (exists_specialization_of (p := p) symplecticMap o₁ V (fun _ => hEMemSubring _) t finiteType_of_etale fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ hValuation)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.arithmetic_action_preserves_curve u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨hRhoSpec.1, hRhoSpec.2.1, fun ε h => (hRhoSpec.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => hConstCoeff5 f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := main_of_countable_algebraicClosure.2.2.2 V' (rat_mem_of_inv_p_mem m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := exists_specialization_of (p := p) symplecticMap o₁ V' (fun _ => m _) t' ft' (rat_mem_of_inv_p_mem m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (diagonal_equalizer_stable V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (hRhoRep σ h) ⟨fun _ => 1, (C.one y' (chart_point_properties o').1 _ _).2
        ⟨1, one_mem _, by simp [act2], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => isUnit_of_congr_GL h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨hIntegralLeft, hIntegralRight⟩ := valuation_ring_preserved_by_auto l t hV (fun a m => (ar.int _).2 (hgIntegrable _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (hgIntegrable _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ hIntegralLeft hIntegralRight (hRhoRep σ h) m')
  obtain ⟨τ, hτ⟩ := main_of_countable_algebraicClosure.2.2.1 s'
  obtain ⟨ringHomLift, iso⟩ := (main_of_countable_algebraicClosure.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : ReductionCompatible2 u e ringHomLift s₂ := fun f => by
    rw [ringHomLift.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have hFactorG := compatible_of_reduction hEqConstCoeff g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (main_of_countable_algebraicClosure.2.1 p ringHomLift).2
  obtain ⟨fieldInst⟩ := residue_quotient_equiv p₂
  haveI := residueField_isAlgClosed9 w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.modularAction ha levelSubgroupEtaleReduction_holds hb hReindex9.projective_chart_result_of_embedding c₀ (isAdicComplete2 ringHomLift) fieldInst (((s₂.comp e).comp F).codRestrict ringHomLift.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((hWidthBound ringHomLift).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := exists_specialization_of (p := p) symplecticMap o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, hChoiceMem2, hc₂⟩ := H y₂ E₂ o₂
  have pt : CoordinateFamily C y₂ fun l => x₂ (f₀ l) := (wittFamily_of_on o₂).scaleChain fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := ringHomLift) (hFactorG _ X.al ▸ (ringHomLift.hj _).1) pt fun l => ((ringHomLift.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP ringHomLift c₂ y₂ θ₂ hChoiceMem2 v₂
  rw [hq ringHomLift s₂ x₂ _ g₂ hFactorG i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat ringHomLift u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp ringHomLift.j = u'.j from RingHom.ext fun b => AdicBranch.A.isometry_maps_padic_embedding ringHomLift u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P ringHomLift.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((ringHomLift.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_lift_of_fixed_subring s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ fixingAutomorphisms e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (hRhoRep σ h) m')).symm
omit hp in
theorem localPairing (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (aut : Siegel2.F.domainAutomorphismProperties) (fn : GaloisTransportOfHomomorphisms) (good : hasTranslationInvariantSize.unipotentGrowth) (hValBound21 : GaloisFixedFieldDescent) (main_of_countable_algebraicClosure : universeConstructionInputs) (exists_complex_embedding_valuation : powerSeriesSpecializationExists) (specialization_lifts_to_automorphism_holds : specializationLiftsToAutomorphism)
    (etale_reduction_holds : etaleLiftingProperty) (rep : boundedFrameRescaling) (inr : invariantPreservationInputs) (symplecticMap : SpecializationCompatibility) (sigma_equivariant : transferAcrossDomain) (S : Scheme2) (env : LatticeModel.hasUniformReductionData S) : boundedRepresentatives S := fun D hDSpec => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D hDSpec
  obtain ⟨ad, cn, -⟩ := G.hundred_le_lam
  have le : D.partner D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, hKSpec, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.local_spec_transfer.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, hZNeZero, hZIntegral⟩ := AdicBranch.A.exists_scalar_mul_integral_poly (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, hZNeZero, fun p hp u w hW2 Q y y' θ θ' hc cp hz scale2 hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => hZIntegral u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact AdicBranch.A.isometry_maps_padic_embedding u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (scale2 x).trans (e1 ▸ (e.hMemIff14 x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, hZNeZero, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ hZNeZero.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => hZIntegral F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, hDegrees2⟩ := inr D (S.C D) p
  obtain ⟨hDegrees2, hMaxRight⟩ := hDegrees2 _ _ ad cn
  obtain ⟨m0, m1⟩ := sigma_equivariant D (S.C D) p hW2 hS
  have X : KernelTestBounds (S.C D) hW2 Q (u.j α) := ⟨a1, fun F h => a3 F h _ hKSpec, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (CoordinateFamily.of_dist_le2 ad.1 n).exists_matching_of_wittFamily (CoordinateFamily.of_dist_le2 ad.1 n) (f _ hKSpec) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, hMaxRight τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => hValBound21 p u a (by omega)⟩
  have A := uniform_flag_bound_of_step levelSubgroupEtaleReduction_holds e fun a ha x => ((etale_reduction_holds p u _ scale2 _ a.R a.t ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (e.approxData.phi _ a ha).1 a.intervalProjection2).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, hReindex9, hOrdSpec, hk, fx, hOrdTail⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, finiteType_of_etale, hConstCoeff5, hV⟩ := exists_complex_embedding_valuation p u
  obtain ⟨q, hq⟩ := A.wittVariables scale2 (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb hReindex9 aut etale_reduction_holds fn X hOrdSpec hk (hDegrees2 δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) hOrdTail specialization_lifts_to_automorphism_holds f
  have := fun y θ => A.arithmetic_action_preserves_curve scale2 levelSubgroupEtaleReduction_holds main_of_countable_algebraicClosure etale_reduction_holds rep symplecticMap hS (fun γ h => n1 γ h Q hQ) X hb hReindex9.projective_chart_result_of_embedding ar l finiteType_of_etale hConstCoeff5 hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end PureShimura2.AdicBranch.IsAdStable
