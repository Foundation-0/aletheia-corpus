/- Reading edition
Characterizes uniform residues below a given depth through local charts on which a
homogeneous polynomial evaluates to a unit, then combines chart inputs to derive the
inertia finiteness statement.
-/

import P.PureShimura.C.ChartAlgebraAmalgamation
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ChartAmalgamation
open NumberField PureShimura2.normProduct CompatibleTransport
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {l N p : ℕ} {H : Transfer4.WeightedLieData s.N l} {v : Place2 p} {y : Vec2 D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem uniform_residues_iff_exists_chart_unit {h} : UniformResiduesBelowDepth v C h y ↔ ∃ i, ∃ c : LocalAlgebraicChart v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem chart_self_eq_one (c : LocalAlgebraicChart v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.FieldOfDefinition H N)
include A
theorem consistentBlockSum_eval (k : ∀ a, (κ a : ℂ) = (a : K)) (c : LocalAlgebraicChart v C i y) (G) :
    W.consistentBlockSum y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.consistentBlockSum_kappa c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.hasValue_ratio_theta c.1 c.2.1 l)
theorem exists_unit_mul_eq_eval_homogeneous (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.S_le_iff (S := awaySubring _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => le_awaySubring _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => le_awaySubring _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := exists_homogeneous_eval_eq W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.exists_ev_ne_zero j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.S_le_iff (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.generator_mem_baseChart j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.GoodPrimeData N v)
include P
theorem commutant_bound_of_pow_sub (etale_coordinate_ring_properties : EtaleCoordinateProperties) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (slotDegree : chartDataProperties) (sat : ChartAdmissibilityStatement) {r m₀ c} (de : ResidueProductClosure v C r m₀ c ⊤) : ∀ a ∈ W.chartAlgebraFamily v 3, ∀ i f, ThetaRatioCoordinates a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, UniformResiduesBelowDepth v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ hyu
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (hFourK hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ hyu.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.inducedMap.2.2
  obtain ⟨b, hScaledLe, hTagCapacity⟩ := (cast_val_of_dvd _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => intervalProjection2 A etale_coordinate_ring_properties δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (slotDegree _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.inducedMap _ (mt mem_span_singleton.2 hScaledLe)
  replace t : W.CoordinateFamily y₁ (flattenMatrix v (x.comp δ.φ)) := t.upper_companion δ.hModLoc.le
  obtain ⟨d, G, w, hWidthBound, hTwoMulDist, ternaryWeights⟩ := exists_unit_mul_eq_eval_homogeneous A b
  have hEvalCast : ∀ a, (((x.comp δ.φ).comp (hK6 A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).model_hom_ext_of_projection (A.consistentBlockSum_kappa t.mem_hom_iff_intertwines a)
  generalize (x.comp δ.φ).comp (hK6 A _) = κ at hEvalCast
  have hEvalWB : ∀ y (ε : W.S δ.j →+* v.V) (t : W.CoordinateFamily y (flattenMatrix v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.selectCoordinateBlock t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).model_hom_ext_of_projection (ternaryWeights ▸ consistentBlockSum_eval A hEvalCast (A.selectCoordinateBlock t) _))
  obtain ⟨i₀, c₀, u₀⟩ := uniform_residues_iff_exists_chart_unit.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (hTwoMulDist.map κ))
    ⟨y₀, ⟨c₀.1, L.mem_realSpan_top⟩, uniform_residues_iff_exists_chart_unit.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, chart_self_eq_one c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.mem_hom_iff_intertwines, L.mem_realSpan_top⟩, uniform_residues_iff_exists_chart_unit.2 ⟨_, A.selectCoordinateBlock t, by
      rw [map_mul, map_pow, eval_X, chart_self_eq_one (A.selectCoordinateBlock t), one_pow, one_mul, eval_map, ← hEvalWB _ _ t, map_mul]
      exact (hWidthBound.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := uniform_residues_iff_exists_chart_unit.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, hLeMul3⟩ := u'
  have hInvMem : ∀ a (z : v.V), IsUnit z → W.consistentBlockSum (translateWitt α c) a z → a⁻¹ ∈ W.pullbackSubring2 (translateWitt α c) v.V.toSubring := fun a z u e => (mem_preimageSubring_iff c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.inv2 e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := exists_evalHom_to_valuation v fun _ m => (mem_preimageSubring_iff c₂.1).1 (A.pullSubring_le_of_inverses absoluteHeight_self ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (mem_preimageSubring_iff c₂.1).2 ⟨_, (κ a).2, (hEvalCast a).symm ▸ A.consistentBlockSum_kappa c₂.1 a⟩) (hInvMem _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.S_le_iff.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (hasValue_natCast c₂.1 N))
    (fun l => (mem_preimageSubring_iff c₂.1).2 ⟨_, c₂.2.2.1 l, A.hasValue_ratio_theta c₂.1 c₂.2.1 l⟩)
    (hInvMem _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ hLeMul3)) (consistentBlockSum_eval A hEvalCast c₂ _)) (A.pullSubring_one.ge m))
  have c₃ := A.selectCoordinateBlock t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have hUnit := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (chart_self_eq_one c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [hEvalWB _ ε t', funext sc, hFourK hTwoMulDist]; exact (hUnit.pow d).mul hLeMul3
  obtain ⟨z, e, -⟩ := hTagCapacity _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((hUnit.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (hAtZero3 A _) _ _ fun l => (Subtype.ext ((t' _).model_hom_ext_of_projection
    (A.hasValue_ratio_theta c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem inertia_of_inputs (etale_coordinate_ring_properties : EtaleCoordinateProperties) (torsion_bound_of_projection_inputs : UniversalLiftExists) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (slotDegree : chartDataProperties) (sat : ChartAdmissibilityStatement) : InertiaFiniteness := fun D C s K W _ H N A p _ v P T o m e r m₀ c hcSpec pathValue de isSet_image =>
  ⟨commutant_bound_of_pow_sub A P etale_coordinate_ring_properties cast_val_of_dvd slotDegree sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on hTau
  obtain ⟨τ', t1, t2⟩ := hcSpec y τ hTau.2.2.1
  have t : W.CoordinateFamily (o.pr y) (flattenMatrix v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.upper_companion δ.hModLoc.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have hThetaMul : ∀ l, θ (hAtZero3 A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.selectCoordinateBlock t).2.1).2 1 l (inclusion t.le (hAtZero3 A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have hTauMemRange : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, isSet_image y I τ hTau l d⟩, rfl⟩
  obtain ⟨⟨rho, χ, m1, hRhoInvMulRho⟩, -, hOffdiagPart, -⟩ := hTau
  obtain ⟨l₀, hl0Mem⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.mapSub.1.ne' ((m.mapSub.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := pathValue l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, rho i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [MatrixGroup.AuxiliaryBounds.termModel.generatorMonomial, Finsupp.prod] using hRhoInvMulRho)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 hl0Mem)).1 (IsUnit.prod_iff.1 u _ hl0Mem)
  rw [show (⟨_, rho (e l₀)⟩ : v.V) = x (ι (δ.φ (hAtZero3 A _ l₀))) * ⟨_, rho _⟩ from Subtype.ext ((hOffdiagPart _).symm.trans
    ((congrArg constantCoeff (hThetaMul l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (hOffdiagPart _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have hKappaMem : ∀ a, W.κ a ∈ Y := fun a => ⟨hK6 A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (const_of_isIntegral_powerSeries (isIntegral_map_tower (θ.comp (hK6 A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have hfMem : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨hAtZero3 A _ l, mem_range_of_mul_unit_const Subtype.val_injective (hTauMemRange _) w
    ((hOffdiagPart _).symm ▸ congrArg Subtype.val hw) ((hThetaMul l).symm ▸ hTauMemRange _), rfl⟩
  have hInvClosed : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, mem_range_of_mul_unit_const Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, hLeMul3⟩ := (A.S_le_iff (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := exists_lift_of_range_subset4 μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.S_le_iff.2 ⟨⟨hKappaMem, hfMem⟩, hInvClosed _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      hInvClosed _ (eval_mem_of_coeffs_mem hKappaMem hfMem _) (A.gen _).2.1 hLeMul3⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := etale_lift_powerSeries (intervalProjection2 A etale_coordinate_ring_properties δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up torsion_bound_of_projection_inputs h Θ (by rw [fiberTranslationCentralizer, ← map_natCast MvPowerSeries.C]; exact LatticeModel.AuxiliaryHypothesis.isAdicComplete_span_C P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up torsion_bound_of_projection_inputs h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (hAtZero3 A _ l) = θ (hAtZero3 A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← hThetaMul l, ← hThetaMul j, q' l, q' j]; ring⟩⟩

end PureShimura2.extendLie.ChartAmalgamation
