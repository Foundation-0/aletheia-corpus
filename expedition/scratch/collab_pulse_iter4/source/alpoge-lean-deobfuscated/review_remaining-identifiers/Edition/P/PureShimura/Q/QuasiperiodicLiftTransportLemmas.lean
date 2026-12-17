/- Reading edition
Proves pullback, congruence-change and gadget-transport lemmas for quasiperiodic lifts,
then combines Frobenius-minor, étaleness and density inputs to derive lift compatibility
and the main lift properties.
-/

import P.PureShimura.P.PadicChartAndGaugeBasicLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
open Ideal (mem_span_singleton)
open PureShimura2.IsPrimrecBoundedIndex (connection_trans)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem map_comp_derivation {n l m m' : ℕ} {H : WeightedLieData n l} {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'}
    {x y g} {d : ι → right2 A} {u : A →+* B} {δ : right2 B} {c : ι → B} (k : ∀ f, δ (u f) = ∑ i, u (d i f) * c i)
    (h : ∀ i, isGaugeCompatible H a b (d i) x y g) : isGaugeCompatible H a b δ (u.comp x) (u.comp y) (g.map u) := by
  have e : ∀ (m : ℕ) (t : Fin m → A) (s : Fin m → Vec2 n A), ad H.L B (∑ j, δ (u (t j)) • fun r => u (s j r)) =
      ∑ i, c i • (ad H.L A (∑ j, d i (t j) • s j)).map u := fun m t s => by
    simp only [← ad_map_ringHom, ← L.ad_smul, ← L.ad_sum]
    refine congrArg _ (funext fun r => ?_)
    simp only [k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (congrArg₂ (· + _ * ·) (show _ = ∑ i, c i • (g.map (d i)).map u from Matrix.ext fun i j => by
    simp [k, Matrix.sum_apply, mul_comm]) (e _ _ _)).trans (Eq.trans ?_ (congrArg (· * _) (e _ _ _)).symm)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add u)]
  exact congrArg (fun z : SquareMatrix n A => c i • z.map u) (h i)

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {α β : SquareMatrix D.n ℚ} {L L' N : ℕ}
  {a a' c : LevelStructure2 e L} {b : LevelStructure2 e L'} {κ κ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {y y' : Vec2 D.n ℝ} {U V : LocalChart4 e} {γ : IntGL D.n}
theorem primeToP_translate_one : SubmoduleModel D p 1 := ⟨1, Nat.coprime_one_left p, absoluteHeight_self⟩
theorem section_comp_base_eq_iota {z} (s : z ∈ U.coefficientSpace) : (e.ι.comp z).comp U.j = e.ι := by rw [RingHom.comp_assoc, s, RingHom.comp_id]
theorem adjusted_of_dense_eval (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) {x x' Γ} (h : U.Lower2 {z | ∃ α y, IsInvariantFamily e N α y ∧
    IsSplitGadget e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}) : exponentialTransportMatrix e N a a' κ U.j x x' Γ :=
  fun i f k => (hPt p _ _ U (exists_rat_point_near w _)).1 _ h i _ fun z s ⟨α, y, o, t⟩ => dvd_of_iota_dvd e.toLoc (by
    have := map_val9 (e.ι.comp z) U.j x x' Γ f
    rw [section_comp_base_eq_iota s] at this
    rw [map_pow, map_natCast]
    exact (k α y _ _ _ o t).trans this.symm.dvd)
theorem gaugeRelation_map (w : boundedFiberWitnesses) (auxInput5 : ChartDerivationBasis) {x x' Γ} (h : TriBits a b x x' Γ) (k : TorsionApproximation p A) (u : U.S →+* A) :
    TriBits a b (u.comp x) (u.comp x') (Γ.map u) := fun φ φ' δ =>
  let ⟨_, d, _, c, _⟩ := auxInput5 p _ _ U (exists_rat_point_near w _)
  map_comp_derivation (c A u δ k.2.toIsHausdorff) fun i => h φ φ' (d i)
theorem levelPowerOperator.pull {x π} (h : levelPowerOperator a U x) (k : harm U V π) : levelPowerOperator a V (π.comp x) :=
  ⟨fun i => (congrArg π (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp π) ((k.comp_j_eq z).trans u)⟩
theorem QuasiperiodicLift.pull (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (auxInput5 : ChartDerivationBasis) {x x' Γ π} (F : QuasiperiodicLift a N a' κ U x x' Γ) (k : harm U V π) :
    QuasiperiodicLift a N a' κ V (π.comp x) (π.comp x') (Γ.map π) :=
  ⟨⟨F.nb.1.pull k, fun φ l => ((F.nb.2 φ l).map π).imp fun _ u => u.trans (weightMinor_map π).symm⟩,
    ((hPt p _ _ U (exists_rat_point_near w _)).2 V π k).1 _ F.down2, gaugeRelation_map w auxInput5 F.fl V.pad π⟩
theorem splitGadget_congr {ξ baseHom2 Γ} (h : congruentModAwayFromP L κ κ') (t : IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) : IsSplitGadget e N a a' κ' α y ξ baseHom2 Γ := ⟨t.1, sameValueAt_trans t.2.1 h, t.2.2⟩
theorem QuasiperiodicLift.mono_level {x x' Γ} (F : QuasiperiodicLift a N a' κ U x x' Γ) (h : congruentModAwayFromP L κ κ') : QuasiperiodicLift a N a' κ' U x x' Γ :=
  ⟨F.nb, F.down2.mono fun _ _ ⟨α, y, o, t⟩ => ⟨α, y, o, splitGadget_congr h t⟩, F.fl⟩
theorem exists_congruence_adjust_gadget {ξ baseHom2 Γ E} (k : ∀ q, densityProperty q 1 κ) (t : IsSplitGadget e N a a' κ α y' ξ baseHom2 Γ) (o : a.On2 ξ y E) :
    ∃ γ ∈ D.level2 L, IsSplitGadget e N a a' κ (α * castMap2 γ) y ξ baseHom2 Γ := by
  obtain ⟨t1, t2, F, F', u, u', w⟩ := t
  obtain ⟨γ, g, rfl, rfl⟩ := ((a.fr _ _ _ o).2.2 _ _).1 u
  refine ⟨γ, g, mul_one (p ^ (2 * N)) ▸ isogeny_trans t1 (height_of_mem_congruence g), ?_, _, F', o, by rwa [rational_action_mul, mulVec_castInt_eq], by
    rw [rat_cast_int_matrix_mulVec, complexCast_castInt, ← Matrix.mul_assoc, ← Matrix.smul_mul, w, Matrix.mul_assoc]⟩
  rw [adelic_map_mul]
  exact sameValueAt_trans (congr_mul_right (fun _ => entry_bound_one_castInt γ) t2) (by simpa only [mul_one] using congruentMod_mul_left k (congruent_one_of_mem_congruence g fact_prime))
theorem gadget_eqv_one_mod_three {ξ baseHom2 Γ} (l : 3 ∣ L) (k : κ ∈ levelCongruenceSet D p 3) (t : IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) : normProduct.Eqv p 3 α 1 :=
  eqv_of_congr three_pos (sameValueAt_trans (congr_of_dvd4 l t.2.1) (by rw [adelic_map_one]; exact k.2.1))
theorem splitGadget_of_over (h3 : 3 < p) (l : 3 ∣ L) {η g ξ ζ Γ E} (o : Over c a' η g 1) (u : c.On2 ζ y' E)
    (t : IsSplitGadget e N a a' κ α y ξ (ζ.comp η) (g.1.map ζ * Γ)) : IsSplitGadget e N a c κ α y ξ ζ Γ := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨_, r, -⟩ := exists_frame_over_translation h3 l o u
  obtain ⟨γ, k, s, -⟩ := ((a'.fr _ _ _ r).2.2 _ _).1 v'
  have u' := onChart_action_of_congruence k u
  rw [← rational_action_one y', ← s] at u'
  obtain ⟨_, r, q⟩ := exists_frame_over_translation h3 l o u'
  rw [rational_action_one] at r
  rw [onChart_matrix_unique h3 l r v', rat_cast_single_one, Matrix.mul_one] at q
  rw [q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ F, ← Matrix.mul_smul] at w
  have : Invertible ((g.1.map ζ).map e.w.V.subtype) := ((g.isUnit.map ζ.mapMatrix).map e.w.V.subtype.mapMatrix).invertible
  exact ⟨t1, t2, F, _, v, u', Matrix.mul_right_injective_of_invertible _ w⟩
theorem splitGadget_translate (h3 : 3 < p) (l : 3 ∣ L) (k : γ ∈ D.level2 3) {η g ξ ζ Γ} (o : Over c a' η g (castMap2 γ)) (t : IsSplitGadget e N a c κ α y ξ ζ Γ) :
    IsSplitGadget e N a a' (auxWidth p (castMap2 γ) * κ) (castMap2 γ * α) y ξ (ζ.comp η) (g.1.map ζ * Γ) := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨E, r, q⟩ := exists_frame_over_translation h3 l o v'
  exact ⟨one_mul (p ^ (2 * N)) ▸ isogeny_trans (height_of_mem_congruence k) t1, by rw [adelic_map_mul]; exact congruentMod_mul_left (fun _ => entry_bound_one_castInt γ) t2, F, E, v, by rwa [rational_action_mul], by
    rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← w, Matrix.mul_smul]⟩
theorem torus_weightDiagonal_commutes {s ν} (h : s ∈ frobeniusFixedTorus e) : Intertwining2 e.frobeniusOnValuationRing (hCofWeight p e.H e.μ _) (hCofWeight p e.H e.μ _) (s * diagScale p e.H e.μ N ν e.W) := by
  rw [Intertwining2, Matrix.map_mul, h.2, map_weightPowerDiagonal]
  obtain ⟨s, rfl⟩ := exists_diagonal_of_mem_torus h.1
  exact (commute_diagonal _ _).mul_right (commute_diagonal _ _)

def FrobeniusMinorUnitTransfer : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, TorsionApproximation p A → Lift p φ →
  normProduct.Lift a ψ → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → IsUnit (weightOneMinor e.H e.μ ((e.Φ a ψ).map x))
theorem basisThreePointLimit (ty : UniqueFrobeniusLift) (complexMatrixEmbedding : frobeniusLiftsExist) : FrobeniusMinorUnitTransfer := forAllLargePrime_bind (toE (toP ty)) <| forAllLargePrime_bind complexMatrixEmbedding <| of_forall_large_prime fun D C p _ e _ h3 _ complexMatrixEmbedding _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((complexMatrixEmbedding L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((complexMatrixEmbedding L a m).2 ψ l').1 A _ _ _ _ (PureShimura2.IsPrimrecBoundedIndex.isChartPlace_span_p fact_prime (by omega) pa) (PureShimura2.IsPrimrecBoundedIndex.frobenius_congr_mod_p l l')).2 Y t).2.1
  refine isUnit_of_p_dvd_sub_unit pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← weightMinor_map, ← weightMinor_map, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (pIdeal p A)) = (1 : SquareMatrix _ A).map (Ideal.Quotient.mk (pIdeal p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
def QuasiperiodicLiftCompatibility : Prop := forAllLargePrimeData fun e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, QuasiperiodicLift a N a' κ U x x' Γ → fiberTranslationCentralizer a a' x x' Γ ∧
  ∀ φ, normProduct.Lift a' φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a' φ).map x'))
theorem main_statement_of_components (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (h : FrobeniusMinorUnitTransfer) (complexMatrixEmbedding : frobeniusLiftsExist) (fb : factorization3) (cn : FrobeniusStructureExistence) (cm : GaugeTransportCompatibility) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) : QuasiperiodicLiftCompatibility :=
  forAllLargePrime_bind h <| forAllLargePrime_bind complexMatrixEmbedding <| forAllLargePrime_bind (toE (toP fb)) <| forAllLargePrime_bind (toE (toP cn)) <| forAllLargePrime_bind (toE (toP cm)) <| forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <|
    of_forall_large_prime fun D C p _ e _ h3 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ cm _ cn _ fb _ complexMatrixEmbedding _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := complexMatrixEmbedding _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := complexMatrixEmbedding _ a' m'
  obtain ⟨-, hLocSpec, -, hLocAux, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have hOk := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.frobeniusOnValuationRing U (exists_rat_point_near w _) hLocAux
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, hUSpec, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', hGPrimeSpec, -⟩, hFbAux⟩ := fb _ _ _ hOk U.S I.c.φ x' U.pad I.ok.1.pad.2
  have down2 : U.Lower2 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ isWeightTriangular e.H e.μ (G'.map z)} := F.down2.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, hRadiusAux, ⟨a1, a2, a3⟩, hEqSpec, hEqAux, hFirstIndexBound⟩ := properties_of_split_gadget mem_roots_map_of_eval_eq_zero c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.frobeniusOnValuationRing (z.comp I.x) hLocSpec hLocAux
    have v := ((c2 0 I).2 _ _ z Z hLocSpec hLocAux q).1 (lowerTriangular_of_commutesWithCalc a1.1 a2 (diagonal_isWeightLowerTriangular _) (a3 _ ⟨_, l₀, q⟩))
    have v' := hFirstIndexBound _ ⟨_, l₁, uniformization_map hGPrimeSpec v⟩
    have := trans9 (trans9 (a3 _ ⟨_, l₀, uniformization_map g1 v⟩) (torus_weightDiagonal_commutes (N := N) (ν := ν) hr)) (symm13 hEqSpec.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (iota_injective2 e.toLoc) hRadiusAux] at this
    refine ⟨?_, lowerTriangular_of_commutesWithCalc hEqSpec.1 hEqAux (diagonal_isWeightLowerTriangular _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, hSecond, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, hGPrimeSpec⟩
    (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 e.toTaggedSlotIndex) U.pad.1 (hFbAux _ hGPrimeSpec).1 fun i j r => eq_of_points (exists_rat_point_near w _) hPt down2 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, hG0Spec, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := trans9 (symm13 u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => gaugeRelation_symm_of_isUnit u (hUSpec _)) g1 (symm13 u g2) φ z _ _ pb l hG0Spec
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ hOk (fun i => connection_trans (gaugeRelation_symm_of_isUnit u (hUSpec _)) (F.fl _ _ _)) hGPrimeSpec
      (trans9 (symm13 u g2) (matrix_eq_of_eval_eq (exists_rat_point_near w _) hPt down2 fun _ _ o => o.1)) φ z _ _ pb l hG0Spec ((k₁ _ hSecond).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (isUnit_det2 u')] at this
def OverMapsModPEtale : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun a => ForAllCoprimeLevels e fun b => ∀ η g β, SubmoduleModel D p β → Over a b η g β → isEtaleModP p η
theorem over_maps_modP_etale_of_inputs (nb : RepSubgroupConjAndIndex) (sp : ModPSpanWitness) : OverMapsModPEtale := forAllLargePrime_bind nb <| forAllLargePrime_bind sp <| of_forall_large_prime fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let ⟨_, ⟨U, x, n, _⟩, _⟩ := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1
theorem quasiperiodic_lift_properties_of_inputs (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (auxInput5 : ChartDerivationBasis) (quarterMin : AdmissibleExtension) (complexMatrixEmbedding : frobeniusLiftsExist) (hOrderAux : congruenceBaseChangeInvariance) (f1 : QuasiperiodicLiftCompatibility) (mem_roots_map_of_eval_eq_zero : ExistsRigidFrame) (hc : CongruencePairAlgebraicity) (intervalProjection2 : OverMapsModPEtale) (up : UniformizationStatement3) : QuasiperiodicLiftProperties :=
  forAllLargePrime_bind complexMatrixEmbedding <| forAllLargePrime_bind hOrderAux <| forAllLargePrime_bind f1 <| forAllLargePrime_bind mem_roots_map_of_eval_eq_zero <| forAllLargePrime_bind hc <| forAllLargePrime_bind intervalProjection2 <| forAllLargePrime_bind up <|
    of_forall_large_prime fun D C p _ e _ h3 _ up _ intervalProjection2 _ hc _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ f1 _ hOrderAux _ complexMatrixEmbedding M hMPos11 a m a' m' N κ U x x' Γ F => by
  have P := adjusted_of_dense_eval w hPt F.down2
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((hOrderAux _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M hMPos11 a m a' m' N κ U x x' Γ F).1, (f1 M hMPos11 a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M hMPos11 a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w hPt auxInput5,
    fun b hb2 c hcAux γ k η g η' g' o o' A _ z ζ hZeta hZetaAux => ?_⟩
  · rw [← u, ← map_val9, eq_of_points (exists_rat_point_near w _) hPt F.down2 (g := 0) fun v s ⟨α, y, o, t⟩ => iota_injective2 _ ((map_val9 (e.ι.comp v) _ _ _ _ f).trans (by
      rw [section_comp_base_eq_iota s, h α y _ _ _ (properties_of_split_gadget mem_roots_map_of_eval_eq_zero hMPos11 m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, hThird, h4⟩ := quarterMin p _ _ U.S η fact_prime ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (intervalProjection2 M hMPos11 c hcAux M hMPos11 a' m' η g 1 primeToP_translate_one o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ hZeta hZetaAux
  have hm : harm U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w hPt auxInput5 hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := complexMatrixEmbedding _ c hcAux
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, hThird, ?_⟩
  rw [← hThird] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, inv_map (isUnit_det2 g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.down2.mono fun s _ ⟨α, r, q, t⟩ => ⟨castMap2 γ * α, r, invariantFamily_congruence_mul k q, ?_⟩, fun φ φ' d => connection_trans (connection_trans (F'.fl φ (.id _) d)
    (gaugeRelation_symm_of_isUnit u (gaugeRelation_of_over (k₀ _ l₀).1 o h1 y φ₀ _ d))) (gaugeRelation_of_over (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c hcAux η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine splitGadget_translate h3 l k o' (splitGadget_of_over h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (isUnit_det2 u), Matrix.map_mul] at t

theorem basepoint_compatible_of_congruence {d} (c : d.Coprime p) (h : IsBoundedIsogeny D D d β) (k : γ ∈ D.level2 3) : IsInvariantFamily e 0 (castMap2 γ) (translateWitt β D.y₀) :=
  ⟨d, β, castMap2 γ * β, 1, 0, c, h, one_mul d ▸ isogeny_trans (height_of_mem_congruence k) h, rfl, ⟨⟨0, absoluteHeight_self⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩,
    fun x i l n u v => by
      rw [L.ad_zero, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
      rw [rat_cast_single_one, one_mulVec] at v
      rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, absoluteHeight_self, zero_mem _,
    fun x _ => by rw [L.ad_zero, zero_mulVec], by simp⟩
theorem slotDegree (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (coordForm : QuasiperiodicLiftProperties) (on : ArithmeticStabilizerStatement) : QuasiperiodicLiftUniqueness := forAllLargePrime_bind coordForm <| forAllLargePrime_bind on <|
    of_forall_large_prime fun D C p _ e _ h3 _ on _ coordForm M hMPos11 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine adjusted_of_dense_eval w hPt (F₁.down2.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (coordForm M hMPos11 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_base_eq_iota s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, hTauSpec, -, -, -, hTauAux⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_congruence_adjust_gadget (fun _ => entry_bound_one_of_mem_levelSet k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [onChart_matrix_unique h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨gadget_eqv_one_mod_three l k₁ t, M, hMPos11, a, m, a₁, m₁, U, x, x₁, _, F₁.mono_level (sameValueAt_symm t2), z, s, splitGadget_congr (sameValueAt_symm t2) t⟩
    ⟨gadget_eqv_one_mod_three l k₂ t₂, M, hMPos11, a, m, a₂, m₂, U, x, x₂, _, F₂.mono_level (sameValueAt_symm s2), z, s, splitGadget_congr (sameValueAt_symm s2) t₂⟩
    M hMPos11 a₁ m₁ M hMPos11 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [rational_action_mul, translate_translate_basepoint_eq hTauSpec hTauAux] at v₂
  refine ⟨castMap2 γ, _, basepoint_compatible_of_congruence cd hb' k, height_of_mem_congruence k, ?_, E₁, E₂, translate_translate_basepoint_eq hTauSpec hTauAux ▸ v₁, v₂, ?_⟩
  · have := congr_mul_right (congruent_one_zero_iff.1 k₁.2.2) (sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_castInt γ) (sameValueAt_symm t2)) (adelic_map_mul (p := p) (castMap2 γ) α ▸ s2))
    rwa [mul_assoc, gen_mul_inv h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : EnvironmentMatrix e => z * ratMatrixToComplex α⁻¹) w₂
    simp only [rat_cast_int_matrix_mulVec, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end PureShimura2.FrobeniusChartsAndTransfer
