/- Reading edition
Studies sets of chart points whose period matrices match a reference after translation and
congruence, proving saturation properties and multiplicativity under scaling-invariant
elements.
-/

import P.PureShimura.L.LargePrimeEnvironmentAndFixedMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2 IsLocalRing
open Ideal (mem_span_singleton)
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {k : ℕ} {J J' : LocalLiftData e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : SquareMatrix D.n ℚ} {E E₀ : EnvironmentMatrix e} {g g' s ε : MatrixGroup e} {𝔥 : PointCountHypotheses}
def ExplicitAbc (J : LocalLiftData e k) (z : J.U.S →+* e.W) (ε : MatrixGroup e) : Prop := isAutomorphismMatrix e.H.L ε ∧ isWeightTriangular e.H e.μ ε ∧ ∃ G,
  IsLiftCompatible p e.H (e.selectCoordinateBlock J.a J.φ) e.frobeniusOnValuationRing (z.comp J.I.x) G ∧ Intertwining2 e.frobeniusOnValuationRing G (hCofWeight p e.H e.μ e.W) ε ∧ Intertwining2 e.frobeniusOnValuationRing G (J.I.c.G.map z) (J.I.e.map z)
theorem translation_bound_of_uses_steps {T} (h : normProduct.IsAdmissibleIsogeny D e.r 3 T α) : SubmoduleModel D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.local_spec_transfer.2.2.1)).symm).pow_left j, h⟩

namespace BoundedHypotheses
variable (κ : BoundedHypotheses e 𝔥)
include κ
theorem activeTorusProduct (J : LocalLiftData e k) : ∃ (V : LocalChart4 e) (I : inductionData J.a V J.φ k), ∃ π, IsUniversalChartMap I π J.I.x ∧ levelPowerOperator J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.hCoprime20 _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.ignoreExtra (isUnit_uniformization_map κ.hasThetaTransport.1 J.U.pad κ.two_pow_mono (κ.bounded_descent_of_flatness J) b
    (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 e.toTaggedSlotIndex) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.bounded_descent_of_flatness J) _).2 G b)
      (lowerTriangular_of_commutesWithCalc J.I.fr.1.1.1 J.I.fr.2.1 (isWeightLowerTriangular_of_contraction J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.guardedPhi i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.comp_j_eq v).trans j)⟩
variable (r : firstRadius e E₀)
include r
theorem mem_roots_map_of_eval_eq_zero (b : SubmoduleModel D p β) (on : J.On2 z (translateWitt β D.y₀) E) : ∃ ε, netParams e ε * E * ratMatrixToComplex β = E₀ ∧ ExplicitAbc J z ε := by
  obtain ⟨x, ε, e1, e2, hPairingBound, hProjection, hCentralizerBounds⟩ := r.2 _ J.hCoprime20 _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => iota_injective2 e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.hasThetaTransport.2.1 κ.ignoreExtra (κ.bounded_descent_of_flatness J) (z.comp J.I.x)).1
  have c := hCentralizerBounds G ⟨_, J.ignoreExtra, f⟩
  exact ⟨ε, hProjection, e2, hPairingBound, G, f, c, κ.stabilizer_proj_eq_of_cond_indep κ.hasThetaTransport.2.1 κ.ignoreExtra f e2.1 hPairingBound contraction_weightScaling c⟩
theorem eq_zero_of_zsmul_eq_zero (b : SubmoduleModel D p β) (on : J.On2 z (translateWitt β D.y₀) E) (u : netParams e ε * E * ratMatrixToComplex β = E₀) : ExplicitAbc J z ε := by
  obtain ⟨ε', v, t⟩ := κ.mem_roots_map_of_eval_eq_zero r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : EnvironmentMatrix e => x * ratMatrixToComplex β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny b, Matrix.mul_one] at this
  exact eq_of_map_eq3 (left_cancel_of_onChart on this) ▸ t
theorem transfer_mul_right (o : z ∈ matchingSectionSet J.I E₀ g) (o' : z' ∈ matchingSectionSet J'.I E₀ g') : SameWeightHeightLe J.U (matchingSectionSet J.I E₀ (g * s)) z → SameWeightHeightLe J'.U (matchingSectionSet J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', hOnTarget, u', c'⟩ := o'
  have i := isUnit_det2 (κ.eq_zero_of_zsmul_eq_zero r b on u).1.1
  have i' := isUnit_det2 (κ.eq_zero_of_zsmul_eq_zero r b' hOnTarget u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (mul42 b' (admissible_inv2 b)) on (by
    rwa [← rational_action_mul, mul_assoc, admissible_inv_mul hb, mul_one]) ?_ (congrMod_trans (congrMod_mul_right _ c') (congrMod_of_eq ?_))
    (congrMod_trans (congrMod_of_eq ?_) (congrMod_trans (congrMod_mul_left (g' * ε * (J.I.e.map z)⁻¹) (congrMod_mul_right (ε⁻¹ * s) (congrMod_symm c))) (congrMod_of_eq ?_)))
  · rw [← Matrix.one_mul E', ← map_one5, ← nonsing_inv_mul _ i', complexify_mul2, complexify_mul2, rat_cast_int_matrix_mulVec, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.modular_uniform_below_budget z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.modular_uniform_below_budget z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem relfinrank_bounds_of_orbit_card (J : LocalLiftData e k) : J.U.Lower2 {z | ∃ α E, normProduct.IsAdmissibleIsogeny D e.r 3 ⊤ α ∧ J.On2 z (translateWitt α D.y₀) E} := fun f v =>
  (𝔥.auxInput5 p _ _ J.U κ.hasThetaTransport).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.output.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, hOnTarget, u⟩ := ((n _ J.hCoprime20 _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨mem_domain_of_inChart (inChart_of_onChart on), L.mem_realSpan_top⟩ E f on
      (isUnit_of_not_p_dvd κ.hasThetaTransport.2.1 κ.hasThetaTransport.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.hCoprime20 _ J.ha α _ E' (translation_bound_of_uses_steps al) hOnTarget
    obtain ⟨z₁, s₁, rfl⟩ := exists_eq_comp_of_coords 𝔥.el 𝔥.eps P κ.hasThetaTransport 𝔥.auxInput5 (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.hMemIff14 _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (p_dvd_map_of_p_dvd e.ι (v z₁ s₁ ⟨α, E', al, hOnTarget⟩))) u
theorem self (o : z ∈ matchingSectionSet J.I E₀ g) : SameWeightHeightLe J.U (matchingSectionSet J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.hasThetaTransport.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.hasThetaTransport 𝔥.auxInput5 (𝒪 := fun x : SquareMatrix _ (ZMod (p ^ k)) => matchingSectionSet J.I E₀ (intMatrixCast3 _ x)) ((κ.relfinrank_bounds_of_orbit_card r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.mem_roots_map_of_eval_eq_zero r (translation_bound_of_uses_steps al) on
    (κ.hFlatRep κ.hasThetaTransport.2.1 κ.ignoreExtra b a.1 f contraction_weightScaling c κ.hasThetaTransport.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, translation_bound_of_uses_steps al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.valClosure κ.hasThetaTransport).exists_witness L
  simpa only [mul_one] using κ.transfer_mul_right r (s := 1) o' o (by rwa [mul_one])
theorem sameWeightHeightLe_of_closure (c : approxClosure J.U (matchingSectionSet J.I E₀ g) z) : SameWeightHeightLe J.U (matchingSectionSet J.I E₀ g) z := c.sameWeightHeightLe_of_closure κ.hasThetaTransport 𝔥.auxInput5 fun _ _ => κ.self r
theorem slotDegree (m : g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing) (o : z ∈ matchingSectionSet J.I E₀ g') : ∃ (J₁ : LocalLiftData e k) (y : _), y ∈ matchingSectionSet J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.eq_zero_of_zsmul_eq_zero r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.activeTorusProduct J
  have a := isLatticeAutomorphism_weightZero κ.hRelation3 m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.hasThetaTransport.2.1 κ.ignoreExtra f (mul21 (integralGroupPoint_of_fixed κ.hRelation3 m) (map15 J.I.fr.1 z)) (isWeightTriangular_mul (isWeightLowerTriangular_of_weightZero a) (isWeightTriangular_map J.I.fr.2.1 z))
    (contraction_conj a (contraction_map z J.I.ok.2.2)) (trans9 d (by rw [Intertwining2, m.2, nonsing_inv_mul_cancel_right _ _ (bounded_det2 a)]))
  exact ⟨⟨_, J.hCoprime20, _, J.ha, V, _, I, J.ignoreExtra, n⟩, y, (t.hm.1.comp_j_eq y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    congrMod_trans h (congrMod_trans (congrMod_mul_left g c) (congrMod_of_eq (mul_assoc _ _ _).symm))⟩
theorem change_support_weight_bound (m : g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing) (m' : g' ∈ diagonalEqualizer e k E₀) (o : z ∈ matchingSectionSet J.I E₀ (g * g')) : approxClosure J.U (matchingSectionSet J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.slotDegree r (inv_mem_fixedMatrices κ.hRelation3 m) o
  have i := bounded_det2 (isLatticeAutomorphism_weightZero κ.hRelation3 m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (bounded_det2 (isLatticeAutomorphism_weightZero κ.hRelation3 m))] at q
  have := κ.transfer_mul_right r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.sameWeightHeightLe_of_closure r ((mem_diagonalEqualizer_iff.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.valClosure κ.hasThetaTransport
end BoundedHypotheses

theorem conclusion_of_hypotheses (output : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (hPt : ChartSectionDensityFacts) (el : liftingProperty) (eps : EtaleDiagonalIdempotent) (frobeniusLift_package_of_inputs : frobeniusLiftsExist) (chart_frobenius_lift_theorem : FrobeniusStructureExistence) (nb : RepSubgroupConjAndIndex) (span : ModPSpanWitness) (hSpan46 : FrameTorusTranslations) : AdmissibleSetClosure :=
  forAllLargePrime_bind hSpan46 <| forAllLargePrime_bind (codeBit_closed ⟨output, auxInput5, hPt, el, eps, frobeniusLift_package_of_inputs, chart_frobenius_lift_theorem, nb, span⟩) <| of_forall_large_prime fun D _ p _ e _ _ _ κ _ hSpan46 k E₀ r => by
  refine ⟨fun g m g' m' => mem_diagonalEqualizer_iff.2 ⟨mul_mem_fixedMatrices m.1 m'.1, fun J z o f v => κ.change_support_weight_bound r m.1 m' o f fun y _ u => (mem_diagonalEqualizer_iff.1 m).2 J y u f v⟩,
    fun g m h => mem_diagonalEqualizer_iff.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M hCoprime20 a ha U φ I ignoreExtra n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, congrMod_trans c (congrMod_mul_right ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (hSpan46 F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, mul42 b (admissible_inv2 b'), by rwa [← q, ← rational_action_mul, mul_assoc, admissible_inv_mul hb, mul_one], ?_,
      congrMod_trans c (congrMod_trans (congrMod_mul_right ε (congrMod_symm h)) (congrMod_of_eq (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := exists_diagonal_of_mem_torus ht
    obtain ⟨t', rfl⟩ := exists_diagonal_of_mem_torus ht'.1
    have cm : netParams e (diagonal t') * diagonal t = diagonal t * netParams e (diagonal t') := by
      rw [show netParams e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [complexify_mul2, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (ratMatrixToComplex β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (netParams e F), ← complexify_mul2, ← w]
    simp only [Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hb, Matrix.mul_one]
  let J : LocalLiftData e k := ⟨M, hCoprime20, a, ha, U, φ, I, ignoreExtra, n⟩
  obtain ⟨s, o⟩ := (mem_saturation_iff2 (J := J)).1 o
  have i := bounded_det2 (isLatticeAutomorphism_weightZero κ.hRelation3 m)
  obtain ⟨x, -, q, L⟩ := o.exists_witness (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (congrMod_trans (congrMod_of_eq (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (congrMod_mul_left g⁻¹ h)) (congrMod_of_eq (by rw [mul_one, one_mul])) (κ.sameWeightHeightLe_of_closure r o))
  exact mem_diagonalEqualizer_iff.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.transfer_mul_right r q o' L).valClosure κ.hasThetaTransport⟩

end PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
