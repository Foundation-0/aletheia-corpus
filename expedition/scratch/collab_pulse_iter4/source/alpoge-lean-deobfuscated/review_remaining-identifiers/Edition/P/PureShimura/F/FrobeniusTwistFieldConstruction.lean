/- Reading edition
Shows frame data, lifted pairs, route equalities, and strip relations commute with the
Frobenius on the valuation ring, and builds twisted field constructions transferring
points, invariant families, and adjusted degrees.
-/

import P.PureShimura.M.MatrixGroupFunctorialityLemmas
import P.PureShimura.T.TorusCentralizerCommutation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A MvPowerSeries
open TriBits (map_ringHom2 nonsing_inv bounded_det2 bounded_mul4 isLatticeAutomorphism_one isWeightTriangular_map inv_map pScaling_map)
open Witness (KeyAssumptions map24 transport_replace_frobenius_data map_span_p_le dividedPowerCond_span_prime selectedChart_withinBounds exists_frobeniusLift)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p M N L L' : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {y y' z z' : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ}
  {u u' v v' κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : GaussianRayAgreement e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
theorem on_transport_along_over (h3 : 3 < p) (l : 3 ∣ L) {c : GaussianRayAgreement e.w 𝒞 e.s L'} {η g x E} (o : normProduct.Over a c η g 1) (h : a.On2 x y E) :
    c.On2 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E₁, E', h1, h2, q⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, rat_cast_single_one, Matrix.mul_one, ← onChart_matrix_unique h3 l h h1] at q
  rwa [rational_action_one, q] at h2
theorem hTransfer5 : e.w.IsThetaFrobCongruent e.v.σ := fun x m => e.toLoc.lowerTail.2 ((e.v.fr x).2 ((e.hMemIff14 x).1 m))
variable (τ' ι u) in
structure AuxiliaryBounds : Prop where
  m : a ∈ e.𝒜 L ∧ b ∈ e.𝒜 L
  u0 : ∃ y y', IsTaggedLimit 𝒞 y y' u e.v.σ
  t : ∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c
  Φ : ∀ φ φ', normProduct.Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (e.Φ b φ').map ι = e.Φ a φ
  on : ∀ x y E y' v, a.On2 x y E → IsTaggedLimit 𝒞 y y' v e.v.σ → congruentModAwayFromP L v u → ∃ E', b.On2 ((τ'.comp x).comp ι.toRingHom) y' E' ∧
    ∃ c ∈ e.𝒜 3, ∃ z, c.On2 z y E ∧ c.On2 (τ'.comp z) y' E'
theorem frame_map_frobenius (g : SquareMatrix e.s.N e.K) : (e.C g).map e.v.σ = e.C (g.map e.σ) := Matrix.ext fun _ _ => (e.hK.1 _).symm
theorem lift_pair_map_frobenius (b h : SquareMatrix e.s.N e.K) : (e.iteratedTwist b N h).map e.σ = e.iteratedTwist (b.map e.σ) N (h.map e.σ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.iteratedTwist, Loc.iteratedTwist, Matrix.map_mul, ih]
theorem map_sigma_mem {Λ S} (s : S = ⊤ ∨ S = e.W.toSubring) {g : SquareMatrix e.s.N e.K} (h : g ∈ FiniteGrowthAlgebra.G e.H Λ S) : g.map e.σ ∈ FiniteGrowthAlgebra.G e.H Λ S :=
  map_mem_G two_ne_zero.isUnit e.σ.toRingHom (by
    rcases s with rfl | rfl
    exacts [fun _ _ => trivial, fun a h => (e.frobeniusOnValuationRing ⟨a, h⟩).2]) le_rfl h
theorem route_equalities_map_frobenius {Λ b h G} (w : e.LocalCompatibility2 Λ b h G) : e.LocalCompatibility2 Λ (b.map e.σ) (h.map e.σ) (G.map e.frobeniusOnValuationRing) := ⟨map_sigma_mem (.inl rfl) w.1, gate_input_map w.2.1 _, by
  have := congrArg (·.map e.σ.toRingHom) w.2.2
  simp only [Matrix.map_mul, map_smul_matrix2, map_natCast] at this
  exact this⟩
theorem map_val_rename {j : e.W →+* A} {s : A →+* A} {σ : e.W →+* e.W} (c : (s.comp j).comp σ = j) (x x' Γ) (f : LatticeModel.IsTranslationBound e b b') :
    s (val e a a' j x x' Γ (MvPolynomial.rename (Sum.map ι (Sum.map ι' id)) (MvPolynomial.map σ f))) =
      val e b b' j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) f := by
  rw [val, val, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, c]
  exact congrArg (MvPolynomial.eval₂ j · f) (funext (by rintro (_ | _ | _) <;> rfl))
theorem strip_relation_map_frobenius (hOrderAux : PowerSeriesLiftProperties) (bij : Function.Bijective e.frobeniusOnValuationRing) {r : IsRegularCoweight e.toLoc} {Λ b h h' G G' Γ} (o : LiftedPairData e.toLoc r Λ N b h h' G G' Γ) :
    LiftedPairData e.toLoc r Λ N (b.map e.σ) (h.map e.σ) (h'.map e.σ) (G.map (MvPowerSeries.map e.frobeniusOnValuationRing)) (G'.map (MvPowerSeries.map e.frobeniusOnValuationRing))
      (Γ.map (MvPowerSeries.map e.frobeniusOnValuationRing)) := by
  obtain ⟨G₀, G₀', γ, w, w', q, pr, ⟨g₀, α, α', β, β', a1, a2, a3, hAlphaSpec, hBetaSpec2, hPairRelation, a7⟩, n, n'⟩ := o
  have c := degreeBlock hOrderAux fact_prime r.scale2.1
  generalize hs : MvPowerSeries.map e.frobeniusOnValuationRing = s at c ⊢
  have hMapCommutes : ∀ g : SquareMatrix e.s.N e.W, (g.map e.frobeniusOnValuationRing).map C = (g.map C).map s := fun g => by
    rw [← hs]; exact Matrix.ext fun i j => (map_C e.frobeniusOnValuationRing (g i j)).symm
  have hh : ∀ {G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)}, (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ (G.map s) → (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G := fun {G} d => by
    have := map_dvd (MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom) (dvd_trans d (dvd_of_eq
      (show weightOneMinor e.H e.μ (G.map s) = s (weightOneMinor e.H e.μ G) from (s.map_det _).symm)))
    rwa [map_natCast, ← hs, show ∀ f, MvPowerSeries.map (RingEquiv.ofBijective _ bij).symm.toRingHom (MvPowerSeries.map e.frobeniusOnValuationRing f) = f
      from fun f => MvPowerSeries.ext fun i => (RingEquiv.ofBijective _ bij).symm_apply_apply _] at this
  have k : ∀ k ∈ ({α, α', β, β'} : Set _), isLatticeAutomorphism e.H Λ (k.map s) ∧ (k.map s).map constantCoeff = 1 := fun k m =>
    ⟨map_ringHom2 (a2 k m).1 s, by rw [← map_one3 e.frobeniusOnValuationRing, ← (a2 k m).2, ← hs]; rfl⟩
  refine ⟨_, _, γ.map e.frobeniusOnValuationRing, route_equalities_map_frobenius w, route_equalities_map_frobenius w', ?_, ⟨⟨gate_input_map pr.wn.1 _, gate_input_map pr.wn.2 _⟩, upper_map pr.up _, map14 pr.stabilizer_proj_eq_of_cond_indep _ rfl⟩,
    ⟨g₀.map e.frobeniusOnValuationRing, α.map s, α'.map s, β.map s, β'.map s, by rw [a1, Matrix.map_mul, pScaling_map], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun d => n (hh d), fun d => n' (hh d)⟩
  · have := congrArg (·.map e.σ.toRingHom) q
    simp only [Matrix.map_mul, map_smul_matrix2, map_natCast, map_pow] at this
    exact this
  · rintro _ (rfl | rfl | rfl | rfl) <;> exact k _ (by simp)
  · rw [hMapCommutes, ← Matrix.map_mul, a3, Matrix.map_mul]
  · rw [hMapCommutes, ← pScaling_map s, ← Matrix.map_mul, ← Matrix.map_mul, hAlphaSpec, Matrix.map_mul (L := _ * _)]
  · rw [hBetaSpec2, hMapCommutes, mul_supported s c, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, pScaling_map, inv_map (bounded_det2 (map_ringHom2 (a2 β (by simp)).1 _))]
  · rw [hMapCommutes, ← Matrix.map_mul, hPairRelation, Matrix.map_mul]
  · rw [hMapCommutes, a7, Matrix.map_mul]
section
variable (K : KeyAssumptions p e.H e.μ ⊤) (T : AuxiliaryBounds u τ' ι)
include T
theorem AuxiliaryBounds.id_map (φ φ' i) : isGaugeCompatible e.H (e.selectCoordinateBlock a φ) (e.selectCoordinateBlock b φ') (a.d i) (.id _) ι.toRingHom (1 : SquareMatrix _ _)⁻¹ := by
  rw [isGaugeCompatible, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : SquareMatrix _ a.R).map (a.d i) = 0 from Matrix.ext fun k l => by
    rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (T.t j).1.symm (funext fun c => ((T.t j).2 c).symm))
include K
theorem AuxiliaryBounds.hasActiveRole (P : TorsionApproximation p A) {x x' Y} (h : isParallelTransport a (Ideal.span {(p : A)}) x x' Y) :
    isParallelTransport b (Ideal.span {(p : A)}) (x.comp ι.toRingHom) (x'.comp ι.toRingHom) Y := fun φ₀ => by
  obtain ⟨φ, l⟩ := exists_frobeniusLift e T.m.1
  obtain ⟨φ', l'⟩ := exists_frobeniusLift e T.m.2
  have := pull K (selectedChart_withinBounds e T.m.1 l) K (selectedChart_withinBounds e T.m.2 l') isLatticeAutomorphism_one (T.id_map φ φ') (dividedPowerCond_span_prime K.hp.1 K.hp.2 P) (h φ).1 (h φ)
  rw [map_one3, map_one3, inv_one, Matrix.one_mul, Matrix.mul_one] at this
  exact transport_replace_frobenius_data this _ _
theorem AuxiliaryBounds.weightedColumnBlocks (P : TorsionApproximation p A) {φ : A →+* A} (l : Lift p φ) {G x k} (h : isFrobeniusGauge a φ G x k) : isFrobeniusGauge b φ G (x.comp ι.toRingHom) k := by
  obtain ⟨φ₀, l₀, h⟩ := h
  have q : ∀ f, ι (((ι.symm.toRingHom.comp φ₀).comp ι.toRingHom) f) = φ₀ (ι f) := fun f => ι.apply_symm_apply _
  generalize (ι.symm.toRingHom.comp φ₀).comp ι.toRingHom = φ' at q
  have l' : normProduct.Lift b φ' := fun f => by
    have := map_span_p_le ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l₀ (ι f)))
    rwa [← q, ← map_pow, ← map_sub, show ∀ f, ι.symm.toRingHom (ι f) = f from ι.symm_apply_apply] at this
  have o := selectedChart_withinBounds e T.m.1 l₀
  have := graded_family_pullback K o K (selectedChart_withinBounds e T.m.2 l') isLatticeAutomorphism_one (T.id_map φ₀ φ') Witness.isWeightTriangular_one ⟨1, (show ι.toRingHom.comp φ' = φ₀.comp ι.toRingHom from RingHom.ext q) ▸
    K.one2 (selectedChart_withinBounds e T.m.2 l') (dividedPowerCond_span_prime K.hp.1 K.hp.2 o.pad.1) _, ((Matrix.one_mul _).trans (T.Φ φ₀ φ' l₀ q)).symm⟩
    ((Matrix.mul_one _).trans (by rw [map_one3, Matrix.one_mul]; rfl)) le_rfl P l h
  exact ⟨φ', l', by rwa [map_one3, Matrix.mul_one] at this⟩
end
variable (h3 : 3 < p) (G : TaggedIndex e e.v.σ τ')
include G
theorem iota_comp : τ'.comp e.ι = e.ι.comp e.frobeniusOnValuationRing := RingHom.ext fun _ => Subtype.ext ((G.co _).trans (e.hK.1 _).symm)
theorem exists_transferred_point (hOrderAux : PowerSeriesLiftProperties) (K : KeyAssumptions p e.H e.μ ⊤) (T : AuxiliaryBounds u τ' ι) {r : IsRegularCoweight e.toLoc} {P : CoordinateFamily e} {h F f k} (m : IsTaggedLimit 𝒞 P.y y' u e.v.σ)
    (hPLevel : P.a ∈ levelCongruenceSet D p 3) (t : LiesOverIdeal a r P h F f k) : ∃ Q : CoordinateFamily e, Q.a = u * P.a ∧ HasBoundedDuplicationModel e.v.σ P Q ∧ LiesOverIdeal b r Q (h.map e.σ)
      (F.map (MvPowerSeries.map e.frobeniusOnValuationRing)) (((MvPowerSeries.map e.frobeniusOnValuationRing).comp f).comp ι.toRingHom) (k.map (MvPowerSeries.map e.frobeniusOnValuationRing)) := by
  obtain ⟨⟨φ₀, l₀, t⟩, E, o, q⟩ := t
  obtain ⟨E', o', c, hMem8, z, hFirstEq5, hMulEq15⟩ := T.on _ _ _ _ _ o m congr_refl2
  obtain ⟨witness, w, m, l⟩ := m
  have z := hOrderAux p 1 _ _ fact_prime r.scale2.1.1 r.scale2.1.2.1
  refine ⟨⟨y', u * P.a, _⟩, rfl, ⟨c, _, _, _, heightBound_of_chart (h := e.C (h * (k.map constantCoeff).map e.W.subtype)) hMem8
    (by rw [← q]; exact eq_refl2) hPLevel hFirstEq5, heightBound_of_chart hMem8 eq_refl2 (levelSet_mul_mem witness hPLevel) hMulEq15, fun f => G.co _,
    y', w, u, _, m, l, eq_refl2⟩, T.weightedColumnBlocks K z.2.2.1 (z.2.1 _ r.scale2.1) ⟨φ₀, l₀, graded_family_map t _ (degreeBlock hOrderAux fact_prime r.scale2.1)⟩, E', ?_, ?_⟩
  · rwa [← RingHom.comp_assoc _ e.ι, iota_comp G] at o'
  · rw [frame_map_frobenius, Matrix.map_mul]; rfl
include h3
theorem exists_field_construction2 (c : M.Coprime p) {a : GaussianRayAgreement e.w 𝒞 e.s (3 * M)} (relation_of_limit : a ∈ e.𝒜 _) (m : IsTaggedLimit 𝒞 y y' u e.v.σ) :
    ∃ (b : GaussianRayAgreement e.w 𝒞 e.s (3 * M)) (ι : b.R ≃+* a.R), AuxiliaryBounds u τ' ι := by
  obtain ⟨-, w, h, l⟩ := id m
  obtain ⟨b, hBSpec, ι, ⟨c₀, hMem8, j, s, s'⟩, t⟩ := e.approxData.codeBit_zero_of_fixes_uniformizer _ τ' _ _ _ w (.inl hTransfer5) G.co h a relation_of_limit
  have c' := (finiteness_branch_of_auxiliary_results h3).mul_left c
  have m' : 0 < 3 * M := Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using c')
  refine ⟨b, ι, ⟨relation_of_limit, hBSpec⟩, ⟨_, _, m⟩, fun i => ⟨(congrArg ι (s.1 i).1).symm.trans (s'.1 i).1,
    fun c => (congrArg ι ((s.1 i).2 c)).symm.trans ((s'.1 i).2 c)⟩, e.approxData.iso _ a relation_of_limit b hBSpec c₀ hMem8 ι j s s', ?_⟩
  rintro x z E z' v o ⟨-, w', h', l'⟩ q
  obtain ⟨E', o'⟩ := t x z E z' w' o h' (sameValueAt_of_congr m' c' (sameValueAt_trans (l' _ m' c') (sameValueAt_trans q (sameValueAt_symm (l _ m' c')))))
  have hFirstEq5 := on_transport_along_over h3 (Dvd.intro M rfl) s'.2 o
  have hMulEq15 := on_transport_along_over h3 (Dvd.intro M rfl) s.2 o'
  rw [Units.val_one, map_one3, map_one3, Matrix.one_mul] at hFirstEq5 hMulEq15
  exact ⟨E', o', c₀, hMem8, _, hFirstEq5, hMulEq15⟩
variable (fn : GaloisTransportOfHomomorphisms) (hAux45 : StabilizerFixesCentralizerModLevel) (c : M.Coprime p) {a a' b b' : GaussianRayAgreement e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : AuxiliaryBounds u τ' ι) (T' : AuxiliaryBounds u' τ' ι') (hKappaMem6 : κ ∈ levelCongruenceSet D p 3)
include fn hAux45
theorem invariant_family_transfer (o : IsInvariantFamily e N α y) (m : IsTaggedLimit 𝒞 y z v e.v.σ) (m' : IsTaggedLimit 𝒞 (translateWitt α y) z' v' e.v.σ) (q : auxWidth p β * v = v' * auxWidth p α) :
    IsInvariantFamily e N β z := by
  obtain ⟨d, β₀, hBeta0, θ, h, c, k, k', rfl, t, hTransportSpec, s, s', q'⟩ := o
  obtain ⟨w, hWSpec⟩ := (e.exists_iterated_contraction.fix _ (.inl hTransfer5)).2
  obtain ⟨W, hWCondition, l⟩ := G.haAux7 _ _ _ hWSpec
  have hSigmaWitness : IsTaggedLimit 𝒞 D.y₀ D.y₀ W e.v.σ := ⟨hWCondition, w, hWSpec, l⟩
  have f := (integral_of_monic_relation t).mul ((integral_of_monic_relation e.exists_iterated_contraction.bounded_equiv_of_indep_specialization).pow N)
  rw [← rational_action_mul, q', rational_action_mul, translate_eq_self e.hundred_le_lam.1.2.2 f.2.2] at m'
  obtain ⟨β₁, k₁, rfl, q₁⟩ := exists_isogeny_of_transport h3 fn k hSigmaWitness m
  obtain ⟨β₁', k₁', -, q₁'⟩ := exists_isogeny_of_transport h3 fn k' hSigmaWitness m'
  refine ⟨d, β₁, β₁', θ, h, c, k₁, k₁', rfl, t, hTransportSpec, s, s', ratVecEmbed_injective (right_cancel_of_mem_units h3 hWCondition.1 ?_)⟩
  rw [adelic_map_mul, adelic_map_mul β₁', mul_assoc, mul_assoc, q₁, ← commute_padic_torus_element h3 hAux45 e.toDominatesLogIterates hSigmaWitness f, ← mul_assoc, ← mul_assoc, q, q₁', mul_assoc, mul_assoc,
    ← adelic_map_mul, ← adelic_map_mul, q']
include c T T' hKappaMem6
theorem exists_split_gadget_transfer {ξ baseHom2 Γ} (o : IsInvariantFamily e N α y) (t : IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) : ∃ β z, IsInvariantFamily e N β z ∧
    IsSplitGadget e N b b' (u' * κ * u⁻¹) β z ((τ'.comp ξ).comp ι.toRingHom) ((τ'.comp baseHom2).comp ι'.toRingHom) (Γ.map τ') := by
  obtain ⟨k, g, E, E', s, s', q⟩ := t
  obtain ⟨_, _, m₀⟩ := T.u0
  obtain ⟨_, _, m₀'⟩ := T'.u0
  have m0 : 0 < M := Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using c)
  obtain ⟨z, v, m, g1⟩ := G.ratio_scalar_descends h3 m0 c m₀ (mem_domain_of_inChart (inChart_of_onChart s))
  obtain ⟨z', v', m', g2⟩ := G.ratio_scalar_descends h3 m0 c m₀' (mem_domain_of_inChart (inChart_of_onChart s'))
  obtain ⟨β, hBetaSpec, rfl, w⟩ := exists_isogeny_of_transport h3 fn k m m'
  obtain ⟨E₁, hFirstEq5, c₁, hMem8, ζ, r1, r2⟩ := T.on _ _ _ _ _ s m g1
  obtain ⟨E₂, hMulEq15, c₂, mc', ζ', hZetaPrimeSpec, hZetaPrimeRelation⟩ := T'.on _ _ _ _ _ s' m' g2
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (fact_prime (p := p)).ne_zero)
  refine ⟨β, z, invariant_family_transfer h3 G fn hAux45 o m m' w, hBetaSpec, ?_, E₁, E₂, hFirstEq5, hMulEq15, ?_⟩
  · have i := congruent_one_zero_iff.1 m.1.2.2
    have := congr_mul_right (congruent_one_zero_iff.1 m₀.1.2.2) (congruentMod_mul_left i (sameValueAt_symm g1))
    rw [mul_assoc, gen_mul_inv h3 m₀.1.1, gen_inv_mul h3 m.1.1, mul_one, one_mul] at this
    rw [← mul_one (auxWidth p β), ← gen_mul_inv h3 m.1.1, ← mul_assoc, w]
    exact sameValueAt_trans (congr_mul_right i (sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_of_mem_levelSet m'.1) g) (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet hKappaMem6) g2)))
      (congruentMod_mul_left (fun _ => entry_bound_one_of_mem_levelSet (levelSet_mul_mem m₀'.1 hKappaMem6)) this)
  rw [G.sg c₁ hMem8 c₂ mc' _ α β ζ ζ' y z v v' E E' E₁ E₂ (((p : ℂ) ^ (2 * N))⁻¹ • Γ.map e.w.V.subtype) k r1 hZetaPrimeSpec m m' w r2 hZetaPrimeRelation
    (by rw [Matrix.smul_mul, ← q, inv_smul_smul₀ n0]), ← Matrix.smul_mul]
  refine congrArg (· * E₁) (Matrix.ext fun i j => ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, map_natCast, mul_inv_cancel_left₀ n0]
  exact (G.co _).symm
theorem adjusted_degree_field_transfer (bij : Function.Bijective e.frobeniusOnValuationRing) {j : e.W →+* A} {s : A →+* A} (q : s.comp j = j.comp e.frobeniusOnValuationRing) {x x' Γ}
    (h : exponentialTransportMatrix e N a a' κ j x x' Γ) :
    exponentialTransportMatrix e N b b' (u' * κ * u⁻¹) j ((s.comp x).comp ι.toRingHom) ((s.comp x').comp ι'.toRingHom) (Γ.map s) := fun i f hf => by
  have z : e.frobeniusOnValuationRing.comp (RingEquiv.ofBijective _ bij).symm.toRingHom = .id _ :=
    RingHom.ext (RingEquiv.ofBijective _ bij).apply_symm_apply
  generalize (RingEquiv.ofBijective _ bij).symm.toRingHom = σ at z
  rw [← map_val_rename (σ := σ) (by rw [q, RingHom.comp_assoc, z]; rfl), ← map_natCast s, ← map_pow]
  refine map_dvd s (h i _ fun α y ξ baseHom2 Γ' o t => ?_)
  obtain ⟨β, y', o', t'⟩ := exists_split_gadget_transfer h3 G fn hAux45 c T T' hKappaMem6 o t
  obtain ⟨w, d⟩ := hf _ _ _ _ _ o' t'
  rw [← map_val_rename (σ := σ) (by rw [iota_comp G, RingHom.comp_assoc, z]; rfl)] at d
  refine ⟨⟨e.v.σ.symm w, (e.hMemIff14 _).2 (by rw [← G.nu, RingEquiv.apply_symm_apply]; exact (e.hMemIff14 _).1 w.2)⟩,
    Subtype.ext (e.v.σ.injective ?_)⟩
  rw [← G.co, d]
  simp
omit h3 G fn hAux45 c T T' hKappaMem6
theorem field_construction_assembly (fn : GaloisTransportOfHomomorphisms) (hAux45 : StabilizerFixesCentralizerModLevel) (output : boundedFiberWitnesses) (hOrderAux : PowerSeriesLiftProperties) (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (grp : compatibleLevelsExist) (galoisConjugation_of_inputs : galoisConjugationProperties) :
    stepGaloisCompatibility := fun D 𝒞 g hGSpec => by
  obtain ⟨c1, -, K⟩ := Witness.codeBit_closed ty nat hgZero2 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g hGSpec
  obtain ⟨finiteness_branch_of_auxiliary_results, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D 𝒞 g hGSpec
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, hFirstTerm2, hKAddTwo, hLower⟩, ⟨k', hFirstTermPrime, hMulLe, hLeMulLeft⟩, st⟩ cP cQ => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace galoisConjugation_of_inputs := fun P => (galoisConjugation_of_inputs p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ fact_prime (by omega) (Witness.coe_add_le_add2 e.toTaggedSlotIndex)
  have h3 := K.hp.2
  simp only [pow_one] at galoisConjugation_of_inputs
  obtain ⟨τ', G⟩ := (exists_taggedIndex_pow h3 fn grp).1
  have bij := (output.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, strip_relation_map_frobenius hOrderAux bij 𝔞.ok⟩, rfl, rfl, ⟨_, map_sigma_mem (.inr rfl) hFirstTerm2, isWeightTriangular_map hKAddTwo e.σ.toRingHom,
    ?_⟩, ⟨_, map_sigma_mem (.inr rfl) hFirstTermPrime, isWeightTriangular_map hMulLe e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (galoisConjugation_of_inputs P P' cP).2.2.2.2 _ _ hLower
    rwa [Matrix.map_mul] at this
  · have := (galoisConjugation_of_inputs Q Q' cQ).2.2.2.2 _ _ hLeMulLeft
    rwa [Matrix.map_mul, lift_pair_map_frobenius] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, relation_of_limit, ma', hPLevel, hQWitness, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => mem_domain_of_inChart (inChart_of_onChart o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => mem_domain_of_inChart (inChart_of_onChart o.1))
  obtain ⟨b, ι, T⟩ := exists_field_construction2 h3 G (c.pow_left 2) relation_of_limit m
  obtain ⟨b', ι', T'⟩ := exists_field_construction2 h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, hPRelation, t1⟩ := exists_transferred_point G hOrderAux K T m hPLevel t
  obtain ⟨Q₂, a2, hQRelation, t2⟩ := exists_transferred_point G hOrderAux K T' m' hQWitness t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := degreeBlock hOrderAux fact_prime r.scale2.1
  rw [lift_pair_map_frobenius, ← mul_supported _ (pow_comp_of_semiconj q N)] at t2
  have ψ' := adjusted_degree_field_transfer h3 G fn hAux45 (c.pow_left 2) T T' (levelSet_mul_mem hQWitness (levelSet_inv_mem h3 hPLevel)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.hasActiveRole K r.of_boundedStrip.1 fun φ => map24 s (ty φ) (map_span_p_le s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, mul_supported _ s1, Matrix.map_mul (f := MvPowerSeries.map e.frobeniusOnValuationRing), Matrix.map_mul (f := MvPowerSeries.map e.frobeniusOnValuationRing),
    inv_map (bounded_det2 z), map_frobTwist q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((galoisConjugation_of_inputs P P' cP).1 _ _ hPRelation).1 e1, ((galoisConjugation_of_inputs Q Q' cQ).1 _ _ hQRelation).1 e2, T.m.2, T'.m.2, a1 ▸ levelSet_mul_mem m.1 hPLevel,
    a2 ▸ levelSet_mul_mem m'.1 hQWitness, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'

end PureShimura2.LatticeModel.Y
