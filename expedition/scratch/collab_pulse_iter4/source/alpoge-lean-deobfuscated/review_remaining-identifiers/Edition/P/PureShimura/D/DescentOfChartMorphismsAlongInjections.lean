/- Reading edition
Shows a homogeneous chart morphism relation descends along an injective ring homomorphism
when the matrix is a unit and derivations are compatible.
-/

import P.PureShimura.R.RingHomTransportOfDerivationData
import P.PureShimura.S.SubringChartsAndValueCompatibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.PadicChartDescent
open Matrix PureShimura2.normProduct CompatibleTransport Filter Topology
open matrixSubring2 (isChartPlace IsCompatibleGauge EquivariantBasisChanges natSmulCancels UniformResiduesBelowDepth continuous_ad FrameChartExistence frameTransitionCompatibility)
theorem morphism_descends_along_injective {A A' B F : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing F] {N n : ℕ} {P : isChartPlace A N n} {P' : isChartPlace A' N n}
    {φ : A →+* B} {φ' : A' →+* B} (ψ : B →+* F) (i : Function.Injective ψ) {d d'} {c : SquareMatrix N B} (u : IsUnit c)
    (e : ∀ k b, ψ (d k b) = d' k (ψ b)) (h : P.IsTransition (ψ.comp φ) P' (ψ.comp φ') d' (c.map ψ)) : P.IsTransition φ P' φ' d c := by
  have ad : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := fun x => map_sum_smul_matrix ψ x fun i => (P'.c i).map φ'
  refine ⟨fun k => ⟨fun a => i ((e _ _).trans ((h.ext k).1 a)), fun a => i ((e _ _).trans (((h.ext k).2 a).trans (by simp [e])))⟩,
    ⟨u, fun x => Matrix.map_injective i ?_⟩, i.comp_left ?_, fun k => Matrix.map_injective i ?_, Matrix.map_injective i ?_⟩ <;>
    beta_reduce
  · rw [Matrix.map_mul, Matrix.map_mul, ad, map_mulVec_comp7, ← h.lie.2]
    exact congrArg _ (map_sum_smul_matrix ψ x fun i => (P.c i).map φ)
  · rw [map_mulVec_comp7, ad, show ψ ∘ (_ - _) = ψ ∘ _ - ψ ∘ _ from funext fun _ => map_sub ψ _ _, map_mulVec_comp7]
    exact h.projection_relation
  · rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, isChartPlace.localPairing, map_sum_smul_matrix,
      show (c.map (d k)).map ψ = (c.map ψ).map (d' k) from Matrix.ext fun _ _ => e _ _]
    simp only [e]
    exact h.flat k
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact h.jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e _ _).symm))

theorem exists_congruence_elt_of_activity (de : existsWeightZeroQuotient) (hBridgeInput : EtaleCoordinateProperties) (cl : UniversalLiftExists) (co : FrameChartExistence) (hReduction42 : frameTransitionCompatibility) : chartMorphismUniqueness := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h M' R' _ δ' b ι' hLift h'
  refine ⟨((cl p _ _ _ Fact.out δ'.inducedMap).2 _ ι' h'.cp).2.2.2.2.1 _ _ a.torsion_bound_of_projection_inputs, fun η e => ?_⟩
  have e' : ∀ r, η (ι' r) = ι (hLift r) := DFunLike.congr_fun e
  obtain ⟨d', a', b'⟩ := base_proof δ' de co A
  have c' : ∀ d, natSmulCancels (W.P δ'.j) ((ι.comp hLift).comp δ'.φ) (δ'.g.map (ι.comp hLift)) d (∑ j, d (η (b.t j)) • fun c => η (b.A j c)) :=
    fun d => (b'.cn _ _ _).2 (Finset.sum_congr rfl fun j _ => by simp only [(h'.t j).1, (b'.coeffs_and_derivations h' j).1, Function.comp_def, e']; rfl)
  have ex : ∀ x : a.R →+* v.V, (x.comp η).comp ι' = (x.comp ι).comp hLift := fun x => congrArg x.comp e
  refine ⟨fun α ⟨⟨d, k⟩, m1, hPairProp⟩ => ?_, fun ⟨j, g, q⟩ w => ?_⟩
  · choose m0 m1 using m1
    let φ' : W.S δ'.j →+* δ.S := ((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ.S fun x => m0 ⟨x, δ'.hModLoc.le x.2⟩
    have f : (ι.comp hLift).comp δ'.φ = (ι.comp δ.lam).comp φ' := RingHom.ext fun x => congrArg ι (m1 ⟨x, δ'.hModLoc.le x.2⟩)
    obtain ⟨⟨d₁, u₁⟩, k₁⟩ := de _ _ _ (GaussianFiltrationData.intervalProjection2 hBridgeInput A δ).2.2
    obtain ⟨r1, r2⟩ := A.hk δ.j δ'.j d α k
    let c : SquareMatrix s.N δ.S := of fun x y => ⟨_, (hPairProp x y).2⟩
    have u : IsUnit c := .of_mul_eq_one (of fun x y => ⟨_, (hPairProp x y).1⟩) (Matrix.map_injective δ.S.subtype_injective
      (Matrix.map_mul.trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 r1.lie.1)).trans (map_one δ.S.subtype.mapMatrix).symm)))
    have g := parameter_input_map ι δ.iso.1
    have g' := parameter_input_map (ι.comp hLift) δ'.iso.1
    rw [f] at g' c'
    have gi := (isUnit_iff_isUnit_det _).1 g.1
    obtain ⟨hOneLeIOne, hThreeLePow, hOneLeCo⟩ := hReduction42 s _ _ _ _ _ _ _ φ' d₁ c (ι.comp δ.lam) _ _ (uniformResidues_map (ι.comp δ.φ) (A.intervalProjection2 δ.j).2.2.1)
      (morphism_descends_along_injective δ.S.subtype δ.S.subtype_injective u (fun i x => (((k₁ d₁ u₁).2 _ _ _ (isTwistedDerivation_comp δ.S.subtype (W.d δ.j i)) x).trans (by
        have : ∀ j, W.d δ.j i ((W.P δ.j).t j).1 = if i = j then 1 else 0 := fun j => by
          rw [← (A.intervalProjection2 δ.j).2.2.2.1, ((A.intervalProjection2 δ.j).2.1.dt i j).1, apply_ite Subtype.val]; rfl
        simp [this])).symm) r1) g g'
    refine ⟨((g'.1.mul (u.map (ι.comp δ.lam).mapMatrix)).mul (isUnit_nonsing_inv_iff.2 g.1)).unit,
      fun i => hOneLeCo _ _ _ (h.t i).2 (c' _) ((k₁ d₁ u₁).2 _ _ _ (isTwistedDerivation_comp (ι.comp δ.lam) (a.d i))), hOneLeIOne, hThreeLePow, fun x y E n => ?_⟩
    obtain ⟨t, rfl⟩ := (h.on x y E).1 n
    have t' : δ'.FieldInequalityAt ((x.comp η).comp ι') (translateWitt α y) := fun z => (A.pull d α k y t.mem_hom_iff_intertwines _ _).1
      ((congrArg (fun r => W.consistentBlockSum y (W.π α z) (x r)) ((e' _).trans (congrArg ι (m1 z)))).mpr (t ⟨_, m0 z⟩))
    obtain ⟨c₀, s1, s2⟩ := r2 y t.mem_hom_iff_intertwines (δ.hModLoc.le.trans t.le) (δ'.hModLoc.le.trans t'.le)
    refine ⟨_, _, n, (h'.on _ _ _).2 ⟨t', rfl⟩, ?_⟩
    rw [Nat.cast_one, one_smul, Matrix.mul_assoc, s2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex,
      show c₀ = (c.map (ι.comp δ.lam)).map (flattenMatrix v x) from Matrix.ext fun i j => (s1 i j).model_hom_ext_of_projection (t (c i j))]
    have := congrArg (·.map (flattenMatrix v x)) (nonsing_inv_mul_cancel_right _ (δ'.g.map (ι.comp hLift) * c.map (ι.comp δ.lam)) gi)
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul (L := δ'.g.map (ι.comp hLift))] at this
    exact congrArg (· * W.E δ.j y) this.symm
  · obtain ⟨j', S', hRankBound, hSPrime2, alphaVal, g', hClass, generalType_adjoin_iff, newPoint⟩ := δ'
    obtain rfl : j' = δ.j := j
    have t : ∀ i, η (b.t i) = a.t i := fun i => by rw [(h'.t i).1, (h.t i).1, e', q]
    have k : ∀ i, a.A i = ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c) := fun i =>
      ((co s _ _ _ _ (A.intervalProjection2 δ.j).2.1 (uniformResidues_map (ι.comp δ.φ) (A.intervalProjection2 δ.j).2.2.1) _ (parameter_input_map ι δ.iso.1)).1 _ (h.t i).2.1).unique (h.t i).2 (by
        rw [← g, show ι.comp (δ.lam.comp _) = (ι.comp hLift).comp (alphaVal.comp (Subring.inclusion hRankBound.le)) from
          RingHom.ext fun x => congrArg ι (q x).symm]
        exact c' (a.d i))
    refine ⟨fun i => ⟨t i, fun c => by rw [k i]; simp only [t, a.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩, fun i => ?_, fun c c' z => one_apply_ne fun y => (y ▸ z).false,
      fun x => by simp, fun x y E n => ⟨E, E, n, ?_, by rw [complexCast_one]; simp [Matrix.map_one]⟩⟩
    · rw [← k, Units.val_one, one_mul, mul_one, add_eq_right]
      ext x y
      simp [one_apply, apply_ite (a.d i)]
    · obtain ⟨t, rfl⟩ := (h.on x y E).1 n
      rw [translate_one, h'.on, ex]
      exact ⟨w _ _ t, congrArg (fun g => Matrix.map g _ * _) g.symm⟩

end PureShimura2.extendLie.PadicChartDescent
