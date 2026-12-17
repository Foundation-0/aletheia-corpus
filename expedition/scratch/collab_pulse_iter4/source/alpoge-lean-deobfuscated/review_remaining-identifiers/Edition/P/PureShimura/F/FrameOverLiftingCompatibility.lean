/- Reading edition
Proves frames determine rational conjugators uniquely, that an over relation yields a
lattice automorphism which is weight lower triangular, and lifts points between congruence
levels coprime to p.
-/

import P.PureShimura.L.LevelDefinabilityAndIntegralCosets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A MvPowerSeries IsLocalRing
open TriBits (map_ringHom2 nonsing_inv bounded_det2 bounded_mul4 isLatticeAutomorphism_one isWeightTriangular_map isWeightTriangular_mul inv10 inv_map pScaling_map)
open Witness hiding lattice_automorphism_top
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p N M L : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {P Q U U' : CoordinateFamily e} {h : SquareMatrix e.s.N e.K} {r : IsRegularCoweight e.toLoc}
  {G k k' : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} {c c' : GaussianRayAgreement e.w 𝒞 e.s 3} {y : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ} {F F' : EnvironmentMatrix e}
theorem eq_of_frame_mul_eq (hSourceSlot : E.SourceSlot D) (f : normProduct.Frame e.s y F) (q : F * ratMatrixToComplex α = F * ratMatrixToComplex β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (hSourceSlot (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.complexify_mulVec2, ← L.ad_complexify]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, PureShimura2.permutationTags, countable_algebraicClosure_rat, mul_sub, sub_eq_zero] using congrFun₂ q a j : PureShimura2.permutationTags _ = 0) l)) i)
theorem over_gives_aut_and_lowerTriangular {a : GaussianRayAgreement e.w 𝒞 e.s L} {η g} (o : normProduct.Over a c η g α) : isLatticeAutomorphism e.H ⊤ g.1 ∧ isWeightTriangular e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.On2 x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.On2 x' y F) ∧ RingHom.comp x' η = x ∧ normProduct.Over a c η g 1 :=
  e.approxData.exists_lift_over 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (admissible_one2 (Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using q))) (mem_domain_of_inChart (inChart_of_onChart o)) ((rational_action_one y).symm ▸ o)
theorem gatherAt (h3 : 3 < p) (q : M.Coprime p) {a : GaussianRayAgreement e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : IntegralChangeOfBasis P U) (hPLevel : P.a ∈ levelCongruenceSet D p 3)
    (localDataAux : U.a ∈ levelCongruenceSet D p 3) (hOnStart : a.On2 x₀ P.y F₀) (o : a.On2 x y F₁) (n : ResiduallyEqual x₀ x) (s : c.On2 z y F) (s' : c.On2 z U.y F') :
    ∃ γ ∈ D.level2 3, U.y = translateWitt (castMap2 γ) y ∧ F' * ratMatrixToComplex (castMap2 γ) = F ∧ congruentModAwayFromP (3 * M) (auxWidth p (castMap2 γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := coherent_of_rel h3 u HeckeRelated.refl2 HeckeRelated.refl2 hPLevel localDataAux M
    (Nat.pos_of_ne_zero fun z => (fact_prime (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (mulVec_castInt_eq _ _).symm, (complexCast_castInt γ).symm ▸ w, sameValueAt_trans (congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet hPLevel)
    (pairModel_property e q g g' (chartClose_trans_of_coprime e q (chartClose_action_of_congruence e q g (subFamily_of_residue_eq hOnStart o n)) (chartClose_symm (v ▸ v'))))) w'⟩
variable (E : StructuralHypotheses e) (hOrderAux : PowerSeriesLiftProperties) {frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension} (hLocal42 : holdsAtLocal frobenius_power_series_extension e.toLoc) {fdDatum : isogenyCompatibleStructures} (fd : baseCase fdDatum e)
include E hOrderAux hLocal42 fd
theorem dropUnit {a : GaussianRayAgreement e.w 𝒞 e.s (3 * M)} (relation_of_limit : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : normProduct.Over a c η g 1) (u : IsUnit h.det)
    (wn : HasIndexFactorization p e.H e.μ ⊤ G) (t : LiesOverIdeal c r P h G f k) (t' : LiesOverIdeal a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := hOrderAux p 1 _ _ fact_prime E.wittProperty (hLocW E)
  have l := z.2.1 _ r.scale2.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (bounded_det2 (map_ringHom2 (over_gives_aut_and_lowerTriangular o).1 f'))).symm⟩
  obtain ⟨φ', l', hPhiPrime, hLevelPrime, G₂, hGroupSpec, hGroupAux2⟩ := ((fd _ _ a relation_of_limit c m η g 1 1 (Nat.coprime_one_left p) absoluteHeight_self o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, hGroupAux⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := on_transport_along_over E.monic_relation_bound (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, onChart_matrix_unique E.monic_relation_bound dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * netParams e (k.map constantCoeff) * netParams e ((g.1.map f').map constantCoeff) = h * netParams e ((k₁ * g.1.map f').map constantCoeff) :=
    injective12 ((map_mul _ _ _).trans (left_cancel_of_onChart s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have hCancelRight := (map_ringHom2 (map_ringHom2 (over_gives_aut_and_lowerTriangular o).1 f') constantCoeff).1.1.mul_right_cancel (castToField_injective (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := permutationTags hOrderAux fact_prime r.scale2.1
  have one := (E.K ⊤).one2 (selectedChart_withinBounds e m l₀) E.posDef_succ_smul_sub_of_form_le (constantCoeff.comp f)
  have := (hLocal42 ⊤ _ _ _ (selectedChart_withinBounds e m l₀) _ _ _ r.φ₁ _ _ G _ r.scale2.1 (isReduced_quotient E hOrderAux) (uniformization_map2 a3 _ v) wn (map_ringHom2 a1 _) (map14 hGroupAux _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨hPhiPrime, hLevelPrime, ⟨G₂, crystal_condition_indep_of_lift e (E.K ⊤) m l' l₀ z.2.2.1 l hGroupSpec, hGroupAux2⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans hCancelRight.symm⟩ ⟨a1, a2, ⟨G₁, a3, hGroupAux⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem lift_step {rcDatum : forwardStepIntegrality} (rc : baseCase rcDatum e) {main_of_components5 : congruenceLiftsToTubes} (reflection_self : baseCase main_of_components5 e) {exists_poincare_approximants : congruenceBaseChangeInvariance} (selectByKeyOrder : baseCase exists_poincare_approximants e) (ψ : LocalHypotheses e) (𝔟 : firstCoordsSubmodule r N)
    (q : M.Coprime p) (st : 𝔟.HasLocalProductExpansion P Q) (hPLevel : P.a ∈ levelCongruenceSet D p 3) (hIndependentAux2 : Q.a ∈ levelCongruenceSet D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (frobTwist r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : LiesOverIdeal c r P 𝔟.h 𝔟.G f k) (t' : LiesOverIdeal c' r Q (e.iteratedTwist 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (hChartExp : r.AdmissibleTwist ⊤ j (frobTwist r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : FormalCoordinateData 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : isChartPlace p (Ideal.span {u}) π) {x Y}
    (hFinMod : AsympMonotone (Ideal.span {π}) (i.comp f') x) (ty : isParallelTransport c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : isWeightTriangular e.H e.μ (Y * (k'⁻¹ * frobTwist r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.consistentBlockSum d s ev)
    (n : AsympMonotone (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (hPU : IntegralChangeOfBasis P U) (rulesUPrime : IntegralChangeOfBasis Q U')
    (localDataAux : U.a ∈ levelCongruenceSet D p 3) (hSecondInput3 : U'.a ∈ levelCongruenceSet D p 3) (o : c.On2 (ev.comp (i.comp f)) U.y F) (o' : c'.On2 (ev.comp x) U'.y F') :
    ∃ α, IsBoundedIsogeny D D (p ^ (2 * N)) α ∧ U'.y = translateWitt α U.y ∧ congruentModAwayFromP (3 * M ^ 2) (auxWidth p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * ratMatrixToComplex α) = intCast_mulVec_eq e ((Y * (k'⁻¹ * frobTwist r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.monic_relation_bound
  have hCoprimeSq := q.pow_left 2
  have un : ∀ {P : CoordinateFamily e} {h b}, Frame2 P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ hEq10 w.1)
  obtain ⟨a, relation_of_limit, _, η, g, ⟨_, s1⟩, s2, hLiftSpec⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', hLiftPrimeSpec⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, hComparison⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) hPLevel hIndependentAux2 a relation_of_limit a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := dropUnit E hOrderAux hLocal42 fd relation_of_limit m hLiftSpec (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := dropUnit E hOrderAux hLocal42 fd ma' m' hLiftPrimeSpec (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', hXPrimeSpec, hYPrimeSpec⟩ := reflection_self r ψ _ hCoprimeSq a relation_of_limit a' ma' N _ _ _ _ _ _ j d hComparison pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) hChartExp le i u π hi hu hπ
  have hBaseChange := fun {A : Type} [CommRing A] (x : a.R →+* A) => map_ringHom2 (over_gives_aut_and_lowerTriangular hLiftSpec).1 x
  have hBaseChangePrime := fun {A : Type} [CommRing A] (x : a'.R →+* A) => map_ringHom2 (over_gives_aut_and_lowerTriangular hLiftPrimeSpec).1 x
  have f1 := (((selectByKeyOrder _ N a relation_of_limit a' ma' _ _ _ _ _ _).2 hXPrimeSpec).2.1 r.of_boundedStrip.1).2
  have hIndexSpec := det_regular_of_upper pd.1 (upper_map pr.up i)
  generalize frobTwist r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 hYPrimeSpec
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← inv_map (bounded_det2 (over_gives_aut_and_lowerTriangular hLiftPrimeSpec).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, mul_inv3 (hBaseChange _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := model_hom_ext_of_projection (E.K ⊤) (selectedChart_withinBounds e m' l) pd hFinMod (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) absoluteHeight_self hLiftPrimeSpec _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ isWeightTriangular_mul (isWeightTriangular_mul (isWeightTriangular_map (over_gives_aut_and_lowerTriangular hLiftPrimeSpec).2 _) fun a b l => Subtype.ext (f1 a b l)) (inv10 (isWeightTriangular_map (over_gives_aut_and_lowerTriangular hLiftSpec).2 _) (bounded_det2 (hBaseChange _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((bounded_det2 (map_ringHom2 (nonsing_inv a2) i)).isRegular.mul hIndexSpec).mul (bounded_det2 (map_ringHom2 a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := hYPrimeSpec s ev v
  obtain ⟨γ, g1, hGammaY, hGammaBound, c1⟩ := gatherAt h3 hCoprimeSq hPU hPLevel localDataAux s1 o₁ (close_reductions_iff.1 (valuation_sub_lt_one_of_congr v.1 fun w => n (f₁ w))) (on_transport_along_over h3 (Dvd.intro _ rfl) hLiftSpec o₁) o
  obtain ⟨γ', g2, y2, hGammaPrimeBound, c2⟩ := gatherAt h3 hCoprimeSq rulesUPrime hIndependentAux2 hSecondInput3 s1' o₂ (close_reductions_iff.1 (valuation_sub_lt_one_of_congr v.1 (congMod_trans (fun w => n (f₂ w)) (comp7 ev md' n'))))
    (on_transport_along_over h3 (Dvd.intro _ rfl) hLiftPrimeSpec o₂) o'
  have hGammaImageMem := height_of_mem_congruence g1
  refine ⟨castMap2 γ' * (α * (castMap2 γ)⁻¹), by simpa using isogeny_trans (height_of_mem_congruence g2) (isogeny_trans hk (admissible_inv hGammaImageMem)),
    by rw [y2, hGammaY, ← rational_action_mul, ← rational_action_mul, Matrix.mul_assoc, Matrix.mul_assoc, admissible_inv_mul hGammaImageMem, Matrix.mul_one], ?_, ?_⟩
  · have hInvGamma := congruentMod_mul_left (fun _ => entry_bound_one_castInt γ⁻¹) (sameValueAt_symm c1)
    have hPrimeTransfer := congr_mul_right (fun _ => entry_bound_one_of_mem_levelSet hPLevel) cg
    rw [action_inv_mul_cancel] at hInvGamma
    rw [mul_assoc, gen_inv_mul h3 hPLevel.1, mul_one] at hPrimeTransfer
    rw [adelic_map_mul, adelic_map_mul, castGL_inv, mul_assoc, mul_assoc]
    exact sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_castInt γ') (sameValueAt_trans (congruentMod_mul_left (fun b => (congruentMod_iff_entry_bounds.1 cg b).entry_bound_one_of_close (norm_natCast_le_one5 b _)
      (entry_bound_one_of_mem_levelSet (levelSet_mul_mem hIndependentAux2 (levelSet_inv_mem h3 hPLevel)))) hInvGamma) hPrimeTransfer)) c2
  rw [e1, ← Matrix.mul_one F, ← ratMatrix_mul_inv_of_isogeny hGammaImageMem, ← Matrix.mul_assoc F, hGammaBound, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc F', hGammaPrimeBound, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (intCast_mulVec_eq e _), ← Matrix.mul_assoc (intCast_mulVec_eq e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = intCast_mulVec_eq e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det2 (hBaseChange _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end PureShimura2.LatticeModel.Y
