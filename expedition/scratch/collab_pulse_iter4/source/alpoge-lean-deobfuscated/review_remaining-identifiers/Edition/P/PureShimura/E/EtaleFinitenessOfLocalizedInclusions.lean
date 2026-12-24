/- Reading edition
Transfers étaleness and finiteness from a localization away from a unit to subring
inclusions defined by surjective presentations, and shows integers and invertible naturals
lie in the constant lift.
-/

import P.PureShimura.T.ThetaCoordinateProjectionConsistency

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.DegreeProjectionAndEtale
open PureShimura2.normProduct CompatibleTransport Subring
open MatrixGroup (AuxiliaryBounds TorsionExponents Is)
open MatrixGroup.AuxiliaryBounds (iota_injective ext_iota ev_rho rho_mul_apply rho_rho_inv degree_mul4 extended_degree_pow homogeneous_rho homogeneous_algebraMap coeff_torusCoaction_homogeneous torusCoaction_homogeneous torusCoaction_eval_one eq_zero_of_ev eq_of_agree_on_eigenvectors IsTrivialOn)
open matrixSubring2 (Val)
open isBoundedMeasurable2 (GradingRep)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : Vec2 D.n ℝ}

section
open TensorProduct
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (p : A →+* A') (q : B →+* B')
  (c : g.comp p = q.comp f) (ex : ∀ (X : Type) [CommRing X] (u : A' →+* X) (v : B →+* X), u.comp p = v.comp f →
    ∃ w : B' →+* X, w.comp g = u ∧ w.comp q = v) (un : ∀ w : B' →+* B', w.comp g = g → w.comp q = q → w = .id _)
include c ex un
theorem push (h : f.Etale ∧ f.Finite) : g.Etale ∧ g.Finite := by
  let := f.toAlgebra; let := p.toAlgebra; let := g.toAlgebra; let := (g.comp p).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := h.1
  have : Module.Finite A B := h.2
  let l : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨q, fun a => (RingHom.congr_fun c a).symm⟩ fun _ _ => .all _ _
  have e : ∀ a b, l (a ⊗ₜ b) = g a * q b := fun _ _ => rfl
  obtain ⟨w, a, b⟩ := ex (A' ⊗[A] B) _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  replace a : ∀ x, w (g x) = x ⊗ₜ 1 := RingHom.congr_fun a
  replace b : ∀ x, w (q x) = 1 ⊗ₜ x := RingHom.congr_fun b
  let E : A' ⊗[A] B ≃ₐ[A'] B' := .ofBijective l ⟨Function.LeftInverse.injective (g := w) fun x => x.inductionOn (motive := fun x => w (l x) = x)
    (fun x y => by simp [e, a, b]) fun x y r s => by rw [map_add, map_add, r, s], Function.RightInverse.surjective (g := w)
    (RingHom.congr_fun (un (l.toRingHom.comp w) (RingHom.ext fun x => by simp [e, a]) (RingHom.ext fun x => by simp [e, b])))⟩
  exact ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩
theorem etale_finite_of_localization_at_unit {a : A} (i : IsUnit (p a)) (h : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) :
    g.Etale ∧ g.Finite := by
  have i' : IsUnit (q (f a)) := (RingHom.congr_fun c a : g _ = q _) ▸ i.map g
  have r : (Localization.awayMap f a).comp (algebraMap _ _) = (algebraMap _ _).comp f := RingHom.ext (AsympMonotone.T.awayMap_algebraMap f a)
  have r1 := IsLocalization.Away.lift_comp (S := Localization.Away a) a i
  have r2 := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) (f a) i'
  refine push (IsLocalization.Away.lift a i) (IsLocalization.Away.lift (f a) i') (IsLocalization.ringHom_ext (.powers a) ?_)
    (fun X _ u v k => ?_) (fun w u v => un w u (by rw [← r2, ← RingHom.comp_assoc, v])) h
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, r, r1, ← RingHom.comp_assoc, r2, c]
  · obtain ⟨w, b, b'⟩ := ex X u (v.comp (algebraMap _ _)) (by rw [RingHom.comp_assoc, ← r, ← RingHom.comp_assoc, ← k, RingHom.comp_assoc, r1])
    exact ⟨w, b, IsLocalization.ringHom_ext (.powers (f a)) (by rw [RingHom.comp_assoc, r2, b'])⟩
omit c ex un
theorem inclusion_etale_finite_of_presentation {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} (p : A →+* Z) (q : B →+* Y) (sp : Function.Surjective p)
    (sq : Function.Surjective q) (hZLeB : Z ≤ Y) (c : ∀ a, (q (f a)).1 = p a) (ker : ∀ (X : Type) [CommRing X] (w : B →+* X),
      (∀ a, p a = 1 → w (f a) = 1) → RingHom.ker q ≤ RingHom.ker w) (hz : h ∈ Z) (n : h ≠ 0) (e : S = awaySubring Z h hz) (e' : S' = awaySubring Y h (hZLeB hz))
    (l : S ≤ S') (xs2 : Z ≤ S) (hu : IsUnit (inclusion xs2 ⟨h, hz⟩)) {a : A} (i : IsUnit (((inclusion xs2).comp p) a))
    (E : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) : (inclusion l).Etale ∧ (inclusion l).Finite := by
  have hYLe : Y ≤ S' := e' ▸ le_awaySubring _
  let := (inclusion xs2).toAlgebra
  let := (inclusion hYLe).toAlgebra
  have := awaySubring_isLocalizationAway hz n e xs2
  have := awaySubring_isLocalizationAway _ n e' hYLe
  refine etale_finite_of_localization_at_unit _ ((inclusion hYLe).comp q) (RingHom.ext fun a => Subtype.ext (c a).symm) (fun X _ u w r => ?_) (fun w _ r =>
    IsLocalization.ringHom_ext (.powers (⟨h, hZLeB hz⟩ : Y)) (RingHom.ext (sq.forall.2 (RingHom.congr_fun r)))) i E
  replace r : ∀ a, u (inclusion xs2 (p a)) = w (f a) := RingHom.congr_fun r
  have k := ker X w fun a k => by rw [← r, k, map_one, map_one]
  obtain ⟨w₀, e₀⟩ : ∃ w₀ : Y →+* X, ∀ b, w₀ (q b) = w b := ⟨q.liftOfSurjective sq ⟨w, k⟩, q.liftOfRightInverse_comp_apply _ _ ⟨w, k⟩⟩
  have e₁ : ∀ a, w₀ (inclusion hZLeB a) = u (inclusion xs2 a) := sp.forall.2 fun a => by
    rw [r, ← e₀]; exact congrArg w₀ (Subtype.ext (c a).symm)
  obtain ⟨w₁, r'⟩ := exists_lift_awaySubring (hZLeB hz) n e' hYLe w₀ ((e₁ ⟨_, hz⟩ : w₀ ⟨_, hZLeB hz⟩ = _).symm ▸ hu.map u)
  exact ⟨w₁, IsLocalization.ringHom_ext (.powers (⟨h, hz⟩ : Z)) (RingHom.ext fun a => (RingHom.congr_fun r' (inclusion hZLeB a)).trans (e₁ a)),
    RingHom.ext fun b => (RingHom.congr_fun r' (q b)).trans (e₀ b)⟩
theorem inclusion_etale_finite_of_subring_image {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} {P Q : Subring A} (e : A →+* F) (le : P ≤ Q)
    (p : ∀ a, a ∈ Z ↔ ∃ b ∈ P, e b = a) (q : ∀ a, a ∈ Y ↔ ∃ b ∈ Q, e b = a) (hZLeB : Z ≤ Y) (ker : ∀ (X : Type) [CommRing X] (w : Q →+* X),
      (∀ a k, e a = 1 → w ⟨a, le k⟩ = 1) → ∀ b : Q, e b = 0 → w b = 0) (hz : h ∈ Z) (n : h ≠ 0) (r : S = awaySubring Z h hz)
    (r' : S' = awaySubring Y h (hZLeB hz)) (l : S ≤ S') (u : P →+* S) (v : ∀ a, (u a).1 = e a) {a : P} (i : IsUnit (u a))
    (E : (Localization.awayMap (inclusion le) a).Etale ∧ (Localization.awayMap (inclusion le) a).Finite) :
    (inclusion l).Etale ∧ (inclusion l).Finite :=
  inclusion_etale_finite_of_presentation (e.restrict P Z fun a k => (p _).2 ⟨a, k, rfl⟩) (e.restrict Q Y fun a k => (q _).2 ⟨a, k, rfl⟩)
    (fun a => let ⟨b, k, w⟩ := (p _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) (fun a => let ⟨b, k, w⟩ := (q _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) hZLeB
    (fun _ => rfl) (fun X _ w k b c => ker X w (fun a c c' => k ⟨a, c⟩ (Subtype.ext c')) b (congrArg Subtype.val c)) hz n r r' l
    (r ▸ le_awaySubring _) (.of_mul_eq_one ⟨_, r ▸ inv_mem_awaySubring hz⟩ (Subtype.ext (mul_inv_cancel₀ n))) ((congrArg IsUnit (Subtype.ext (v a))).mp i) E
end
open MvPolynomial NumberField
theorem integer_mem_constantLift2 (h : ∀ (a : 𝓞 K) (c : AlgNumbers), c.1 = (a : K) → W.κ a = algebraMap _ _ c) (a : 𝓞 K) : W.κ a ∈ constantLift W.F V.toSubring := by
  have k : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  obtain ⟨w, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (k.tower_top (A := V))
  rw [h a ⟨_, mem_algebraicClosure_iff'.2 k.tower_top⟩ rfl]
  exact algebraMap_mem5 ((congrArg (· ∈ V) r).mp w.2)
theorem commute_inv {N : ℕ} (n : V.valuation N = 1) : (N : W.F)⁻¹ ∈ constantLift W.F V.toSubring :=
  ⟨(N : AlgNumbers)⁻¹, (V.valuation_le_one_iff _).1 (by simp [n]), by simp⟩
theorem prod_pow_eq (c : m.κ →₀ ℕ) : (∏ l ∈ c.support, (⟨_, m.z_mem2 V l⟩ : m.A V ⊤) ^ c l).1 = m.generatorMonomial c := by simp; rfl
theorem map_eq_zero_of_dehomogenization_zero (h : normalized ψ (m.z (ε.symm i)) e) {X : Type} [CommRing X] (w : m.B V A →+* X) (k) (r : w ⟨m.z (ε.symm i), k⟩ = 1)
    (b : m.B V A) (u : e b = 0) : w b = 0 := by
  obtain ⟨N, b', d, r'⟩ := exists_homogeneous_rep (fun _ => MatrixGroup.AuxiliaryBounds.termModel.coeff_torusConjugate_mem_B) ⟨_, k⟩ (m.hOneLeZ2 _) b
  obtain rfl : b' = 0 := Subtype.ext (iota_injective (((h.iff d).2 ((r' _ (e.comp (Subring.subtype _)) (h.one2 (m.hOneLeZ2 _))).trans u)).symm.trans (by simp)))
  rw [← r' _ w r, map_zero]
theorem intervalProjection2 (t : Compat o m ε W ψ) {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (fin : ProjectionConclusion (FieldOfDefinition.fin (W := W) (H := H) (N := N)))
    (gen : ProjectionConclusion (FieldOfDefinition.gen (W := W) (H := H) (N := N))) (v : IsPositiveMultipleOfThree M) (n : V.valuation N = 1) (L : GradingRep (D' := D) o 1 M A) (E : m.EtaleIdentityChart V A) :
    W.EtaleIdentityChart V.toSubring M := fun j => by
  obtain ⟨g1, g2, -, T₀, hT, coordWeight⟩ := gen j
  obtain ⟨le, E⟩ := E
  have sl : ∀ {S}, W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
    intro S
    rw [g1, closure_le]
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have s0 := sl.1 le_rfl
  generalize W.i j = i at *
  have coordWeight : ∀ l, l = i ∨ l ∈ T₀ → X l ∣ W.U j := fun l k => k.elim (fun k => k ▸ (dvd_mul_right _ _).trans coordWeight) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans coordWeight
  obtain ⟨e, h⟩ := exists_normalized_hom (i := i) t fun k => let ⟨_, u⟩ := coordWeight _ (.inl rfl); g2 (by simp [CompatibleTransport.h, u, k])
  have hLiftLe : constantLift W.F V.toSubring ≤ W.Z V.toSubring i := le_sup_left
  have hKappaMem : ∀ a, W.κ a ∈ W.Z V.toSubring i := fun a => hLiftLe (integer_mem_constantLift2 fin.2.2.2 a)
  have hz : W.h i j 1 ∈ W.Z V.toSubring i := eval_mem_of_coeffs_mem hKappaMem ratio_mem_chartSubring _
  have hZLeB : W.Z V.toSubring i ≤ W.B V.toSubring M i := fun a u => let ⟨_, f, p, _, r⟩ := exists_homogeneous_preimage_Z t h u; r ▸ dehomog_mem_B t h v L f (le p)
  have xs2 : W.Z V.toSubring i ≤ W.S j ⊔ constantLift W.F V.toSubring := chartSubring_le le_sup_right fun l => le_sup_left (a := W.S j) (s0.1.2 l)
  have hSLe : W.S j ≤ awaySubring _ _ hz := sl.2 ⟨⟨fun a => le_awaySubring _ (hKappaMem a), fun l => le_awaySubring _ (ratio_mem_chartSubring l)⟩,
    le_awaySubring _ (hLiftLe (commute_inv n)), inv_mem_awaySubring _⟩
  have e1 := le_antisymm (sup_le hSLe (hLiftLe.trans (le_awaySubring hz))) (awaySubring_le _ g2 xs2 (le_sup_left (a := W.S j) s0.2.2))
  have e2 := le_antisymm (sup_le (fun _ k => (hSLe k).imp fun _ => @hZLeB _) (le_awaySubring (hZLeB hz)))
    (awaySubring_le _ g2 le_sup_right (le_sup_left (a := W.S j) s0.2.2))
  obtain ⟨p, hpCoe⟩ : ∃ p : m.A V ⊤ →+* ↥(W.S j ⊔ constantLift W.F V.toSubring), ∀ a, (p a).1 = e a :=
    ⟨e.restrict _ _ fun a k => xs2 (dehomog_mem_Z t h a k), fun _ => rfl⟩
  obtain ⟨c, k, u⟩ := ratIndicator t hT i (m.A V ⊤).subtype Subtype.val_injective (⟨_, m.z_mem2 V ·⟩) (fun _ => rfl) p fun l k => by
    obtain ⟨P, r⟩ := coordWeight l k
    refine .of_mul_eq_one ⟨_, mul_mem (xs2 (eval_mem_of_coeffs_mem hKappaMem ratio_mem_chartSubring P)) (le_sup_left (a := W.S j) s0.2.2)⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, hpCoe, dehomog_coord_eq t h, ← mul_assoc, Subring.coe_one, mul_inv_eq_one₀ g2, CompatibleTransport.h, r, eval₂_mul, eval₂_X]; rfl
  refine ⟨sup_le_sup_left (hLiftLe.trans hZLeB) _, inclusion_etale_finite_of_subring_image e le
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := exists_homogeneous_preimage_Z t h k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ dehomog_mem_Z t h f b⟩)
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := exists_homogeneous_preimage_B t h v L k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ dehomog_mem_B t h v L f b⟩) hZLeB
    (fun X _ w r => map_eq_zero_of_dehomogenization_zero h w _ (r _ (m.z_mem2 V _) (h.one2 (m.hOneLeZ2 _)))) hz g2 e1 e2 _ p hpCoe ?_ (E c k _ (prod_pow_eq c))⟩
  rw [map_prod]
  exact IsUnit.prod_iff.2 fun l k => by rw [map_pow]; exact (u l k).pow _
theorem etale_reduction_and_chart_transfer : EtaleReductionAndChartTransfer := fun _ _ _ _ _ o _ _ _ _ _ H N t fin gen =>
  ⟨fun M v => let ⟨_, L⟩ := exists_gradingRep o M; intervalProjection2 (V := ⊤) (H := H) t fin gen v (((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1
    (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fin.2.2.1.ne'))))) L (level_group_properties t.is.1 v L).etale_chart_of_tame_assumption,
    fun _ _ _ => intervalProjection2 (H := H) t fin gen⟩

end PureShimura2.extendLie.DegreeProjectionAndEtale
