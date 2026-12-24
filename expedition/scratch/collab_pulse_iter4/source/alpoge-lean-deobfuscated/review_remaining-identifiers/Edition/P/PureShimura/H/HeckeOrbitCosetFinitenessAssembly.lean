/- Reading edition
Shows congruence translates preserve the specialization relation up to a scalar factor,
and combines finite coset representatives and matrix cancellation results to assemble the
leaf pullback statement.
-/

import P.PureShimura.A.AmalgamatedChartRingsForHeckePairs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ExtendStep
open Matrix NumberField PureShimura2.normProduct CompatibleTransport pointAtSix
open Subring (inclusion)

theorem ringHom_congr_apply {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : f = g) (a : A) : f a = g a := RingHom.congr_fun h a
theorem finite_coset_reps (hKindsBound : heckeOperatorAxioms) {D : Datum2} {d L : ℕ} (𝓗 : Set (SquareMatrix D.n ℚ)) (h : ∀ α ∈ 𝓗, IsBoundedIsogeny D D d α) (l : IsPositiveMultipleOfThree L) : ∃ (I : Type) (_ : Finite I)
    (α : I → SquareMatrix D.n ℚ), (∀ i, α i ∈ 𝓗) ∧ ∀ β ∈ 𝓗, ∃ i, ∃ γ ∈ D.level2 L, β = queryKey γ.1 * α i := by
  obtain ⟨𝒮, k⟩ := (hKindsBound D).2.2.1 d L l
  choose α a γ b c using fun i : {β : 𝒮 // ∃ α ∈ 𝓗, ∃ γ ∈ D.level2 L, α = queryKey γ.1 * β} => i.2
  refine ⟨_, inferInstance, α, a, fun β m => ?_⟩
  obtain ⟨β₀, u, g, w, e⟩ := k β (h β m)
  exact ⟨⟨⟨β₀, u⟩, β, m, g, w, e⟩, _, mul_mem w (inv_mem (b _)), by rw [c, ← mul_assoc, ← cast_mul_val, inv_mul_cancel_right]; exact e⟩
theorem exists_root_of_pow_eq {n : ℕ} (h : n ≠ 0) (V : ValuationSubring ℂ) : ∃ (ζ : V) (ω : AlgNumbers), IsPrimitiveRoot ζ n ∧ ω.1 = ζ :=
  have k := Complex.isPrimitiveRoot_exp n h
  have i := k.isIntegral h.bot_lt
  ⟨⟨_, AsympMonotone.T.mem_valuation_subring_of_integral3 (R := ℤ) i V fun n => by simp⟩, ⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩,
    .of_map_of_injective (f := V.subtype) k Subtype.val_injective, rfl⟩
theorem relation_of_congruence_translate {p L : ℕ} [Fact p.Prime] {v : Place2 p} {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {a : GaussianRayAgreement v C s L} {γ x y E} (g : γ ∈ D.level2 L)
    (h : a.On2 x (act2 γ y) E) : a.On2 x y (E * ratMatrixToComplex (queryKey γ.1)) :=
  ((a.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, by rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply], by
    rw [← complexCast_intCast, Matrix.mul_assoc, ← complexCast_mul, ← cast_mul_val, mul_inv_cancel, Units.val_one, cast_one2, complexCast_one, Matrix.mul_one]⟩
section
variable {N m : ℕ} {a b c d : SquareMatrix N ℂ} {r : ℂ} {E E' : Matrix (Fin N) (Fin m) ℂ} {q : SquareMatrix m ℂ}
theorem smul_mul_rearrange (h : r • (a * b) = c * d) (t : E' * q = b * E) : r • (a * E' * q) = c * (d * E) := by
  rw [Matrix.mul_assoc, t, ← Matrix.mul_assoc, ← Matrix.smul_mul, h, Matrix.mul_assoc]
theorem mul_right_cancel_of_rank (h : E.rank = N) (t : a * E = b * E) : a = b := by
  obtain ⟨X, h⟩ := exists_right_inverse_of_rank h
  rw [← mul_one a, ← h, ← Matrix.mul_assoc, t, Matrix.mul_assoc, h, mul_one]
end

theorem hPowerLower2 (pushout_with_derivations_exists : PushoutProperties) (shiftDerivation : existsWeightZeroQuotient) (etale_coordinate_ring_properties : EtaleCoordinateProperties) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hKindsBound : heckeOperatorAxioms) (sigma_equivariant : transferAcrossDomain) (pt : MixedArithmeticStatement) (reg : GramDeterminantAndGenerationBounds) (commute_conj_iff : galoisConjugationCompatibility) (theorem_of_points_transfer : projectiveValuationBound)
    (sat : ChartAdmissibilityStatement) : growthStatement := fun D C s K W _ H N A p _ v P _ _ M _ a ⟨R, _, δ, ι, h⟩ a' ⟨R', _, δ', ι', h'⟩ e o α₀ => by
  obtain ⟨I, _, α, hα, rep⟩ := finite_coset_reps hKindsBound (SchemeClass v D (3 * M) e o α₀) (fun _ m => m.1) δ.hModLoc.exists_finite_valuation_conditions.1
  obtain ⟨_, _, un, q, hq, hPn⟩ := chart2 A P torsion_bound_of_projection_inputs sat h
  obtain ⟨_, _, -, q', hqPrime, pn'⟩ := chart2 A P torsion_bound_of_projection_inputs sat h'
  have cn := Nat.Coprime.mul_left hq hqPrime
  have n0 : q * q' ≠ 0 := fun z => P.pr.1.ne_one (by simpa [z] using cn)
  have p0 : ∀ (F : Type) [Field F] [CharZero F], IsUnit (p : F) := fun F _ _ => .mk0 _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)
  obtain ⟨ζ, ω, hDivides2, hω⟩ := exists_root_of_pow_eq n0 v.V
  have hOmegaPow : ω ^ (q * q') = 1 := Subtype.ext ((congrArg (· ^ _) hω).trans (congrArg Subtype.val hDivides2.pow_eq_one))
  obtain ⟨hBasis, hd, hW⟩ := coordWeight A shiftDerivation etale_coordinate_ring_properties δ.hModLoc.intervalProjection2
  obtain ⟨hBasisPrime, hd', -⟩ := coordWeight A shiftDerivation etale_coordinate_ring_properties δ'.hModLoc.intervalProjection2
  obtain ⟨B₀, _, pr, μ, μ', ρ, c, c', w, d₀, z, hEmbed⟩ := exists_bad_tail A (fun i => (hα i).1) δ.hModLoc.le δ'.hModLoc.le (fun l a => hW l a ▸ (hBasis l a).2) hd' n0 hOmegaPow
  have hInj := z.homogeneousSelfMap A δ.hModLoc.le δ'.hModLoc.le fun i => (hα i).1
  have op := fun i => z.range_le_and_admissible A i δ.hModLoc.le δ'.hModLoc.le reg hEmbed (hα i).1 δ.hModLoc.exists_finite_valuation_conditions δ'.hModLoc.exists_finite_valuation_conditions
  have hwPow : w ^ (q * q') = 1 := sub_eq_zero.1 (z.inj _ fun i => by rw [map_sub, map_pow, z.hProj9, ← map_pow, hOmegaPow, map_one, map_one, sub_self])
  have hDerivZero : ∀ l k, d₀ l (w ^ k) = 0 := fun l k => by
    rw [Derivation.leibniz_pow, z.inj (d₀ l w) fun i => (z.hFinMod i l w).trans (derivation_rootOfUnity_eq_zero _ n0 (by rw [← map_pow, hwPow, map_one])), smul_zero, smul_zero]
  obtain ⟨Q, _, η, β, η', e1, e2, hEta, hBeta, hEtaPrime, hCompat, dq⟩ := exists_triple_pushout_with_derivations pushout_with_derivations_exists (ι.comp δ.lam) μ (ι'.comp δ'.lam) μ' (fun o : SampleDomain a (q * q') ζ => o.1.1)
    (fun o => w ^ o.1.2) (fun o : SampleDomain a' (q * q') ζ => o.1.1) fun o => w ^ o.1.2
  have u : IsUnit (p : Q) := map_natCast (β.comp ρ) p ▸ (p0 ℚ).map (β.comp ρ)
  have l1 : ∀ b, β (μ b) ∈ invertPSubring p (η.range ⊔ η'.range) := fun b => le_invertPSubring (le_sup_left (a := η.range) ⟨_, ringHom_congr_apply e1 b⟩)
  have hBetaMuMem : ∀ b, β (μ' b) ∈ invertPSubring p (η.range ⊔ η'.range) := fun b => le_invertPSubring (le_sup_right (a := η.range) ⟨_, ringHom_congr_apply e2 b⟩)
  have hBetaRhoMem : ∀ b, β (ρ b) ∈ invertPSubring p (η.range ⊔ η'.range) := fun r => by
    obtain ⟨k, n, t, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz p P.pr.1.ne_one
    obtain ⟨t, g⟩ := (isUnit_of_congr_int_not_dvd h.cp.2.1 (mt Int.natCast_dvd_natCast.1 t) (b := n) (by simp)).exists_right_inv
    have x := congrArg (β.comp ρ) r.mul_den_eq_num
    have g := congrArg η g
    simp only [e, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, map_intCast, map_one, RingHom.comp_apply] at x g
    exact ⟨k, le_sup_left (a := η.range) ⟨r.num * t, by rw [map_mul, map_intCast]; linear_combination p ^ k * β (ρ r) * g - η t * x⟩⟩
  have it : ∀ b, IsIntegral (invertPSubring p (η.range ⊔ η'.range)) (β b) := fun b => (isIntegral_of_proj z.inj (P := (invertPSubring p (η.range ⊔ η'.range)).comap β) fun i =>
    intClosure_le_of_le_intClosure (S' := .map (pr i) _) (sup_le (sup_le (b := W.pS _ _) (fun a m => le_intClosure ⟨_, l1 ⟨a, m⟩, ringHom_congr_apply (z.m i) _⟩) fun _ ⟨a, m, e⟩ =>
      le_intClosure ⟨_, hBetaMuMem ⟨a, m⟩, (ringHom_congr_apply (z.m' i) _).trans e⟩) (constantLift_le_integralClosure_of_ratCast fun r => ⟨_, hBetaRhoMem r, eq_ratCast ((pr i).comp ρ) r⟩))
      ((op i).1 ⟨b, rfl⟩)).map_of_comp_eq ((β.comp (Subring.subtype _)).codRestrict _ fun a => a.2) β rfl
  obtain ⟨B, j, j', rfl, rfl, fin, hIntegral, all, hOrder⟩ := order u η η' (fun o : Option (_ × _) => β (o.elim c' fun x => c x.1 x.2)) (β w)
    (fun _ => it _) (IsIntegral.of_pow n0.bot_lt (by rw [← map_pow, hwPow, map_one]; exact isIntegral_one)) fun T l g t b =>
      (hEtaPrime.ge.trans (sup_le (sup_le ((le_sup_left.trans le_invertPSubring).trans l) fun _ ⟨b, e⟩ => e ▸ hEmbed (T.comap β) (fun a => l (l1 a))
        (fun a => l (hBetaMuMem a)) (fun a => l (hBetaRhoMem a)) (fun a b => g (some (a, b))) (g none) t b) ((le_sup_right.trans le_invertPSubring).trans l))) trivial
  clear l1 hBetaMuMem hBetaRhoMem it hEtaPrime
  have f1 : β.comp (μ.comp (inclusion δ.hModLoc.le)) = (B.subtype.comp j).comp (ι.comp δ.φ) := congrArg (·.comp (inclusion δ.hModLoc.le)) e1.symm
  have f2 : β.comp (μ'.comp (inclusion δ'.hModLoc.le)) = (B.subtype.comp j').comp (ι'.comp δ'.φ) := congrArg (·.comp (inclusion δ'.hModLoc.le)) e2.symm
  have gi := (equivariantBasisChanges_map3 (equivariantBasisChanges_map3 δ.iso ι) (B.subtype.comp j)).1
  obtain ⟨fl, li, hLift⟩ := matrixSubring2.P.transport_compatibility_assembly s _ _ _ Q _ _ _ _ d₀ c β _ _ (uniformResidues_map (A.intervalProjection2 _).2.2.1 (β.comp (μ.comp (inclusion δ.hModLoc.le)))) hInj (f1 ▸ gi)
    (f2 ▸ (equivariantBasisChanges_map3 (equivariantBasisChanges_map3 δ'.iso ι') (B.subtype.comp j')).1)
  rw [f1, f2] at hLift
  obtain ⟨k, liftedMatrix, hLiftEq⟩ : ∃ (k : ℕ) (liftedMatrix : SquareMatrix s.N B), liftedMatrix.map B.subtype = ((p ^ k : ℕ) : Q) • ((δ'.g.map ι').map (B.subtype.comp j') * c.map β *
      ((δ.g.map ι).map (B.subtype.comp j))⁻¹) := by
    generalize (_ : SquareMatrix s.N Q) * (_ : SquareMatrix s.N Q) = g
    obtain ⟨k, t⟩ := exists_pow_mul_mem4 fun x : _ × _ => all (g x.1 x.2)
    exact ⟨k, of fun a b => ⟨_, t (a, b)⟩, Matrix.ext fun a b => congrArg (· * g a b) (Nat.cast_pow p k).symm⟩
  have cm : ∀ x : Q →+* ℂ, (p : ℂ) ^ k • (δ'.g.map ((x.comp (B.subtype.comp j')).comp ι') * c.map (x.comp β)) =
      liftedMatrix.map (x.comp B.subtype) * δ.g.map ((x.comp (B.subtype.comp j)).comp ι) := fun x => by
    have := congrArg (fun g => (g * (δ.g.map ι).map (B.subtype.comp j)).map x) hLiftEq
    simp only [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 gi.1)] at this
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_natCast, Nat.cast_pow] at this
    exact this.symm
  have hFactor : ∀ {F : Type} [Field F] {i} {ε : (pr i).range →+* F} {x : Q →+* F}, ε.comp (pr i).rangeRestrict = x.comp β →
      ∀ (b : (pr i).range) m, ε b = x (j (ι (δ.φ ⟨b.1, m⟩))) := fun t b m => (congrArg _ (Subtype.ext (ringHom_congr_apply (z.m _) ⟨b.1, δ.hModLoc.le m⟩).symm)).trans
    ((ringHom_congr_apply t _).trans (congrArg _ (ringHom_congr_apply f1 ⟨b.1, m⟩)))
  have al : ∀ b, (b ∈ Set.range (j' ∘ a'.t) ∨ ∃ r r', b = liftedMatrix r r') → ∀ (F : Type) [Field F] [CharZero F] (x : B →+* F),
      IsAlgebraic (x.comp j).range (x b) := fun b m F _ _ x => by
    obtain ⟨y, rfl⟩ := exists_extension_of_invertP_top u all x (p0 F)
    let y' := (algebraMap F (AlgebraicClosure F)).comp y
    let T := algebraicClosureSubfield ((y.comp B.subtype).comp j).range (AlgebraicClosure F)
    have m1 : ∀ r, y' (j r) ∈ T := fun r => (isAlgebraic_algebraMap (A := F) (((y.comp B.subtype).comp j).rangeRestrict r)).algebraMap
    obtain ⟨i, ε, t⟩ := branchSelector z.inj (y'.comp β)
    have hyBeta : ∀ b, y' (β b) ∈ T := fun b => (congrArg (· ∈ T) (ringHom_congr_apply t b)).mp (map_mem_subfield_of_generators_mem (op i).2 (z.sub2 i).2.2
      (fun l => (z.sub2 i).1 (δ.hModLoc.le (A.ratio_mem_baseChart l))) ε T (fun _ => mem_algebraicSubfield_of_isIntegral) (fun l => (congrArg (· ∈ T) (hFactor t ⟨_, _⟩ (A.ratio_mem_baseChart l))).mpr (m1 _)) _)
    have hyJ : ∀ r, y' (j' (ι' r)) ∈ T := fun r => mem_algebraicSubfield_of_isIntegral (isIntegral_of_etale_coords pushout_with_derivations_exists δ'.inducedMap.1 ((y'.comp (B.subtype.comp j')).comp ι') T
      (fun l => (congrArg (y' · ∈ T) (ringHom_congr_apply f2 _)).mp (hyBeta _)) r)
    refine (isAlgebraic_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).1 (show y' b ∈ T from ?_)
    obtain ⟨l, rfl⟩ | ⟨r, r', rfl⟩ := m
    · exact (congrArg (fun r => y' (j' r) ∈ T) (h'.t l).1).mpr (hyJ _)
    rw [← inv_map_ringHom (equivariantBasisChanges_map3 δ.iso ι).1.1] at hLiftEq
    refine (congrArg (y' · ∈ T) (congrFun₂ hLiftEq r r')).mpr (mul_mem (natCast_mem (T.toSubring.comap y') _)
      (matrix_mul_mem_subring (matrix_mul_mem_subring ?_ ?_) ?_ r r'))
    exacts [fun _ _ => hyJ _, fun _ _ => hyBeta _, fun _ _ => m1 _]
  refine ⟨B, _, j, j', ⟨_, hIntegral⟩, ζ, k, liftedMatrix, ⟨fin, _, cn, Subtype.ext ((map_pow β _ _).symm.trans (hwPow ▸ map_one β)), hDivides2.pow_eq_one⟩,
    fun x x' Γ => ⟨?_, ?_⟩, Nat.cast_pow (α := B) p k ▸ (scaled_matrix_descends_to_subring hLiftEq).1 fl li, fun i => ?_, fun b m => ⟨exists_poly_of_algebraic_everywhere j b (al b m), al b m⟩,
    fun i₀ f co F _ _ O x hx => ?_⟩
  · rintro ⟨x, hxMem, rfl, rfl, rfl⟩
    obtain ⟨y, hy⟩ := exists_extension_of_invertP_top u all (flattenMatrix v x) (p0 ℂ)
    obtain ⟨i, ε, t⟩ := branchSelector z.inj (y.comp β)
    have t1 : (y.comp β).comp μ = (flattenMatrix v ((x.comp j).comp ι)).comp δ.lam :=
      (congrArg y.comp e1.symm).trans (congrArg (RingHom.comp · (j.comp (ι.comp δ.lam))) hy)
    have t2 : (y.comp β).comp μ' = (flattenMatrix v ((x.comp j').comp ι')).comp δ'.lam :=
      (congrArg y.comp e2.symm).trans (congrArg (RingHom.comp · (j'.comp (ι'.comp δ'.lam))) hy)
    have r : ∀ (b : B) k, b.1 = β (w ^ k) → x b = ζ ^ k := fun b k t => by
      rw [← hxMem, ← map_pow]; exact congrArg x (Subtype.ext (t.trans (map_pow β w k)))
    obtain ⟨γ, m, y', g, g', t⟩ := z.exists_translate_pair A P pt sigma_equivariant commute_conj_iff δ.hModLoc δ'.hModLoc δ.wittAdditionPullback (hα i) (op i).2 ε t
      (fun b c t => (ringHom_congr_apply t1 b).trans (hPn _ ζ n0 (dvd_mul_right _ _) hDivides2 (x.comp j) (fun o => r _ _ (hEta o)) b c t))
      fun b c t => (ringHom_congr_apply t2 b).trans (pn' _ ζ n0 (dvd_mul_left _ _) hDivides2 (x.comp j') (fun o => r _ _ (hBeta o)) b c t)
    refine ⟨γ, m, y', _, _, (h.on _ _ _).2 ⟨(t1 ▸ g :), rfl⟩, (h'.on _ _ _).2 ⟨(t2 ▸ g' :), rfl⟩, ?_⟩
    have := smul_mul_rearrange (cm y) t
    rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, hy] at this
  · rintro ⟨γ, m, y, E, E', b, b', t⟩
    obtain ⟨i, γ, g, rfl⟩ := rep γ m
    rw [translate_mul, mulVec_castInt_eq] at b'
    obtain ⟨g, e'⟩ := (h'.on _ _ _).1 (relation_of_congruence_translate g b')
    obtain ⟨x₀, hx0Mem, hx0Val, hx0Card, hx0Cost⟩ := z.ev A i δ.hModLoc.le δ'.hModLoc.le hEmbed (hα i).1 ((h.on _ _ _).1 b).1 g
    have r : ∀ k, (ζ ^ k).1 = x₀ (w ^ k) := fun k => by rw [map_pow, hx0Card, hω]; rfl
    obtain ⟨y₁, c1, rfl, c2⟩ := hCompat (flattenMatrix v x) x₀ (flattenMatrix v x') hx0Mem hx0Val (fun τ => (congrArg _ (τ.2.2 x _ _ b)).trans (r _))
      fun τ => (congrArg _ (τ.2.2 x' _ _ b')).trans (r _)
    refine ⟨(y₁.comp B.subtype).codRestrict v.V fun r => AsympMonotone.T.mem_valuation_subring_of_integral3 (FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts.isIntegral_of_finite_subring fin (y₁.comp B.subtype) v.V.toSubring
      (fun _ m => (sup_le (fun _ ⟨r, e⟩ => e ▸ (congrArg (· ∈ v.V) (ringHom_congr_apply c1 r)).mpr (x r).2) fun _ ⟨r, e⟩ => e ▸
        (congrArg (· ∈ v.V) (ringHom_congr_apply c2 r)).mpr (x' r).2 : j.range ⊔ j'.range ≤ v.V.toSubring.comap (y₁.comp B.subtype)) m) r) v.V fun r => r.2,
      Subtype.ext (hx0Card.trans hω), RingHom.ext fun r => Subtype.ext (ringHom_congr_apply c1 r), RingHom.ext fun r => Subtype.ext (ringHom_congr_apply c2 r), ?_⟩
    have := smul_mul_rearrange (cm y₁) hx0Cost
    rw [c1, c2] at this
    rw [complexCast_mul, ← Matrix.mul_assoc, e'] at t
    exact mul_right_cancel_of_rank (a.fr _ _ _ b).2.1.1 (t.symm.trans (this.trans (congrArg _ ((h.on _ _ _).1 b).2.symm)))
  · have hDualBasis4 : ∀ b, d₀ i (μ (inclusion δ.hModLoc.le ((W.P δ.j).t b))) = if i = b then 1 else 0 := fun b => ((hInj.ext i).1 _).trans (by
      rw [((A.intervalProjection2 _).2.1.dt i b).1]; split_ifs <;> simp)
    obtain ⟨d, d1, d2, d3⟩ := dq (a.d i) (d₀ i) (.mk' (fun f => ∑ l, β (d₀ i (μ' (inclusion δ'.hModLoc.le ((W.P δ'.j).t l)))) * j' (a'.d l f))
      fun f g => by simp [mul_add, Finset.sum_add_distrib]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp; ring) (fun b => by
        rw [hd' _ μ' _ b, map_sum, AddMonoidHom.mk'_apply]
        exact Finset.sum_congr rfl fun l _ => (congrArg _ ((congrArg (fun r => (j' r).1) (hd'.eq (φ := ι'.comp δ'.lam)
          (fun b => (congrArg _ (h'.t b).1).symm.trans (a'.dt l b)) b)).trans (ringHom_congr_apply e2 _))).trans (map_mul β _ _).symm)
      (fun o => ⟨derivation_rootOfUnity_eq_zero _ n0 o.2.1, hDerivZero _ _⟩) (fun o => ⟨by simp [derivation_rootOfUnity_eq_zero _ n0 o.2.1], hDerivZero _ _⟩)
      fun b => ⟨hBasis i b, hd.eq (φ := ι.comp δ.lam) (fun b => (congrArg _ (h.t b).1).symm.trans (a.dt i b)) b, hd.eq hDualBasis4 b⟩
    replace d3 : ∀ f, d (j' f) = ∑ l, d (j' (a'.t l)) * j' (a'.d l f) := fun f => (d3 f).trans (by
      rw [AddMonoidHom.mk'_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * _) ((d2 _).symm.trans (congrArg d ((ringHom_congr_apply f2 _).trans
        (congrArg (fun r => (j' r).1) (h'.t l).1.symm)))))
    obtain ⟨k₀, t⟩ := exists_pow_mul_mem4 fun l => all (d (j' (a'.t l)))
    obtain ⟨k₁, d', t⟩ := hOrder d k₀ (fun r => d1 r ▸ mul_mem (pow_mem (natCast_mem _ p) _) (j _).2) fun r =>
      (congrArg (_ * · ∈ B) (d3 r)).mpr (by
        rw [Finset.mul_sum]; exact sum_mem fun l _ => mul_assoc (G := Q) _ _ _ ▸ mul_mem (t l) (j' _).2)
    have t' : ∀ f, (p : Q) ^ k₁ * d (j' f) = ∑ l, (d' (j' (a'.t l))).1 * j' (a'.d l f) := fun f => by
      simp only [d3 f, t, Finset.mul_sum, mul_assoc]
    refine ⟨k₁, d', fun f => Subtype.ext ((t _).trans (congrArg _ (d1 f))), fun f => Subtype.ext ((t _).trans ((t' f).trans (by
      simp [mul_comm]))), (scaled_matrix_descends_to_subring hLiftEq).2 d' (((p : Q) ^ k₁) • d) _ _ t ?_⟩
    convert hLift (((p : Q) ^ k₁) • d) _ _ (compatibility_linear_combination (ι := Unit) (fun _ => (h.t i).2) (c := fun _ => (p : Q) ^ k₁) fun f =>
      (congrArg _ (d1 f)).trans (Fintype.sum_unique fun _ : Unit => _).symm) (compatibility_linear_combination (fun l => (h'.t l).2) t') fun b => by
        simp [d2, hDualBasis4] using 4 <;> ext <;> simp
  obtain ⟨y, rfl⟩ := exists_extension_of_invertP_top u all x (p0 F)
  obtain ⟨i, ε, t⟩ := branchSelector z.inj (y.comp β)
  let G := fun l => (pr i).rangeRestrict (μ' (inclusion δ'.hModLoc.le ⟨_, A.ratio_mem_baseChart l⟩))
  have hG : ∀ l, (G l).1 = (W.ζ (α i) (W.i δ'.j))⁻¹ * W.ζ (α i) l := fun l =>
    (ringHom_congr_apply (z.m' i) _).trans ((A.action_ratio_eq (hα i).1 _ _).trans (div_eq_inv_mul _ _))
  have r : ∀ l, ε (G l) = y (j' (ι' (δ'.φ ⟨_, A.ratio_mem_baseChart l⟩))) := fun l => (ringHom_congr_apply t _).trans (congrArg y (ringHom_congr_apply f2 _))
  replace r : ∀ l, ε (G l) = (y.comp B.subtype) (j' (f l)) * ε (G i₀) := fun l => by
    rw [r, r, ← ((sat D C s K W _ H N A p v P _ _ δ' a' ι' h').2.2.1 (fun l => ⟨_, A.ratio_mem_baseChart l⟩) fun _ => rfl).2 i₀ f co l, map_mul]
    exact map_mul y _ _
  obtain ⟨T, hT, g⟩ := theorem_of_points_transfer D C s K W _ H N A p v P δ.j _ _ _ G _ (hα i).1 (δ.hModLoc.le.trans (z.sub2 i).1) hG F O ε
    (fun b m => hFactor t b m ▸ hx _) (fun b b' m g => hFactor t b (m ▸ A.integer_mem_baseChart b') ▸ (O.valuation_eq_one_iff _).1
      ((un b' _ m g).map (((y.comp B.subtype).comp j).codRestrict O hx))) ⟨W.i δ'.j, by
      rw [show G _ = 1 from Subtype.ext ((hG _).trans (inv_mul_cancel₀ (A.zeta_action_ne_zero (hα i).1 (A.exists_ev_ne_zero _)))), map_one]; exact one_ne_zero⟩
  refine ⟨T, hT, fun l m => ⟨left_ne_zero_of_mul (r l ▸ (g l m).1), fun l' => ?_⟩⟩
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (r l ▸ (g l m).1)), ← r, ← r]
  exact (g l m).2 l'

end PureShimura2.extendLie.ExtendStep
