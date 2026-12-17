/- Reading edition
Builds the subring of elements fixed by level-compatible automorphisms, shows it is closed
under inverses, and proves étale extension lemmas that propagate a low-rank property
through localizations.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.S.SquareZeroLieFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.pointAtSix
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open Subring (inclusion closure)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {y y' : Vec2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : SquareMatrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : Place2 p} {H : Transfer4.WeightedLieData s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem etale_comp4 {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem eq_zero_of_dvd_all_pow (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem equivariantBasisChanges_map3 {n : ℕ} {P : matrixSubring2.isChartPlace R s.N n} {𝒬} {φ : R →+* R'} {g} (h : matrixSubring2.EquivariantBasisChanges P 𝒬 φ g) (η : R' →+* R'') :
    matrixSubring2.EquivariantBasisChanges P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (matrixSubring2.P.intertwining_map_ringHom (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [matrixSubring2.continuous_ad, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, matrixSubring2.P.grading_map, matrixSubring2.isChartPlace.ad, matrixSubring2.P.structureCombination_map] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, matrixSubring2.hbStep, matrixSubring2.hbStep, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem exists_right_inverse2 {n : ℕ} {P : matrixSubring2.isChartPlace R N n} (ok : P.withinBounds) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : matrixSubring2.continuous_ad P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (matrixSubring2.continuous_ad P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [matrixSubring2.continuous_ad, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have hMulVecZero : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.inducedMap.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.hsCompat i b
  have e := congrArg (P.d i) (congrFun hMulVecZero b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def subringEquivMap (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem equivMap_symm_apply {f : W.F →+* W.F} (a : S.map f) : f ((subringEquivMap S f).symm a) = a := congrArg Subtype.val ((subringEquivMap S f).apply_symm_apply a)
theorem etale_inclusion_of_map_le {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (subringEquivMap S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (equivMap_symm_apply a)).symm]
  exact etale_comp4 (.of_bijective (subringEquivMap S f).symm.bijective) t

theorem sameValue_of_mul_inverse {n : ℕ} {a b c : SquareMatrix n ℤ} (h : sameValueAt M (a * b) 1) (h' : sameValueAt M (b * c) 1) : sameValueAt M a c := by
  have := sameValueAt_trans (sameValueAt_symm (sameValueAt_mul (sameValueAt_refl (A := a)) h')) (mul_assoc a b c ▸ sameValueAt_mul h (sameValueAt_refl (A := c)))
  rwa [mul_one, one_mul] at this
theorem exists_inverse_mod (h : C.GaloisCompatibleData σ y y' u) (m : 0 < M) : ∃ u', C.GaloisCompatibleData σ.symm y' y u' ∧ sameValueAt M (u' M * u M) 1 ∧ sameValueAt M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, sameValueAt_trans (sameValueAt_mul (sameValueAt_symm (sameValue_of_mul_inverse (c M m) (b M m))) sameValueAt_refl) (c M m)⟩
theorem exists_translate (sigma_equivariant : transferAcrossDomain) (k : IsBoundedIsogeny D D d α) (h : C.GaloisCompatibleData σ y y' u) (e : M' * d ^ 2 ∣ M) (L : IsPositiveMultipleOfThree M') (m : 0 < M) (c : sameValueAt M (u M) 1) :
    ∃ u', C.GaloisCompatibleData σ (translateWitt α y) (translateWitt α y') u' ∧ IsRationallyIntertwined u u' α α ∧ sameValueAt M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (absoluteHeight_iff.1 k).2.2.2.2.1
  have := sameValueAt_mul (sameValueAt_refl (A := B)) (sameValueAt_symm (sameValueAt_trans (galoisLink_compatible_of_dvd h m e) (sameValueAt_of_dvd e c)))
  exact (sigma_equivariant D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L sameValueAt_refl (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem isAlgebraic_algebraic_number (c : AlgNumbers) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem galoisFixes_symm (h : IsProductDecomp V σ) : IsProductDecomp V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem galoisFixes_trans {τ} (h : IsProductDecomp V σ) (h' : IsProductDecomp V τ) : IsProductDecomp V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def EtaleCoordinates3 : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.GaloisCompatibleData σ y y' u ∧ sameValueAt M (u M) 1 ∧ W.GroupAction2 σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem mem_fixedSubring_iff : a ∈ EtaleCoordinates3 W M σ ↔ ∀ Ψ y y' u, C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → W.GroupAction2 σ u Ψ → Ψ a = a := by
  simp only [EtaleCoordinates3, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem inv_mem_fixedSubring (h : a ∈ EtaleCoordinates3 W M σ) : a⁻¹ ∈ EtaleCoordinates3 W M σ := mem_fixedSubring_iff.2 fun Ψ y y' u b c e => by rw [map_inv₀, mem_fixedSubring_iff.1 h Ψ y y' u b c e]
theorem approx (P : W.GoodPrimeData N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem polynomialAction_of_inv_adjoin (o : W.PolynomialAction O M i S) (ST : S ≤ T) (TorusFixingProperty : T ≤ W.logT M) (hbMem12 : b ∈ W.logT M) (hbNeZero4 : b ≠ 0) (hbMem13 : b ∈ W.normalization4 (S ⊔ constantLift W.F O))
    (gi : b⁻¹ ∈ W.normalization4 (T ⊔ constantLift W.F O)) (hT : ∀ U, W.normalization4 (S ⊔ constantLift W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.PolynomialAction O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.normalization4 (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); mem_intClosure_iff.2 (.of_pow n.succ_pos (mem_intClosure_iff.1 (mul_one (h ^ _) ▸ e)))
  have hSupBound := intClosure_le_awaySubring hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans le_intClosure).trans (le_awaySubring hI)))
  obtain ⟨m, hm⟩ := hSupBound hbMem13
  have h1 := mul_mem hI hm
  have hi' := intClosure_mono (sup_le_sup_right ST _) hi
  refine ⟨L, TorusFixingProperty, _, mul_mem hL (mul_mem (pow_mem hL m) hbMem12), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) hbNeZero4), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (awaySubring _ _ h1) (hSupBound.trans (awaySubring_le hI h0 (le_awaySubring h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ hbNeZero4]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem restrictedStabilizer (e : W.F →+* W.F) (c : ∀ a ∈ constantLift W.F O, e a ∈ constantLift W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.normalization4 (W.Z O i)) :
    e a ∈ W.normalization4 (W.Z O i) := map_mem_intClosure e (chartSubring_le (S := (W.normalization4 (W.Z O i)).comap e) (fun a m => le_intClosure (le_sup_left (a := constantLift _ _) (c a m)))
      fun l => Subring.mem_comap.2 (le_intClosure ((f i l).symm ▸ ratio_mem_chartSubring l))) h
theorem automorphism_preserves_constants (t : W.GroupAction2 σ u Ψ) (h : IsProductDecomp V σ) : ∀ a ∈ constantLift W.F V.toSubring, Ψ a ∈ constantLift W.F V.toSubring ∧ Ψ.symm a ∈ constantLift W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := mem_constantLift_iff.1 n
  refine ⟨t.cs c (mapAlgebraic σ c) rfl ▸ algebraMap_mem5 ((h _ (isAlgebraic_algebraic_number c)).2 m), ?_⟩
  rw [← t.cs (mapAlgebraic σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact algebraMap_mem5 ((galoisFixes_symm h _ (isAlgebraic_algebraic_number c)).2 m)

variable (A : W.FieldOfDefinition H N)
include A
theorem isAlgebraic_of_mem_field {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem fixes_field_of_valuation_fixed (P : W.GoodPrimeData N v) (h : IsProductDecomp v.V σ) : Invariant2 K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (eq_zero_of_dvd_all_pow (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (isAlgebraic_of_mem_field A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (isAlgebraic_of_mem_field A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem fixes_field_of_frame_domain (e : W.S j ≤ S) (h : W.subringFilter S σ) : Invariant2 K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.ackermannBound2 b; x ▸ h c (z ▸ e (A.integer_mem_baseChart b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem exists_galois_lift2 (h : Invariant2 K σ) (m : y ∈ D.X) : ∃ y' u, C.GaloisCompatibleData σ y y' u ∧ sameValueAt 3 (u 3) 1 := (C.ex 3 σ exists_denom.1 exists_denom.2 (h _ A.fin.2.1)).1 y m
theorem automorphism_fixes_integer_image (h : Invariant2 K σ) (t : W.GroupAction2 σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.ackermannBound2 a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem S_le_eqLocus (h : Invariant2 K σ) (t : W.GroupAction2 σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.S_le_iff.2 ⟨⟨automorphism_fixes_integer_image A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (eval_mem_of_coeffs_mem (S := Ψ.toRingHom.eqLocus (.id _)) (automorphism_fixes_integer_image A h t) (t.fx _) _))⟩
theorem consistent_self (h : Invariant2 K σ) (L : IsPositiveMultipleOfThree M) (m : a ∈ W.logT M) (r : a ∈ EtaleCoordinates3 W M σ) : W.HasBoundedDuplicationModel σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k sameValueAt_refl e
  rwa [mem_fixedSubring_iff.1 r Ψ y y' u k c t] at this
theorem mem_fixedSubring_of_duplication (L : IsPositiveMultipleOfThree M) (m : a ∈ W.logT M) (r : W.HasBoundedDuplicationModel σ M 1 a a) : a ∈ EtaleCoordinates3 W M σ := mem_fixedSubring_iff.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := exists_galoisLink_congruent k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (sameValueAt_trans c' c) e).model_hom_ext_of_projection ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.GoodPrimeData N v)
include P
theorem fixes_field_of_frame_or_valuation (e : W.S j ≤ S) (h : W.subringFilter S σ ∨ IsProductDecomp v.V σ) : Invariant2 K σ := h.elim (fixes_field_of_frame_domain A e) (fixes_field_of_valuation_fixed A P)
theorem lowRank_of_etale_extension (r : W.AdmissibleSubring v.V M j S) (ST : S ≤ T) (intervalProjection2 : (inclusion ST).Etale) (o : W.PolynomialAction v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.subringFilter T σ ∨ IsProductDecomp v.V σ → S ≤ EtaleCoordinates3 W M σ → T ≤ EtaleCoordinates3 W M σ) : W.AdmissibleSubring v.V M j T :=
  ⟨r.le.trans ST, etale_comp4 r.intervalProjection2 intervalProjection2, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.preserves_pairing_of_additivity σ).1 fun c m => h c (ST m),
    fun h _ m => consistent_self A (fixes_field_of_frame_or_valuation A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => mem_fixedSubring_of_duplication A o.1 (r.exists_finite_valuation_conditions.2.1 n)
      ((r.preserves_pairing_of_additivity σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem lowRank_localization (r : W.AdmissibleSubring v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.AdmissibleSubring v.V M j (awaySubring S b m) :=
  lowRank_of_etale_extension A P r (le_awaySubring m) (awaySubring_inclusion_etale m n rfl _) (polynomialAction_of_inv_adjoin r.exists_finite_valuation_conditions (le_awaySubring m) (awaySubring_le m n r.exists_finite_valuation_conditions.2.1 (inv_mem_invariantSubring (r.exists_finite_valuation_conditions.2.1 m))) (r.exists_finite_valuation_conditions.2.1 m) n
    (le_intClosure (le_sup_left (a := S) m)) (le_intClosure (le_sup_left (a := awaySubring S b m) (inv_mem_awaySubring m))) fun _ e i => awaySubring_le m n ((le_sup_left.trans le_intClosure).trans e) i)
    fun _ _ e => awaySubring_le m n e (inv_mem_fixedSubring (e m))
omit A in
theorem valuation_level_eq_one : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem lowRank_base : W.AdmissibleSubring v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.norm2 _).trans A.chartSubring_le_sup, ⟨exists_denom, A.baseChart_le_invariantSubring dvd_rfl, _, A.baseChart_le_invariantSubring dvd_rfl (A.generator_mem_baseChart j), (A.gen j).2.1,
    le_intClosure (le_sup_left (a := W.S j) (A.S_le_iff.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.baseChart_sup_eq_away v.V (valuation_level_eq_one P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact le_intClosure (mul_mem (A.generator_mem_chartSubring v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, exists_galois_lift2 A (fixes_field_of_frame_domain A le_rfl h) m⟩, fun h _ m => consistent_self A (fixes_field_of_frame_or_valuation A P le_rfl h) exists_denom
    (A.baseChart_le_invariantSubring dvd_rfl m) (mem_fixedSubring_iff.2 fun _ _ _ _ _ _ t => S_le_eqLocus A (fixes_field_of_frame_or_valuation A P le_rfl h) t m)⟩⟩
end PureShimura2.extendLie.pointAtSix
