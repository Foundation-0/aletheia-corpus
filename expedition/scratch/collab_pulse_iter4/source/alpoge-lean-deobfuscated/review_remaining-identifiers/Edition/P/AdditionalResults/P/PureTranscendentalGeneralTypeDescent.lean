/- Reading edition
Constructs discrete valuation rings associated with prime denominators and extends
valuations to prove descent of general type through purely transcendental base change.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
set_option autoImplicit false

namespace UniformBounds2.ValuationDescent2
open MvPolynomial IntermediateField Set DerivationHeights.Frame2.J
variable {k F L K ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem isDiscreteValuationRing_iff_uniformizer (O : ValuationSubring L) {π : O} (p0 : π ≠ 0) (p1 : ¬ IsUnit π) (h : ∀ x : O, x ≠ 0 → ∃ n : ℕ, O.valuation x = O.valuation π ^ n) :
    IsDiscreteValuationRing O := by
  have a : ∀ x : O, x ≠ 0 → ∃ n, Associated (π ^ n) x := fun x z => (h x z).imp fun n e => by
    obtain ⟨u, q⟩ := (O.valuation_eq_iff _ _).1 (e.trans (map_pow _ _ n).symm)
    exact ⟨u, Subtype.ext ((mul_comm _ _).trans q)⟩
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨π, ⟨p1, fun b c e => by_contra fun n => ?_⟩, fun {x} => a x⟩
  have d : ∀ x : O, x ≠ 0 → ¬ IsUnit x → π ∣ x := fun x z u => (a x z).elim fun m q =>
    (dvd_pow_self π fun w => u (associated_one_iff_isUnit.1 (by simpa [w] using q.symm))).trans q.dvd
  have := mul_dvd_mul (d b (left_ne_zero_of_mul (e ▸ p0)) fun u => n (.inl u)) (d c (right_ne_zero_of_mul (e ▸ p0)) fun u => n (.inr u))
  exact p1 (isUnit_of_dvd_one ((mul_dvd_mul_iff_left p0).1 (this.trans (e.symm.trans (mul_one π).symm).dvd)))

section
variable {B : Type} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] {f : B →+* L} (i : Function.Injective f) (fr : ∀ x, ∃ a b, x = f a / f b)
include i fr
theorem exists_coprime_fraction2 (x : L) : ∃ a b, b ≠ 0 ∧ IsRelPrime a b ∧ x = f a / f b := by
  let := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective B L).2 i
  have := IsFractionRing.of_field B L fr
  obtain ⟨a, b, r, e⟩ := IsFractionRing.exists_reduced_fraction B x
  exact ⟨a, b, nonZeroDivisors.coe_ne_zero b, r, e.symm.trans (IsFractionRing.mk'_eq_div b)⟩
theorem exists_dvr_at_prime {π : B} (p : Prime π) : ∃ O : ValuationSubring L, IsDiscreteValuationRing O ∧ (∀ a b, ¬ π ∣ b → f a / f b ∈ O) ∧
    (∀ a b, b ≠ 0 → f a / f b ∈ O → π ∣ b → π ∣ a) ∧ ∀ δ : Derivation F L L, (∀ a, δ (f a) ∈ O) → ∀ x ∈ O, δ x ∈ O := by
  obtain ⟨O, l, q, u⟩ := exists_valuation_of_prime i p
  have m : ∀ a, f a ∈ O := fun a => (O.valuation_le_one_iff _).1 (l a)
  have m' : ∀ b, ¬ π ∣ b → (f b)⁻¹ ∈ O := fun b n => (O.valuation_le_one_iff _).1 (by rw [map_inv₀, u b n, inv_one])
  have d : ∀ a b, b ≠ 0 → f a / f b ∈ O → π ∣ b → π ∣ a := fun a b z h ⟨c, e⟩ => by_contra fun n => by
    have := mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le q (l c)) ((O.valuation_le_one_iff _).2 h)
    rw [← map_mul, ← map_mul, ← map_mul, ← e, mul_div_cancel₀ _ ((map_ne_zero_iff f i).2 z), u a n] at this
    exact this.false
  have c : ∀ x ∈ O, ∃ a b, ¬ π ∣ b ∧ x = f a / f b := fun x h => by
    obtain ⟨a, b, z, r, rfl⟩ := exists_coprime_fraction2 i fr x
    exact ⟨a, b, fun n => p.not_isUnit (r (d a b z h n) n), rfl⟩
  refine ⟨O, isDiscreteValuationRing_iff_uniformizer O (π := ⟨_, m π⟩) (fun z => p.ne_zero (i ((congrArg Subtype.val z).trans (map_zero f).symm))) (fun z => q.ne ((O.valuation_eq_one_iff _).1 z))
    fun x z => ?_, fun a b n => div_eq_mul_inv (f a) _ ▸ mul_mem (m a) (m' b n), d, fun δ h x o => ?_⟩
  · obtain ⟨a, b, n, e⟩ := c x x.2
    obtain ⟨r, a, n', rfl⟩ := WfDvdMonoid.max_power_factor (a₀ := a) (fun w => z (Subtype.ext (by simp [e, w]))) p.irreducible
    exact ⟨r, by rw [e, map_div₀, map_mul, map_mul, map_pow, map_pow, u b n, u a n', mul_one, div_one]⟩
  · obtain ⟨a, b, n, rfl⟩ := c x o
    rw [δ.leibniz_div]
    exact mul_mem (pow_mem (m' b n) 2) (sub_mem (mul_mem (m b) (h a)) (mul_mem (m a) (h b)))
end

theorem exists_transcendenceBasis2 (h : (⊤ : IntermediateField k K).FG) : ∃ t : Finset K, IsTranscendenceBasis k (Subtype.val : t → K) := by
  obtain ⟨T, e⟩ := h
  have := isAlgebraic_adjoin_iff_top.1 (⟨fun x => isAlgebraic_algebraMap (⟨x, e.ge trivial⟩ : adjoin k (T : Set K))⟩ : Algebra.IsAlgebraic (adjoin k (T : Set K)) K)
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := k) (T : Set K)
  lift t to Finset K using T.finite_toSet.subset a
  exact ⟨t, b⟩

variable (j : K →ₐ[k] L) (s : ι → F)
noncomputable def ev : MvPolynomial ι K →+* L := eval₂Hom j fun i => algebraMap F L (s i)
theorem ev_map_eq_algebraMap_aeval (b : MvPolynomial ι k) : ev j s (MvPolynomial.map (algebraMap k K) b) = algebraMap F L (aeval s b) := by
  induction b using MvPolynomial.induction_on with
  | C a => simp [ev, ← IsScalarTower.algebraMap_apply]
  | add p q a b => rw [map_add, map_add, a, b, map_add, map_add]
  | mul_X p i a => rw [map_mul, map_mul, a]; simp [ev]
theorem composeLeft [CharZero k] [Fintype ι] [DecidableEq ι] {z : ι → K} (t : IsTranscendenceBasis k z) {D : ι → Derivation k K K} {D' : ι → Derivation F L L}
    (d : ∀ a b, D a (z b) = if a = b then 1 else 0) (d' : ∀ a b, D' a (j (z b)) = if a = b then 1 else 0) (a : ι) (x : K) : D' a (j x) = j (D a x) := by
  have := t.isAlgebraic_field
  exact (chain_of_normal d j ((D' a).restrictScalars k) x).trans (by simp [d'])
variable {j} (hj : adjoin F (range j) = ⊤)
include hj
theorem vertexProduct [Finite ι] (e : Algebra.trdeg F L = Algebra.trdeg k K) {z : ι → K} (t : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) := by
  have m : ∀ x ∈ adjoin k (range z), j x ∈ adjoin F (range (j ∘ z)) := fun x h =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) h
  have := isAlgebraic_adjoin_iff_top.1 (⟨fun x => mem_algebraicClosure_iff.1 ((hj.ge.trans ((adjoin_le_iff
    (T := (algebraicClosure (adjoin F (range (j ∘ z))) L).restrictScalars F)).2 (range_subset_iff.2 fun a => mem_algebraicClosure_iff.2
      ((t.isAlgebraic_field.1 a).ringHom_of_comp_eq (((j : K →+* L).comp (algebraMap (adjoin k (range z)) K)).codRestrict _ fun y => m _ y.2) j (RingHom.injective _) rfl)))) trivial)⟩ :
    Algebra.IsAlgebraic (adjoin F (range (j ∘ z))) L)
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F _ (t.cardinalMk_eq_trdeg.trans e.symm).le
variable {s} (hs : adjoin k (range s) = ⊤)
include hs
section
variable {A : Type} [CommRing A] {φ : A →+* K} {κ : k →+* A} (hκ : φ.comp κ = algebraMap k K) (fa : ∀ x, ∃ a b, x = φ a / φ b)
include hκ
omit hj in
theorem exists_polynomial_fraction_of_base (c : F) : ∃ a b : MvPolynomial ι k, b ≠ 0 ∧ algebraMap F L c = (ev j s).comp (MvPolynomial.map φ) (a.map κ) / (ev j s).comp (MvPolynomial.map φ) (b.map κ) := by
  obtain ⟨a, b, rfl⟩ := (mem_adjoin_range_iff k s c).1 (hs.ge trivial)
  simp only [RingHom.comp_apply, MvPolynomial.map_map, hκ, ev_map_eq_algebraMap_aeval, map_div₀]
  by_cases z : b = 0
  · exact ⟨0, 1, one_ne_zero, by simp [z]⟩
  · exact ⟨a, b, z, rfl⟩
include fa
theorem exists_eval_fraction (x : L) : ∃ a b, x = (ev j s).comp (MvPolynomial.map φ) a / (ev j s).comp (MvPolynomial.map φ) b := by
  let M := Subfield.closure (((ev j s).comp (MvPolynomial.map φ)).range : Set L)
  have m : ∀ a, (ev j s).comp (MvPolynomial.map φ) a ∈ M := fun a => Subfield.subset_closure ⟨a, rfl⟩
  have : x ∈ M := (hj.ge.trans ((adjoin_le_iff (T := M.toIntermediateField fun c => (exists_polynomial_fraction_of_base hs hκ c).elim fun a h => h.elim fun b h => h.2 ▸ div_mem (m _) (m _))).2
    (range_subset_iff.2 fun y => by
      obtain ⟨a, b, rfl⟩ := fa y
      simpa [ev] using div_mem (m (C a)) (m (C b))))) trivial
  obtain ⟨_, a, _, b, rfl⟩ := Subfield.mem_closure_iff.1 this
  rw [Subring.closure_eq] at a b
  exact a.imp fun a p => b.imp fun b q => by rw [p, q]
theorem exists_dvr_at_prime_derivation_stable [IsDomain A] [UniqueFactorizationMonoid A] (i : Function.Injective (ev j s)) (i' : Function.Injective φ) {π : MvPolynomial ι A} (p : Prime π)
    (h : ∀ b : MvPolynomial ι k, b ≠ 0 → ¬ π ∣ b.map κ) : ∃ O : ValuationSubring L, (IsDiscreteValuationRing O ∧ ∀ c, algebraMap F L c ∈ O) ∧ (∀ a, j (φ a) ∈ O) ∧
      (∀ a b, b ≠ 0 → ev j s (a.map φ) / ev j s (b.map φ) ∈ O → π ∣ b → π ∣ a) ∧ ∀ δ : Derivation F L L, (∀ a, δ (j (φ a)) ∈ O) → ∀ x ∈ O, δ x ∈ O := by
  obtain ⟨O, d, m, n, q⟩ := exists_dvr_at_prime (F := F) (f := (ev j s).comp (MvPolynomial.map φ)) (i.comp (MvPolynomial.map_injective φ i')) (exists_eval_fraction hj hs hκ fa) p
  have o : ∀ c, algebraMap F L c ∈ O := fun c => (exists_polynomial_fraction_of_base hs hκ c).elim fun a e => e.elim fun b e => e.2 ▸ m _ _ (h b e.1)
  refine ⟨O, ⟨d, o⟩, fun a => by simpa [ev] using m (C a) 1 p.not_dvd_one, n, fun δ l => q δ fun a => ?_⟩
  induction a using MvPolynomial.induction_on with
  | C a => simpa [ev] using l a
  | add _ _ a b => rw [map_add, map_add]; exact add_mem a b
  | mul_X _ t a => rw [map_mul, δ.leibniz]; simpa [ev] using mul_mem (o (s t)) a
end

theorem inj [Finite ι] (e : Algebra.trdeg F L = Algebra.trdeg k K) (f : Algebra.trdeg k K < Cardinal.aleph0) (a : AlgebraicIndependent k s) :
    Function.Injective (ev j s) := by
  let := j.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := K) (A := L) fun c => (j.commutes c).symm
  have := isAlgebraic_adjoin_iff_top.1 (⟨fun x => isAlgebraic_algebraMap (⟨x, (mem_adjoin_range_iff K _ x).2
    ((exists_eval_fraction hj hs (RingHom.id_comp _) (fun x => ⟨x, 1, (div_one x).symm⟩) x).elim fun a h => h.elim fun b h => ⟨_, _, h⟩)⟩ : adjoin K _)⟩ :
    Algebra.IsAlgebraic (adjoin K (range fun i => algebraMap F L (s i))) L)
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K (fun i => algebraMap F L (s i)) ((Cardinal.add_le_add_iff_of_lt_aleph0 f).1 ?_)).1
  rw [add_comm (Algebra.trdeg K L), trdeg_add_eq, ← trdeg_add_eq k F (A := L), e]
  exact add_le_add a.cardinalMk_le_trdeg le_rfl

variable (i : Function.Injective (ev j s))
include i
theorem clear (g : L) (h : ∀ O : ValuationSubring L, (IsDiscreteValuationRing O ∧ ∀ c, algebraMap F L c ∈ O) → (∀ a, j a ∈ O) →
    (∀ δ : Derivation F L L, (∀ a, δ (j a) ∈ O) → ∀ x ∈ O, δ x ∈ O) → g ∈ O) (hgNe11 : g ≠ 0) : ∃ (c : F) (P : _), P ≠ 0 ∧ ev j s P = algebraMap F L c * g := by
  have fa : ∀ x : K, ∃ a b, x = RingHom.id K a / RingHom.id K b := fun x => ⟨x, 1, (div_one x).symm⟩
  obtain ⟨a, b, z, r, rfl⟩ := exists_coprime_fraction2 i (fun x => (exists_eval_fraction hj hs (RingHom.id_comp _) fa x).elim fun a h => h.elim fun b h => ⟨_, _, h⟩) g
  have q : ∀ d, d ∣ b → ∃ c : MvPolynomial ι k, c ≠ 0 ∧ d ∣ c.map (algebraMap k K) := fun d => by
    induction d using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => (z (zero_dvd_iff.1 h)).elim
    | h₂ x u => exact fun _ => ⟨1, one_ne_zero, u.dvd⟩
    | h₃ x π _ p ih =>
      intro d
      obtain ⟨c, c0, l⟩ := ih (dvd_of_mul_left_dvd d)
      obtain ⟨c', hcNeZero, l'⟩ : ∃ c : MvPolynomial ι k, c ≠ 0 ∧ π ∣ c.map (algebraMap k K) := by_contra fun n => by
        obtain ⟨O, o, m, w, t⟩ := exists_dvr_at_prime_derivation_stable hj hs (RingHom.id_comp _) fa i (fun _ _ => id) p fun c c0 l => n ⟨c, c0, l⟩
        exact p.not_isUnit (r (w a b z (by simpa only [MvPolynomial.map_id] using h O o m t) (dvd_of_mul_right_dvd d)) (dvd_of_mul_right_dvd d))
      exact ⟨c' * c, mul_ne_zero hcNeZero c0, map_mul (MvPolynomial.map (algebraMap k K)) c' c ▸ mul_dvd_mul l' l⟩
  obtain ⟨c, c0, d, e⟩ := q b dvd_rfl
  refine ⟨aeval s c, d * a, mul_ne_zero (right_ne_zero_of_mul (e ▸ (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k K).injective)).2 c0))
    fun w => hgNe11 (by simp [w]), ?_⟩
  rw [← ev_map_eq_algebraMap_aeval j, e, map_mul, map_mul, mul_right_comm, mul_div_cancel₀ _ ((map_ne_zero_iff _ i).2 z), mul_comm]

theorem exists_dvr_extension_preserving_derivations (O : ValuationSubring K) [IsDiscreteValuationRing O] (o : ∀ c, algebraMap k K c ∈ O) : ∃ U : ValuationSubring L,
    (IsDiscreteValuationRing U ∧ ∀ c, algebraMap F L c ∈ U) ∧ (∀ a ∈ O, j a ∈ U) ∧ (∀ P, ev j s P ∈ U → ∀ α, P.coeff α ∈ O) ∧
      ∀ δ : Derivation F L L, (∀ a ∈ O, δ (j a) ∈ U) → ∀ x ∈ U, δ x ∈ U := by
  obtain ⟨π, p⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨U, u, m, w, t⟩ := exists_dvr_at_prime_derivation_stable (φ := O.subtype) (κ := (algebraMap k K).codRestrict O o) hj hs rfl
    (fun x => (IsFractionRing.div_surjective (A := O) x).imp fun a h => h.imp fun b h => h.2.symm) i O.subtype_injective ((prime_C_iff ι).2 p.prime) fun b z d => by
      obtain ⟨α, n⟩ := ne_zero_iff.1 z
      exact p.not_isUnit (isUnit_of_dvd_unit ((C_dvd_iff_dvd_coeff _ _).1 d α) (by rw [coeff_map]; exact n.isUnit.map _))
  refine ⟨U, u, fun a h => m ⟨a, h⟩, fun P h α => by_contra fun n => ?_, fun δ l => t δ fun a => l a a.2⟩
  have sp : ∀ β, P.coeff β ∉ O → β ∈ P.support := fun β l => mem_support_iff.2 fun z => l (z ▸ zero_mem O)
  obtain ⟨β, -, hBetaMax⟩ := P.support.exists_max_image (fun β => O.valuation (P.coeff β)) ⟨α, sp α n⟩
  have v : 1 < O.valuation (P.coeff β) := (not_le.1 (mt (O.valuation_le_one_iff _).1 n)).trans_le (hBetaMax α (sp α n))
  have c0 := (Valuation.pos_iff _).1 (one_pos.trans v)
  obtain ⟨b, e⟩ : ∃ b : O, b.1 = (P.coeff β)⁻¹ := ⟨⟨_, (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ v.le)⟩, rfl⟩
  obtain ⟨Q, q⟩ : C b.1 * P ∈ (MvPolynomial.map O.subtype).range := by
    rw [P.as_sum, Finset.mul_sum]
    refine sum_mem fun γ l => ⟨monomial γ ⟨b.1 * P.coeff γ, (O.valuation_le_one_iff _).1 ?_⟩, by rw [map_monomial, C_mul_monomial]; rfl⟩
    rw [e, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hBetaMax γ l) zero_le
  have hbNeZero : b ≠ 0 := fun z => inv_ne_zero c0 (e.symm.trans (congrArg Subtype.val z))
  have d := (C_dvd_iff_dvd_coeff _ _).1 (w Q (C b) (C_ne_zero.2 hbNeZero) (by
    rwa [q, map_mul, map_C, O.coe_subtype, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ i).2 (C_ne_zero.2 fun z => hbNeZero (Subtype.ext z)))])
    (map_dvd C (Ideal.mem_span_singleton.1 (p.maximalIdeal_eq.le ((O.valuation_lt_one_iff b).2 (by rw [e, map_inv₀]; exact inv_lt_one_of_one_lt₀ v)))))) β
  rw [show Q.coeff β = 1 from Subtype.ext ((coeff_map O.subtype Q β).symm.trans (by rw [q, coeff_C_mul, e, inv_mul_cancel₀ c0]; rfl))] at d
  exact p.not_dvd_one d

end UniformBounds2.ValuationDescent2
open UniformBounds2.ValuationDescent2 MvPolynomial DerivationHeights.Frame2.J

theorem UniformBounds2.ValuationDescent2.general_type_pure_transcendental_descent (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformBounds2.generalTypePureTranscendentalDescent := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j n s hSHyp hs fg ⟨hj, e⟩ gt
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, hTGen⟩ := exists_transcendenceBasis2 fg
  generalize (Subtype.val : t → K) = z at hTGen
  have i := inj hj hs e (hTGen.cardinalMk_eq_trdeg.symm.trans_lt (Cardinal.lt_aleph0_of_finite _)) hSHyp
  have fr : ∀ u : t → K, IsTranscendenceBasis k u → ∃ D D', TranscendenceBasisWithDualDerivations (k := k) u D ∧ TranscendenceBasisWithDualDerivations (k := F) (j ∘ u) D' ∧ ∀ a x, D' a (j x) = j (D a x) := fun u h => by
    obtain ⟨D, d⟩ := (hDualDerivations k K fg t u h).1.exists
    obtain ⟨D', d'⟩ := (hDualDerivations F L gt.1 t _ (vertexProduct hj e h)).1.exists
    exact ⟨D, D', d, d', UniformBounds2.ValuationDescent2.composeLeft j h d.dual d'.dual⟩
  obtain ⟨D, D', d, d', c⟩ := fr z hTGen
  obtain ⟨m, m0, g, hgNe11, G⟩ := (hundred_le_lam F L gt.1 t _ D' d' t (j ∘ z)).1 gt
  have hDetVal : ∀ (O : ValuationSubring L) (E : t → Derivation F L L) w, (∀ a, ∀ x ∈ O, E a x ∈ O) → (∀ a, w a ∈ O) → O.valuation (map_log_jacobian_det E w) ≤ 1 :=
    fun O E w p q => jacobian_val_le_of_perm_bound w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (p _ _ (q b))
  obtain ⟨a, P, P0, hP⟩ := clear hj hs i g (fun O o l q => by
    obtain ⟨w, hwMem, h⟩ := G O o
    exact (O.valuation_le_one_iff _).1 (h.trans (mul_le_one' (inv_le_one_of_one_le₀ (le_max_left _ _))
      (pow_le_one' (hDetVal O D' w (fun a => q _ fun x => (c a x).symm ▸ l _) hwMem) m)))) hgNe11
  obtain ⟨α, p0⟩ := ne_zero_iff.1 P0
  refine (hundred_le_lam k K fg t _ D d t z).2 hTGen.isAlgebraic_field m m0 _ p0 fun O o => ?_
  have hp : 0 < ht z O := one_pos.trans_le (le_max_left _ _)
  obtain h | ⟨u, l, hRegularAt2, un⟩ := hJacobianOrBasis k K fg t _ D d O o
  · obtain ⟨b, hb⟩ := O.valuation_surjective (max 1 (ht z O * O.valuation (P.coeff α)))
    obtain ⟨u, huMem, h⟩ := h b
    rw [hb, one_mul, pow_one, max_le_iff] at h
    exact ⟨u, huMem, (le_inv_mul_iff₀ hp).2 (h.2.trans (le_self_pow₀ h.1 m0.ne'))⟩
  obtain ⟨E, E', f, f', c'⟩ := fr u hRegularAt2.1
  have := o.1
  obtain ⟨U, hUMem, hUInt, cf, hUSpec⟩ := exists_dvr_extension_preserving_derivations hj hs i O o.2
  have hDMem := ((hDualDerivations k K fg t u hRegularAt2.1).2 _ D d).1
  obtain ⟨w, hwMem2, h⟩ := G U hUMem
  have ke : ∀ a, ∀ x ∈ O, E a x ∈ O := fun a x => shiftDerivation k K fg t O u l ((E a).restrictScalars ℤ) hRegularAt2 un (by
    rintro _ (⟨c, rfl⟩ | ⟨b, rfl⟩) - <;> show E a _ ∈ O
    · rw [Derivation.map_algebraMap]
      exact zero_mem O
    · rw [f.dual]
      exact ite_mem.2 ⟨fun _ => one_mem O, fun _ => zero_mem O⟩) x trivial
  have hDetMap : map_log_jacobian_det D' (j ∘ u) = j (map_log_jacobian_det D u) := (congrArg _ (Matrix.ext fun _ _ => c _ _)).trans (AlgHom.map_det j _).symm
  rw [((hDualDerivations F L gt.1 t _ f'.tb).2 _ D' d').2 E' f' w, hDetMap, map_mul] at h
  replace h := ((le_inv_mul_iff₀ (one_pos.trans_le (le_max_left _ _))).1 h).trans
    (pow_le_pow_left' (mul_le_of_le_one_right' (hDetVal U E' w (fun a => hUSpec _ fun x y => (c' a x).symm ▸ hUInt _ (ke a x y)) hwMem2)) m)
  have key : ∀ x : K, U.valuation (j x) ≤ ht (j ∘ z) U → O.valuation x ≤ O.valuation (map_log_jacobian_det D u) ^ m / O.valuation (P.coeff α) := fun x hx => by
    have := cf (C (x / map_log_jacobian_det D u ^ m) * P) ((U.valuation_le_one_iff _).1 (by
      rw [map_mul, hP, show ev j s (C (x / map_log_jacobian_det D u ^ m)) = j x / j (map_log_jacobian_det D u) ^ m by simp [ev], map_mul, map_mul, map_div₀, map_pow, div_mul_eq_mul_div,
        div_le_one₀ (pow_pos ((Valuation.pos_iff _).2 ((map_ne_zero j).2 hDMem)) m)]
      exact (mul_le_mul' hx (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (hUMem.2 a)))).trans h)) α
    rwa [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_div₀, map_pow, div_mul_eq_mul_div, div_le_one₀ (pow_pos ((Valuation.pos_iff _).2 hDMem) m),
      ← le_div_iff₀ ((Valuation.pos_iff _).2 p0)] at this
  exact ⟨u, (hAdaptedBasisProps k K fg t O u l hRegularAt2).2.1, (le_inv_mul_iff₀ hp).2 ((le_div_iff₀ ((Valuation.pos_iff _).2 p0)).1 (max_le ((map_one O.valuation).symm.trans_le
    (key 1 (by rw [map_one, map_one]; exact le_max_left _ _))) (Finset.sup_le fun b _ => key _ (le_max_of_le_right
      (Finset.le_sup (f := fun b => U.valuation ((j ∘ z) b)) (Finset.mem_univ b))))))⟩
