/- Reading edition
Studies valuations of rational functions, constructs transcendence bases after scaling,
and transfers differential bounds under changes of base field and derivations.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.FiberDifferentialBounds.C
open Set UniformBounds2 Cardinal
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open BoundContext (Over)
variable {k K M F σ τ : Type} [Field k] [Field K] [Field M] [Field F] [Algebra K M] {y t : M} {O : ValuationSubring M}
section
open Polynomial
theorem pm (o : Over K O) (m : y ∈ O) (p : K[X]) : aeval y p ∈ O := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add]; exact add_mem a b
  | monomial n a => rw [aeval_monomial]; exact mul_mem (o a) (pow_mem m n)
theorem valuation_algebra_map_eq_one2 (o : Over K O) {c : K} (h : c ≠ 0) : O.valuation (algebraMap K M c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (o c)) (by
  have := (O.valuation_le_one_iff _).2 (o c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 h))] at this)
theorem valuation_aeval_le_of_coeff_zero_eq_zero (o : Over K O) (l : O.valuation y < 1) {p : K[X]} (h : p.coeff 0 = 0) : O.valuation (aeval y p) ≤ O.valuation y := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 h
  rw [map_mul, aeval_X, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pm o ((O.valuation_le_one_iff _).1 l.le) q))
theorem valuation_aeval_eq_one_of_coeff_zero_ne_zero (o : Over K O) (l : O.valuation y < 1) {p : K[X]} (h : p.coeff 0 ≠ 0) : O.valuation (aeval y p) = 1 := by
  have := (valuation_aeval_le_of_coeff_zero_eq_zero o l (p := p - C (p.coeff 0)) (by simp)).trans_lt l
  rw [map_sub, aeval_C, ← valuation_algebra_map_eq_one2 o h] at this
  exact (Valuation.map_eq_of_sub_lt _ this).trans (valuation_algebra_map_eq_one2 o h)
variable (g : IntermediateField.adjoin K {y} = ⊤)
include g
theorem val (t : M) : ∃ c : K, ∀ O : ValuationSubring M, Over K O → O.valuation y < 1 → t ∈ O → O.valuation (t - algebraMap K M c) ≤ O.valuation y := by
  classical
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K t).1 (g.ge trivial)
  obtain ⟨p', q', a, b, u⟩ := extract_gcd p q
  generalize gcd p q = d at a b
  subst a b
  by_cases z : aeval y d = 0 ∨ aeval y q' = 0
  · exact ⟨0, fun O _ _ _ => by rcases z with z | z <;> simp [z]⟩
  rw [not_or] at z
  rw [map_mul, map_mul, mul_div_mul_left _ _ z.1]
  refine ⟨p'.coeff 0 / q'.coeff 0, fun O o l m => ?_⟩
  by_cases h : q'.coeff 0 = 0
  · rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 z.2),
      valuation_aeval_eq_one_of_coeff_zero_ne_zero o l fun h' => not_isUnit_X (isUnit_of_dvd_unit (dvd_gcd (X_dvd_iff.2 h') (X_dvd_iff.2 h)) u)] at m
    exact absurd ((valuation_aeval_le_of_coeff_zero_eq_zero o l h).trans_lt l) m.not_gt
  have := valuation_aeval_le_of_coeff_zero_eq_zero o l (p := p' - q' * C (p'.coeff 0 / q'.coeff 0)) (by rw [coeff_sub, coeff_mul_C, mul_div_cancel₀ _ h, sub_self])
  rwa [map_sub, map_mul, aeval_C, ← mul_div_cancel₀ (aeval y p') z.2, ← mul_sub, map_mul, valuation_aeval_eq_one_of_coeff_zero_ne_zero o l h, one_mul] at this
theorem valuation_le_generator_of_lt_one (o : Over K O) (l : O.valuation y < 1) {a : M} (h : O.valuation a < 1) : O.valuation a ≤ O.valuation y := by
  obtain ⟨c, e⟩ := val g a
  have e := e O o l ((O.valuation_le_one_iff _).1 h.le)
  by_cases z : c = 0
  · simpa [z] using e
  · exact absurd ((Valuation.map_eq_of_sub_lt _ ((e.trans_lt l).trans_eq (valuation_algebra_map_eq_one2 o z).symm)).trans (valuation_algebra_map_eq_one2 o z)) h.ne
theorem transcendental_of_not_mem_base_range (tr : Transcendental K y) (n : t ∉ range (algebraMap K M)) : Transcendental K t := fun a => by
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_simple_iff K t).1 (g.ge trivial)
  have z : aeval y q ≠ 0 := fun z => n ⟨0, by simp [e, z]⟩
  have q0 : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.2 fun h => z (by rw [h, map_zero])
  have r := transcendental_iff.1 (tr.extendScalars (algebraicClosure K M)) (p.map (algebraMap K _) - C ⟨t, mem_algebraicClosure_iff.2 a⟩ * q.map (algebraMap K _)) (by
    rw [map_sub, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, aeval_C, sub_eq_zero]
    exact (div_mul_cancel₀ _ z).symm.trans (congrArg (· * _) e.symm))
  have s := congrArg (fun r => algebraMap _ M (coeff r q.natDegree)) (sub_eq_zero.1 r)
  simp only [coeff_C_mul, coeff_map, map_mul, ← IsScalarTower.algebraMap_apply] at s
  exact n ⟨p.coeff q.natDegree / q.coeff q.natDegree, by rw [map_div₀, s, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 q0)]; rfl⟩
theorem adjoin_inv_eq_top2 : IntermediateField.adjoin K {y⁻¹} = ⊤ := top_unique (g.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self K _))))
theorem adjoin_mul_const_eq_top {J : K} (h : J ≠ 0) : IntermediateField.adjoin K {y * algebraMap K M J} = ⊤ := top_unique (g.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (by
  have := div_mem (IntermediateField.mem_adjoin_simple_self K (y * algebraMap K M J)) (IntermediateField.algebraMap_mem _ J)
  rwa [mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 h)] at this)))
end
theorem transcendental_const_mul (tr : Transcendental K y) {c : K} (h : c ≠ 0) : Transcendental K (algebraMap K M c * y) := fun a => tr (by
  have := (isAlgebraic_algebraMap (A := M) c⁻¹).mul a
  rwa [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).2 h)] at this)
variable [Algebra F M]
theorem hom {Y : σ → M} (G : M) {φ : M} (h : φ ∈ Algebra.adjoin F (range Y)) : ∃ N, ∀ A : ℕ → M → Prop, (∀ c, A 0 (algebraMap F M c)) → A 1 G → (∀ i, A 1 (G * Y i)) →
    (∀ n a b, A n a → A n b → A n (a + b)) → (∀ n n' a b, A n a → A n' b → A (n + n') (a * b)) → A N (G ^ N * φ) := by
  induction h using Algebra.adjoin_induction with
  | mem x m => obtain ⟨i, rfl⟩ := m; exact ⟨1, fun A _ _ a _ _ => by simpa using a i⟩
  | algebraMap r => exact ⟨0, fun A a _ _ _ _ => by simpa using a r⟩
  | add x x' _ _ p q =>
    obtain ⟨N, p⟩ := p
    obtain ⟨N', q⟩ := q
    refine ⟨N + N', fun A a b c d e => ?_⟩
    have w (n) : A n (G ^ n) := by
      induction n with
      | zero => simpa using a 1
      | succ n i => rw [pow_succ]; exact e _ _ _ _ i b
    convert d _ _ _ (e _ _ _ _ (p A a b c d e) (w N')) (e _ _ _ _ (w N) (q A a b c d e)) using 1
    ring
  | mul x x' _ _ p q =>
    obtain ⟨N, p⟩ := p
    obtain ⟨N', q⟩ := q
    refine ⟨N + N', fun A a b c d e => ?_⟩
    convert e _ _ _ _ (p A a b c d e) (q A a b c d e) using 1
    ring
theorem exists_fin_transcendence_basis_subfamily {Y : σ → M} (a : Algebra.IsAlgebraic (Algebra.adjoin F (range Y)) M) {n : ℕ} (h : Algebra.trdeg F M = n) : ∃ e : Fin n → σ, IsTranscendenceBasis F (Y ∘ e) := by
  obtain ⟨s, m, b⟩ := exists_isTranscendenceBasis_subset (R := F) (range Y)
  obtain ⟨ε⟩ := Cardinal.eq.1 ((mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  choose f hf using fun a : s => m a.2
  exact ⟨f ∘ ε, by rw [← Function.comp_assoc, show Y ∘ f = (↑) from funext hf]; exact b.comp_equiv ε⟩
variable [Algebra k F] [Algebra k M] [IsScalarTower k F M]
theorem isAlgebraic_of_subset_field_adjoin {s s' : Set M} (a : Algebra.IsAlgebraic (Algebra.adjoin k s) M) (h : s ⊆ IntermediateField.adjoin F s') : Algebra.IsAlgebraic (Algebra.adjoin F s') M :=
  IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => (a.isAlgebraic x).ringHom_of_comp_eq ((RingHom.id M).restrict _ (IntermediateField.adjoin F s')
    (Algebra.adjoin_le (S := (IntermediateField.adjoin F s').toSubalgebra.restrictScalars k) h)) (RingHom.id M) (fun _ _ q => Subtype.ext (congrArg (Subtype.val : IntermediateField.adjoin F s' → M) q)) rfl⟩
theorem finite_generation_of_field_range_fg (Q : Type) [Field Q] [Algebra Q k] (hFGBase : FinitelyGeneratedExtension Q k) (fg : FinitelyGeneratedExtension k M) (h : (IsScalarTower.toAlgHom k F M).fieldRange.FG) : FinitelyGeneratedExtension F M ∧ ∃ _ : Algebra Q F, FinitelyGeneratedExtension Q F := by
  let a : Algebra Q F := ((algebraMap k F).comp (algebraMap Q k)).toAlgebra
  have : IsScalarTower Q k F := .of_algebraMap_eq' rfl
  have := IntermediateField.fg_top_iff.1 hFGBase
  have := IntermediateField.fg_top_iff.1 fg
  have : Algebra.EssFiniteType k (IsScalarTower.toAlgHom k F M).range := IntermediateField.essFiniteType_iff.2 h
  have := Algebra.EssFiniteType.of_surjective (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F M)).symm.toAlgHom (AlgEquiv.surjective _)
  exact ⟨IntermediateField.fg_top_iff.2 (.of_comp k F M), a, IntermediateField.fg_top_iff.2 (.comp Q k F)⟩
theorem valuation_condition_restrict_scalars (h : IsDiscreteValuationRingOver F O) : IsDiscreteValuationRingOver k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k F M c ▸ h.2 _⟩
variable [Algebra k K] [IsScalarTower k K M] {v z : σ → K}
theorem exists_scalar_tower_of_range_le (h : ∀ a, algebraMap F M a ∈ range (algebraMap K M)) : ∃ _ : Algebra F K, IsScalarTower F K M ∧ IsScalarTower k F K := by
  choose j hj using h
  have i := (algebraMap K M).injective
  let a : Algebra F K := RingHom.toAlgebra ⟨⟨⟨j, i (by simp [hj])⟩, fun _ _ => i (by simp [hj])⟩, i (by simp [hj]), fun _ _ => i (by simp [hj])⟩
  exact ⟨a, .of_algebraMap_eq fun c => (hj c).symm, .of_algebraMap_eq fun c => i (((IsScalarTower.algebraMap_apply k K M c).symm.trans (IsScalarTower.algebraMap_apply k F M c)).trans (hj _).symm)⟩
theorem exists_adjoin_element_bounding_difference (b : IsTranscendenceBasis k v) {t : F} (tr : Transcendental K (algebraMap F M t)) (c : K) : ∃ φ ∈ Algebra.adjoin F (range (algebraMap K M ∘ v)), φ ≠ 0 ∧
    ∀ O : ValuationSubring M, Over K O → Over F O → O.valuation φ ≤ O.valuation (algebraMap F M t - algebraMap K M c) := by
  obtain ⟨Q, q0, q⟩ := b.isAlgebraic.isAlgebraic c
  refine ⟨Polynomial.aeval (algebraMap F M t) (Q.map (algebraMap _ K)), ?_, fun h => q0 (Polynomial.map_injective _ Subtype.val_injective ((transcendental_iff.1 tr _ h).trans (Polynomial.map_zero _).symm)), fun O o o' => ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def, Polynomial.coeff_map]
    exact mul_mem (Algebra.adjoin_le (S := ((Algebra.adjoin F (range (algebraMap K M ∘ v))).restrictScalars k).comap (IsScalarTower.toAlgHom k K M))
      (range_subset_iff.2 fun i => Algebra.subset_adjoin (R := F) (mem_range_self i)) (Q.coeff n).2) (pow_mem (Subalgebra.algebraMap_mem _ t) n)
  · obtain ⟨r, e⟩ := Polynomial.dvd_iff_isRoot.2 ((Polynomial.eval_map_algebraMap Q c).trans q)
    rw [e, map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pm o (o' t) r))
variable [Fintype σ]
theorem transcendence_basis_cons_transcendental (h : AlgebraicIndependent k v) (tr : Transcendental K t) (l : Algebra.trdeg k M ≤ #(Option σ)) : IsTranscendenceBasis k (Option.elim · t (algebraMap K M ∘ v)) := by
  refine AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite ?_ l
  convert (h.sumElim_comp (algebraicIndependent_unique_type_iff (x := fun _ : Unit => t).2 tr)).comp (fun o : Option σ => o.elim (.inl ()) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
  funext o
  cases o <;> rfl
theorem transcendence_basis_scaled_coords {g : K} (h : AlgebraicIndependent k v) (hgNe14 : g ≠ 0) (tr : Transcendental K t) (l : Algebra.trdeg k M = #(Option σ)) :
    IsTranscendenceBasis k fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t := by
  have n : algebraMap K M (g * 1) * t ≠ 0 := fun z => transcendental_const_mul tr (mul_ne_zero hgNe14 one_ne_zero) (z ▸ isAlgebraic_zero)
  have := isAlgebraic_of_subset_field_adjoin (F := k) (s' := range fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t) (transcendence_basis_cons_transcendental h (transcendental_const_mul tr (mul_ne_zero hgNe14 one_ne_zero)) l.le).isAlgebraic (range_subset_iff.2 fun o => by
    have m (o) := IntermediateField.subset_adjoin k (range fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t) (mem_range_self o)
    cases o with
    | none => exact m none
    | some i => exact mem_of_eq_of_mem (eq_div_of_mul_eq n (by simp; ring)) (div_mem (m (some i)) (m none)))
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k _ l.ge
theorem trdeg_eq_of_extension_succ [Algebra F K] [IsScalarTower F K M] (a : IsTranscendenceBasis k z) {x : Option σ → M} (b : IsTranscendenceBasis k x) {d : ℕ} (h : Algebra.trdeg F M = (d + 1 : ℕ)) : Algebra.trdeg F K = d := by
  have e := trdeg_add_eq k K (A := M)
  rw [← a.cardinalMk_eq_trdeg, ← b.cardinalMk_eq_trdeg, mk_option, add_comm, add_comm _ 1, add_right_inj_of_lt_aleph0 (lt_aleph0_of_finite σ)] at e
  rwa [← trdeg_add_eq F K, e, Nat.cast_succ, add_one_inj] at h
theorem ceil_div_self_of_pos {w : ℕ} (h : 0 < w) : w ⌈/⌉ w = 1 := by
  have := smul_ceilDiv h (1 : ℕ)
  rwa [smul_eq_mul, mul_one] at this
variable [DecidableEq σ]
theorem height_conductor_bound_mul_jacobian_pow_iff {D D' : σ → Derivation k K K} {J : K} (hJNe10 : J ≠ 0) (h : ∀ u, map_log_jacobian_det D u = J * map_log_jacobian_det D' u) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : HasLogJacobianValuationBound D O m (g * J ^ m) γ ↔ HasLogJacobianValuationBound D' O m g γ :=
  exists_congr fun u => and_congr_right fun _ => by
    rw [h, map_mul, map_mul, map_pow, mul_pow, mul_comm (O.valuation J ^ m), ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 hJNe10) m)]
variable {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (hHomog35 : TranscendenceBasisWithDualDerivations z D) (gen : IntermediateField.adjoin K {y} = ⊤) (hHomogExt2 : TranscendenceBasisWithDualDerivations (Option.elim · y (algebraMap K M ∘ z)) E)
  (derivation_apply_algebra_map : ∀ r c, E r (algebraMap K M c) = algebraMap K M (r.elim 0 fun a => D a c)) (tr : Transcendental K y)
  (hJacobianMul : ∀ (w : M) (h : σ → K), map_log_jacobian_det E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (map_log_jacobian_det D h))
variable [CharZero k]
include hHomog35 gen hHomogExt2 tr hJacobianMul
theorem exists_common_fiber_multiplier (coordBounds : localJacobianBoundProperties) (b : IsTranscendenceBasis k v) {t : F} (tt : Transcendental K (algebraMap F M t)) {g : K} (hgNe14 : g ≠ 0) (l : ℕ)
    (h : ∀ (o : Option σ) O, IsDiscreteValuationRingOver k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, IsValuationUniformizer O π → HasLogJacobianValuationBound E O (l + 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * (y ^ 2)⁻¹ ^ (l + 1) * π ^ l) 1) :
    ∃ (W : ℕ) (ψ : M), ψ ≠ 0 ∧ ∀ O, IsDiscreteValuationRingOver F O → ((∀ o : Option σ, algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) ∈ O) → ψ ∈ O) ∧ ∀ (o : Option σ) π, IsValuationUniformizer O π →
      HasLogJacobianValuationBound E O (W + 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ψ * (y ^ 2)⁻¹ ^ (W + 1) * π ^ W) 1 := by
  have hyNeZero : y ≠ 0 := fun z => tr (z ▸ isAlgebraic_zero)
  obtain ⟨c, hc⟩ := val gen (algebraMap F M t)
  obtain ⟨c', hc'⟩ := val (adjoin_inv_eq_top2 gen) (algebraMap F M t)
  obtain ⟨φ, m, hPhiSpec, p⟩ := exists_adjoin_element_bounding_difference b tt c
  obtain ⟨φ', m', hPhiPrimeSpec, p'⟩ := exists_adjoin_element_bounding_difference b tt c'
  obtain ⟨N, hN⟩ := hom (algebraMap K M (g * 1) * y ^ (l + 1)) (mul_mem m m')
  have e (i) : algebraMap K M (g * 1) * y ^ (l + 1) * (algebraMap K M ∘ v) i = algebraMap K M (g * v i) * y ^ (l + 1) := by simp; ring
  refine ⟨(l + 1) * N + l, _, mul_ne_zero (pow_ne_zero N (mul_ne_zero ((map_ne_zero _).2 (mul_ne_zero hgNe14 one_ne_zero)) (pow_ne_zero _ hyNeZero))) (mul_ne_zero hPhiSpec hPhiPrimeSpec), fun O d =>
    ⟨fun u => hN (fun _ a => a ∈ O) d.2 (u none) (fun i => e i ▸ u (some i)) (fun _ _ _ => add_mem) fun _ _ _ _ => mul_mem, fun o π u => ?_⟩⟩
  by_cases n : ∃ a, algebraMap K M a ∉ O
  · have a := (coordBounds k M hHomogExt2.fg _ _ E hHomogExt2 O (valuation_condition_restrict_scalars d)).2.2
    have w (o : Option σ) : HasLogJacobianValuationBound E O ((l + 1) * 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ((y ^ 2)⁻¹ * π) ^ ((l + 1) * 1)) 1 := by
      rw [mul_one]
      convert (a _ _ _ (h o O (valuation_condition_restrict_scalars d) n π u)).2.2 π 1 ((mul_one _).trans_le u.2.1.le) using 1
      ring
    have := (a _ _ _ (hN (fun n x => HasLogJacobianValuationBound E O ((l + 1) * n) (x * ((y ^ 2)⁻¹ * π) ^ ((l + 1) * n)) 1) (fun c => ⟨0, fun _ => zero_mem _, by simpa using d.2 c⟩) (w none) (fun i => e i ▸ w (some i))
      (fun _ _ _ r s => add_mul (_ : M) _ _ ▸ (a _ _ _ r).1 _ s) fun _ _ _ _ r s => by
        rw [mul_add, pow_add, mul_mul_mul_comm]
        simpa only [mul_one] using (a _ _ _ r).2.1 _ _ _ s)).2.1 _ _ _ (h o O (valuation_condition_restrict_scalars d) n π u)
    rw [mul_one (1 : O.ValueGroup)] at this
    convert this using 1
    generalize (y ^ 2)⁻¹ = Θ
    ring
  have o' : Over K O := fun a => not_not.1 fun x => n ⟨a, x⟩
  have hJacDetOne : map_log_jacobian_det D z = 1 := (congrArg _ (Matrix.ext hHomog35.dual)).trans Matrix.det_one
  have hENone : E none y = 1 := hHomogExt2.dual none none
  have hValLeOne {x c} (p : O.valuation x ≤ O.valuation (algebraMap F M t - algebraMap K M c)) : O.valuation x ≤ 1 := p.trans ((O.valuation_le_one_iff _).2 (sub_mem (d.2 t) (o' c)))
  have key (s : M) (s0 : s ≠ 0) (s1 : O.valuation s ≤ 1) (s2 : O.valuation (E none s) = O.valuation (s / y)) (r : O.valuation s < 1 → O.valuation (φ * φ') ≤ O.valuation s ∧ O.valuation π ≤ O.valuation s) :
      HasLogJacobianValuationBound E O ((l + 1) * N + l + 1) (algebraMap K M (g * o.elim 1 v * (g * 1) ^ N) * (φ * φ' / s) * (π / s) ^ ((l + 1) * N + l) * (s / y) ^ ((l + 1) * N + l + 1)) 1 := by
    have r := s1.lt_or_eq.elim r fun q => by rw [q, map_mul]; exact ⟨mul_le_one' (hValLeOne (p O o' d.2)) (hValLeOne (p' O o' d.2)), u.2.1.le⟩
    have q {x} (h : O.valuation x ≤ O.valuation s) : x / s ∈ O := (O.valuation_le_one_iff _).1 (by rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 s0)])
    refine ⟨(Option.elim · s (algebraMap K M ∘ z)), Option.forall.2 ⟨(O.valuation_le_one_iff _).1 s1, fun i => o' _⟩, ?_⟩
    rw [hJacobianMul, hJacDetOne, map_one, mul_one (E none s), s2, map_mul, map_pow O.valuation (s / y)]
    exact mul_le_mul_left ((O.valuation_le_one_iff _).2 (mul_mem (mul_mem (o' _) (q r.1)) (pow_mem (q r.2) _))) _
  have fin {s : M} (s0 : s ≠ 0) : algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ((algebraMap K M (g * 1) * y ^ (l + 1)) ^ N * (φ * φ')) * (y ^ 2)⁻¹ ^ ((l + 1) * N + l + 1) * π ^ ((l + 1) * N + l) =
      algebraMap K M (g * o.elim 1 v * (g * 1) ^ N) * (φ * φ' / s) * (π / s) ^ ((l + 1) * N + l) * (s / y) ^ ((l + 1) * N + l + 1) := by
    rw [map_mul _ (g * _) (_ ^ N), map_pow, inv_pow, div_pow, div_pow]
    field_simp
    ring
  rcases le_total (O.valuation y) 1 with x | x
  · rw [fin hyNeZero]
    exact key y hyNeZero x (by rw [hENone, div_self hyNeZero]) fun r => ⟨(map_mul _ _ _).trans_le ((mul_le_of_le_one_right' (hValLeOne (p' O o' d.2))).trans ((p O o' d.2).trans (hc O o' r (d.2 t)))), valuation_le_generator_of_lt_one gen o' r u.2.1⟩
  · rw [fin (inv_ne_zero hyNeZero)]
    exact key _ (inv_ne_zero hyNeZero) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ x) (by rw [Derivation.leibniz_inv, hENone, smul_eq_mul, mul_one, Valuation.map_neg, sq, div_eq_mul_inv]) fun r =>
      ⟨(map_mul _ _ _).trans_le ((mul_le_of_le_one_left' (hValLeOne (p O o' d.2))).trans ((p' O o' d.2).trans (hc' O o' r (d.2 t)))), valuation_le_generator_of_lt_one (adjoin_inv_eq_top2 gen) o' r u.2.1⟩
omit gen in
include derivation_apply_algebra_map in
theorem eq_zero_of_zsmul_eq_zero (hDualDerivations : DualDerivationsAndJacobianChange) (rel : BoundedSeminormKernelGenerators) [Algebra F K] [IsScalarTower F K M] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (b : IsTranscendenceBasis k v) (e : τ ↪ σ) (b' : IsTranscendenceBasis F (v ∘ e))
    (h : ∀ i ∉ range e, v i ∈ range (algebraMap F K)) (l : Algebra.trdeg F M = #(Option τ)) : ∃ (J : K) (D' : τ → Derivation F K K) (E' : Option τ → Derivation F M M), J ≠ 0 ∧ TranscendenceBasisWithDualDerivations (v ∘ e) D' ∧
      TranscendenceBasisWithDualDerivations (Option.elim · (y * algebraMap K M J) (algebraMap K M ∘ v ∘ e)) E' ∧ (∀ O, IsDiscreteValuationRingOver F O → ∀ m g, HasLogJacobianValuationBound D O m (g * J ^ m) 1 ↔ HasLogJacobianValuationBound D' O m g 1) ∧
        ∀ O, IsDiscreteValuationRingOver F O → ∀ m g, HasLogJacobianValuationBound E O m (g * (algebraMap K M J ^ 2) ^ m) 1 ↔ HasLogJacobianValuationBound E' O m g 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := IntermediateField.fg_top_iff.1 hHomog35.fg
  have := IntermediateField.fg_top_iff.1 hHomogExt2.fg
  obtain ⟨⟨D₂, f₂, -⟩, r⟩ := hDualDerivations k K hHomog35.fg σ v b
  obtain ⟨hJNe10, hTranscVal⟩ := r z D hHomog35
  have hTranscMul : Transcendental K (y * algebraMap K M (map_log_jacobian_det D v)) := mul_comm y _ ▸ transcendental_const_mul tr hJNe10
  obtain ⟨⟨E₂, g₂, -⟩, r'⟩ := hDualDerivations k M hHomogExt2.fg _ _ (transcendence_basis_cons_transcendental b.1 hTranscMul hHomogExt2.tb.cardinalMk_eq_trdeg.ge)
  obtain ⟨hJPrime5, hJ'⟩ := r' _ E hHomogExt2
  obtain ⟨D', f', -⟩ := (hDualDerivations F K (IntermediateField.fg_top_iff.2 (.of_comp k F K)) τ _ b').1
  obtain ⟨E', g', -⟩ := (hDualDerivations F M (IntermediateField.fg_top_iff.2 (.of_comp k F M)) _ _ (transcendence_basis_cons_transcendental b'.1 hTranscMul l.le)).1
  rw [hJacobianMul, Derivation.leibniz, derivation_apply_algebra_map, show E none y = 1 from hHomogExt2.dual none none, Option.elim_none, map_zero, smul_zero, zero_add, smul_eq_mul, mul_one, ← sq] at hJPrime5 hJ'
  refine ⟨_, D', E', hJNe10, f', g', fun O d m g => (height_conductor_bound_mul_jacobian_pow_iff hJNe10 (hTranscVal D₂ f₂) O m g 1).trans ((rel k F K σ τ v D₂ D' e f₂ f' h).2 O d m g 1), fun O d m g => (height_conductor_bound_mul_jacobian_pow_iff hJPrime5 (hJ' E₂ g₂) O m g 1).trans
    ((rel k F M _ _ _ E₂ E' e.optionMap g₂ (by convert g' using 1; funext o; cases o <;> rfl) ?_).2 O d m g 1)⟩
  rintro (_ | i) n
  · exact absurd ⟨none, rfl⟩ n
  · obtain ⟨c, q⟩ := h i fun ⟨j, q⟩ => n ⟨some j, congrArg some q⟩
    exact ⟨c, (IsScalarTower.algebraMap_apply F K M c).trans (congrArg _ q)⟩
end UniformPoints2.FiberDifferentialBounds.C
