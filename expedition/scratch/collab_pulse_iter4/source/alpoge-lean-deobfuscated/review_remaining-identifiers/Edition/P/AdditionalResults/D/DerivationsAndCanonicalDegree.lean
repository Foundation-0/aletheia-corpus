/- Reading edition
Studies nonzero derivations of a function field, their kernels as constants, their orders
at places, finiteness of exceptional places, independence of the canonical degree from the
derivation, and a ramification inequality for embeddings.
-/

import P.AdditionalResults.P.PlaceRestrictionAndProductFormula

namespace ArithmeticBackground
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [OneVariableFunctionField k Φ]
  [Field E] [Algebra k E] [OneVariableFunctionField k E] [Field L] [Algebra k L] [OneVariableFunctionField k L]

namespace DerivationPlaces

omit [IsAlgClosed k] in
theorem exists_nonzero_derivation : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := OneVariableFunctionField.out (k := k) (Φ := Φ)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range fun _ : Unit => y)
    (algebraicIndependent_unique_type_iff.2 hy).to_subtype_range
  let f : MvPolynomial t k →ₐ[k] Φ := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t k →ₐ[k] TrivSqZeroExt Φ Φ := MvPolynomial.aeval fun s => .inl s.1 + .inr 1
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial t k) (FractionRing (MvPolynomial t k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial t k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun h => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · have h3 : (φ y).snd = 0 := DFunLike.congr_fun h y
    simpa [f, g, h3] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y, ht ⟨(), rfl⟩⟩))

theorem derivation_eq_zero_of_transcendental {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
    {t : Φ} (ht : Transcendental k t) (h : D t = 0) (x : Φ) : D x = 0 := by
  have hE : ∀ a ∈ k⟮t⟯, D a = 0 := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hp : ∀ p : Polynomial k⟮t⟯, D (Polynomial.aeval x p) = Polynomial.aeval x p.derivative • D x := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial n a =>
      have ha : D (algebraMap k⟮t⟯ Φ a) = 0 := hE a a.2
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz, ha,
        smul_zero, add_zero, Derivation.leibniz_pow, map_mul, map_natCast, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := finiteDimensional_adjoin_transcendental2 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem derivation_ne_zero_transcendental {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (derivation_eq_zero_of_transcendental D ht h))

omit [CharZero k] [OneVariableFunctionField k Φ] in
theorem uniformizer_transcendental4 (v : IndexSet k Φ) : Transcendental k v.uniformizer := transcendental_iff_ne_algebra_map.2 fun c h => by
  have := v.ord_uniformizer
  rw [h, v.order_algebra_map] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem exists_finset_controlling_derivation_order {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : IndexSet k Φ)
    (n : ℤ), v.OrderGE t 0 → v.OrderGE (D t) n → (∀ ω ∈ W, v.OrderGE (D ω) n) → ∀ u, v.OrderGE u 0 → v.OrderGE (D u) n := by
  classical
  have := finiteDimensional_adjoin_transcendental2 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n hWitness hBasicOpen2 hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.OrderGE b 0 := fun b hb => (is_integral_iff_mem_all_valuation_rings ht b).1 hb v hWitness
  have hmul : ∀ a b, v.OrderGE a 0 → v.OrderGE b 0 → v.OrderGE (D a) n → v.OrderGE (D b) n → v.OrderGE (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have hAdjoinProp : ∀ a ∈ Algebra.adjoin k {t}, v.OrderGE a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.OrderGE (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.order_ge_zero_left n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (hAdjoinProp x h1) (hAdjoinProp y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.OrderGE (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.order_ge_zero_left n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (hAdjoinProp _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.exists_integral_fraction_of_regular ht hWitness hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine IndexSet.OrderGE.of_const_mul_error (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.OrderGE (D b) (0 + n)).sub2 (hu.mul (hB ⟨r, hr⟩))
  · have h2 := IndexSet.OrderGE.sub2 h hr1
    rw [sub_sub_cancel, v.ordGe_iff_le_ord one_ne_zero, v.order_one6] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem ordGe_zpow_uniformizer (v : IndexSet k Φ) (n : ℤ) : v.OrderGE (v.uniformizer ^ n) n := by simpa using v.ordGe_ord_self (v.uniformizer ^ n)

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem split (v : IndexSet k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.uniformizer ^ (-1 : ℤ) * D v.uniformizer) + v.uniformizer ^ n * D (u * v.uniformizer ^ (-n)) := by
  have h0 := v.uniformizer_ne_zero3
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem exists_nonzero_derivation_apply_eq_one {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := exists_nonzero_derivation (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (derivation_ne_zero_transcendental hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem degree_sub_const (t : Φ) (c : k) : indexWeight k (t - algebraMap k Φ c) = indexWeight k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem residue_const_unique {v : IndexSet k Φ} {t : Φ} {c c' : k} (h : v.OrderGE (t - algebraMap k Φ c) 1)
    (h' : v.OrderGE (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.sub2 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.ordGe_one_algebraMap_iff, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem ordGe_zero_of_close_const {v : IndexSet k Φ} {t : Φ} {c : k} (h : v.OrderGE (t - algebraMap k Φ c) 1) : v.OrderGE t 0 := by
  simpa using (h.mono zero_le_one).add (v.ordGe_zero_algebraMap c)

end DerivationPlaces
open DerivationPlaces

theorem shift_derivation_ne_zero : shiftDerivation k Φ ≠ 0 := by
  rw [shiftDerivation, dif_pos exists_nonzero_derivation]
  exact exists_nonzero_derivation.choose_spec

theorem derivation_eq_zero_iff_const {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => derivation_ne_zero_transcendental hD (transcendental_iff_ne_algebra_map.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem IndexSet.order_ge_derivation_of_regular (v : IndexSet k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.OrderGE u 0) : v.OrderGE (D u) (v.derivOrd D) := by
  obtain ⟨W, hW⟩ := exists_finset_controlling_derivation_order (uniformizer_transcendental4 v)
  have h1 : v.OrderGE v.uniformizer 1 := by simpa using ordGe_zpow_uniformizer v 1
  have hτ : v.OrderGE (D v.uniformizer) (v.derivOrd D) := v.ordGe_ord_self _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.derivOrd D - v.ord2 (D ω)).toNat
  have h2 := hW D v (v.derivOrd D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.ordGe_ord_self _).mono (by have : (v.derivOrd D - v.ord2 (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.exists_const_order_sub_ge_one ha
    have h3 := hc.mul (ordGe_zpow_uniformizer v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.ordGe_zero_algebraMap _).mul (h3.mul hτ)).mono (by omega)).add (((ordGe_zpow_uniformizer v 1).mul (h2 _ h3)).mono (by omega))

theorem IndexSet.ordGe_derivation (v : IndexSet k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.OrderGE u n) :
    v.OrderGE (D u) (n - 1 + v.derivOrd D) := by
  rw [split v D u n]
  have hτ : v.OrderGE (D v.uniformizer) (v.derivOrd D) := v.ordGe_ord_self _
  exact (((v.ordGe_zero_algebraMap _).mul ((hu.mul (ordGe_zpow_uniformizer v (-1))).mul hτ)).mono (by omega)).add
    (((ordGe_zpow_uniformizer v n).mul (v.order_ge_derivation_of_regular D ((hu.mul (ordGe_zpow_uniformizer v (-n))).mono (by omega)))).mono (by omega))

theorem IndexSet.ord_derivation_of_ord_ne_zero (v : IndexSet k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.ord2 u ≠ 0) :
    D u ≠ 0 ∧ v.ord2 (D u) = v.ord2 u - 1 + v.derivOrd D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.order_zero4)
  have hτ := derivation_ne_zero_transcendental hD (uniformizer_transcendental4 v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.uniformizer_ne_zero3
  have hn : algebraMap k Φ (v.ord2 u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.OrderGE (D u) (v.ord2 u + v.derivOrd D) := fun h => by
    have h3 := h.sub2 ((ordGe_zpow_uniformizer v (v.ord2 u)).mul
      (v.order_ge_derivation_of_regular D (((v.ordGe_ord_self u).mul (ordGe_zpow_uniformizer v (-v.ord2 u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.ord2 u)) |>.symm, v.ordGe_iff_le_ord (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.order_mul6 hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.order_mul6 (mul_ne_zero hu0 h1) hτ, v.order_mul6 hu0 h1, v.order_algebra_map,
      v.order_zpow2, v.ord_uniformizer, IndexSet.derivOrd] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.order_ge_zero_left _)
  have h4 := (v.ordGe_iff_le_ord h0).1 (v.ordGe_derivation D (v.ordGe_ord_self u))
  rw [v.ordGe_iff_le_ord h0] at h2
  exact ⟨h0, by omega⟩

theorem finite_derivOrd_ne_zero (D : Derivation k Φ Φ) : {v : IndexSet k Φ | v.derivOrd D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, IndexSet.derivOrd]
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := exists_finset_controlling_derivation_order ht
  refine (((finite_ord_ne_zero (k := k) t).union (finite_ord_ne_zero (D t))).union
    (W.finite_toSet.biUnion fun ω _ => finite_ord_ne_zero (D ω))).subset fun v hWitness => by_contra fun h => hWitness ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.OrderGE t 0 := h.1.1 ▸ v.ordGe_ord_self t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.ordGe_ord_self _) (fun ω hω => h.2 ω hω ▸ v.ordGe_ord_self _) v.uniformizer
    ((by simpa using ordGe_zpow_uniformizer v 1 : v.OrderGE v.uniformizer 1).mono zero_le_one)
  have h2 := (v.ordGe_iff_le_ord (derivation_ne_zero_transcendental hD ht)).1 (v.order_ge_derivation_of_regular D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.ordGe_iff_le_ord (derivation_ne_zero_transcendental hD (uniformizer_transcendental4 v))).1 h1)

theorem degree_eq_finsum_derivation_order {D : Derivation k Φ Φ} (hD : D ≠ 0) : ratIndicator k Φ = ∑ᶠ v : IndexSet k Φ, v.derivOrd D := by
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := Φ)
  have h0 := derivation_ne_zero_transcendental (shift_derivation_ne_zero (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (derivation_ne_zero_transcendental hD ht) h0
  have h1 : ∀ v : IndexSet k Φ, v.derivOrd D = v.ord2 (D t / shiftDerivation k Φ t) + v.derivOrd (shiftDerivation k Φ) := fun v => by
    have h2 : D v.uniformizer = D t / shiftDerivation k Φ t * shiftDerivation k Φ v.uniformizer := sub_eq_zero.1
      (derivation_eq_zero_of_transcendental (D - (D t / shiftDerivation k Φ t) • shiftDerivation k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.uniformizer)
    rw [IndexSet.derivOrd, h2, v.order_mul6 hg (derivation_ne_zero_transcendental shift_derivation_ne_zero (uniformizer_transcendental4 v)), IndexSet.derivOrd]
  rw [finsum_congr h1, finsum_add_distrib (finite_ord_ne_zero _) (finite_derivOrd_ne_zero _), finsum_ord_eq_zero, zero_add, ratIndicator]

theorem sum_ramification_le_canonical (φ : E →ₐ[k] L) (S : Finset (IndexSet k L)) :
    ∑ w ∈ S, ((ramificationBound φ w : ℤ) - 1) ≤ growthRate φ * ratIndicator k E - ratIndicator k L := by
  classical
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
  obtain ⟨D, hD, hBasicOpen2⟩ := exists_nonzero_derivation_apply_eq_one ht
  obtain ⟨D', hD', hDerivT⟩ := exists_nonzero_derivation_apply_eq_one (k := k) (t := φ t) (transcendental_iff_ne_algebra_map.2 fun c h =>
    transcendental_iff_ne_algebra_map.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (derivation_eq_zero_of_transcendental (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [hBasicOpen2, hDerivT, map_one, sub_self]
  have key : ∀ w, (ramificationBound φ w : ℤ) - 1 = ramificationBound φ w * (upper_companion φ w).derivOrd D - w.derivOrd D' := fun w => by
    have h1 := order_map φ w (upper_companion φ w).uniformizer
    have h2 := ramIndex_pos φ w
    rw [IndexSet.ord_uniformizer, mul_one] at h1
    have h3 := (w.ord_derivation_of_ord_ne_zero hD' (u := φ (upper_companion φ w).uniformizer) (by omega)).2
    rw [hcomm, order_map, h1] at h3
    rw [IndexSet.derivOrd, h3]
    ring
  obtain ⟨T, hMemT9, hDerivMem14⟩ : ∃ T : Finset (IndexSet k E), (∀ v : IndexSet k E, v.derivOrd D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.derivOrd D' ≠ 0 → upper_companion φ w ∈ T :=
    ⟨(finite_derivOrd_ne_zero D).toFinset ∪ (S ∪ (finite_derivOrd_ne_zero D').toFinset).image (upper_companion φ),
      fun v hWitness => Finset.mem_union_left _ ((finite_derivOrd_ne_zero D).mem_toFinset.2 hWitness), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (finite_derivOrd_ne_zero D').mem_toFinset.2)))⟩
  have hmem : ∀ w, upper_companion φ w ∈ T → w ∈ T.biUnion (stableLead φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, mem_jetLead.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (stableLead φ)) (fun w hw => hmem w (hDerivMem14 w (.inl hw)))
    fun w _ _ => by have := ramIndex_pos φ w; omega).trans (le_of_eq ?_)
  rw [degree_eq_finsum_derivation_order hD, degree_eq_finsum_derivation_order hD', finsum_eq_sum_of_support_subset _ (s := T) hMemT9,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (stableLead φ)) fun w hw => hmem w (hDerivMem14 w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((mem_jetLead.1 h1).symm.trans (mem_jetLead.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_step_index_eq_sum_range φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [mem_jetLead.1 hw]

theorem exists_canonical_degree_formula : ∃ (t : Φ) (C : Finset k) (S : Finset (IndexSet k Φ)), Transcendental k t ∧
    (∀ v : IndexSet k Φ, ∀ c ∈ C, v.OrderGE (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      ratIndicator k Φ = S.card - ((C.card : ℤ) - 2) * indexWeight k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : IndexSet k Φ → k, ∀ v : IndexSet k Φ, v.OrderGE t 0 → v.OrderGE (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : IndexSet k Φ) (hWitness : v.OrderGE t 0) => v.exists_const_order_sub_ge_one hWitness
    exact ⟨r, hr⟩
  have hDerivBound : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : IndexSet k Φ) (c : k),
      v.ord2 (t - algebraMap k Φ c) ≠ 0 → v.derivOrd D = 1 - v.ord2 (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.ord_derivation_of_ord_ne_zero hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.order_one6] at this
    omega
  obtain ⟨t, ht, hValLowerBound⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : IndexSet k Φ, -1 ≤ v.ord2 t := by
    obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, hBasicOpen2⟩ := exists_nonzero_derivation_apply_eq_one ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((finite_derivOrd_ne_zero D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, transcendental_iff_ne_algebra_map.2 fun a h => transcendental_iff_ne_algebra_map.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.order_inv2]
      by_contra h
      have h1 : v.OrderGE (t - algebraMap k Φ c) 1 := (v.ordGe_ord_self _).mono (by omega)
      have h2 := hDerivBound hD hBasicOpen2 v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (finite_derivOrd_ne_zero D).mem_toFinset.2 (show v.derivOrd D ≠ 0 by omega),
        residue_const_unique (hr v (ordGe_zero_of_close_const h1)) h1⟩)
  obtain ⟨D, hD, hBasicOpen2⟩ := exists_nonzero_derivation_apply_eq_one ht
  obtain ⟨r, hr⟩ := hres t
  have hSubNeZero : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_iff_ne_algebra_map.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : IndexSet k Φ, v.derivOrd D ≠ 0 → r v ∈ C :=
    ⟨(finite_derivOrd_ne_zero D).toFinset.image r, fun v hWitness => Finset.mem_image_of_mem _ ((finite_derivOrd_ne_zero D).mem_toFinset.2 hWitness)⟩
  have hfin : {v : IndexSet k Φ | ∃ c ∈ C, v.OrderGE (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => finite_ord_ne_zero (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.ordGe_iff_le_ord (hSubNeZero c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (IndexSet k Φ), ∀ v : IndexSet k Φ, v ∈ S ↔ ∃ c ∈ C, v.OrderGE (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : IndexSet k Φ) c, ¬ v.OrderGE (t - algebraMap k Φ c) 1 → max (v.ord2 (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.ordGe_iff_le_ord (hSubNeZero c)] at h
    omega
  have htNeZero : t ≠ 0 := by simpa using hSubNeZero 0
  have key : ∀ v : IndexSet k Φ, v.derivOrd D = 2 * max (-v.ord2 t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.ord2 (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases hWitness : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 hWitness
      have h1 := (v.ordGe_iff_le_ord (hSubNeZero c)).1 h
      have h2 := (v.ordGe_iff_le_ord htNeZero).1 (ordGe_zero_of_close_const h)
      rw [if_pos hWitness, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (residue_const_unique h' h),
        hDerivBound hD hBasicOpen2 v c (by omega)]
      omega
    · rw [if_neg hWitness, Finset.sum_eq_zero fun c hc => hmax v c fun h => hWitness ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.OrderGE t 0
      · have h1 := (v.ordGe_iff_le_ord htNeZero).1 h0
        have h2 : v.derivOrd D = 0 := by_contra fun h => hWitness ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := hDerivBound hD hBasicOpen2 v 0
        have h2 := hValLowerBound v
        rw [v.ordGe_iff_le_ord htNeZero] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, hMemT9, hDerivMem14, hTProp⟩ : ∃ T : Finset (IndexSet k Φ), S ⊆ T ∧ (∀ v : IndexSet k Φ, v.derivOrd D ≠ 0 → v ∈ T) ∧
      ∀ v : IndexSet k Φ, v.ord2 t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((finite_derivOrd_ne_zero D).toFinset ∪ (finite_ord_ne_zero t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((finite_derivOrd_ne_zero D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((finite_ord_ne_zero t).mem_toFinset.2 h))⟩
  have e1 := finsum_neg_part_ord_eq_degree (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v hWitness => hTProp v fun h => hWitness (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.ord2 (t - algebraMap k Φ c)) 0 = indexWeight k t := fun c hc => by
    rw [← degree_sub_const t c, ← finsum_pos_part_ord_eq_degree, finsum_eq_sum_of_support_subset _ (s := T) fun v hWitness =>
      hMemT9 ((hS v).2 ⟨c, hc, by_contra fun h => hWitness (hmax v c h)⟩)]
  rw [degree_eq_finsum_derivation_order hD, finsum_eq_sum_of_support_subset _ (s := T) hDerivMem14, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 hMemT9]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end ArithmeticBackground
