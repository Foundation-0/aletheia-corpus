/- Reading edition
Combines coordinate bounds for model extensions with polynomial support estimates to
construct bounded lifts of affine maps between period domains.
-/

import P.SpecialPoints.R.RationalPeriodMapPolynomialRelations
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.F.FrobeniusLiftAndConductorSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ThetaRatiosAndUnitValues
open MvPolynomial PureShimuraBounds2.K AlgebraicHeight PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.Lattice3 PureShimuraBounds2.Setup6
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open PureShimura2.FrobeniusNorm.B (ev_smul_of_homogeneous proj_mem2)
variable {T T' : AuxiliaryBounds} {m : T.termModel} {m' : T'.termModel} {R R' : ℕ} {F : ℕ → ℕ}
theorem productCoeff_rename2 {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : productCoeff R P) : productCoeff R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem frobeniusNorm_mono2 (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.predicate_bound_mono h.2.2.2.2.2 l⟩
theorem isBoundedIntegral_mono2 {f} (h : IsBoundedIntegral m R f) (l : R ≤ R') : IsBoundedIntegral m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (permutation_expansion_mono · l), q.2.2.2⟩
theorem extension_coordinate_eq (e : Ext m m') (y i) : hCrossIntegral m' y i = hCrossIntegral m (e.x y) (e.κ i) := (congrArg _ (e.hFinMod.1 i)).trans ((e.act y).2.2 _)
theorem model_bounds_of_extension (e : Ext m m') (h : HasBoundedModelData m R) : HasBoundedModelData m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, hLastCond⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt eq_zero_of_ev T'.hNeZeroUnit.1)
  obtain ⟨c, k, -⟩ := ((m'.periodPoints2 _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.theta_tangent_eq_zero_of_proportional x
  have j := ev_smul_of_homogeneous (ModPFrobenius.P.homogeneous_degree_of_index I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.hFinMod.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, ev_smul_of_homogeneous (ModPFrobenius.P.homogeneous_degree_of_index _), ← (e.act x).2.2, ← e.hFinMod.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.mapSub.2 _ ((e.hFinMod.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.mapSub.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := hLastCond () (hCrossIntegral m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (productCoeff_rename2 (e.κ.symm.prodCongr (.refl _)) p) (productCoeff_rename2 (e.κ.symm.prodCongr (.refl _)) p')
      simp only [PureShimuraBounds2.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [extension_coordinate_eq e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [extension_coordinate_eq e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, productCoeff_rename2 e.κ.symm p, ?_⟩
    rw [e.hFinMod.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.hFinMod.1])
theorem exists_theta_product_form {D : Datum2} {o : TorsionExponents T D} {C : D.ThetaFamilyData} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, hCrossIntegral m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.hVertical
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.exists_ev_ne_zero x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [isBoundedMeasurable2.rational_action_one] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.exists_ev_ne_zero x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem support_bound_of_theta_relation (B : ScaleAtLeast65536 R) (L : RationalPeriodMap T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (unitaryLieAlgebra : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, hCrossIntegral m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, hCrossIntegral m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : coeffBound2 R (scaledThetaPairs U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    coeffBound2 (A 1 R) fun u : Unit × _ => u.2 ∈ LogarithmicSupports m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((polyOfCoeffs7 e (hCrossIntegral m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [polyOfCoeffs7, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ LogarithmicSupports m m' L e) = fun u => ∃ p q s, scaledThetaPairs U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize scaledThetaPairs U θ' θ = G at g
    have : levelPowerOperator (hFrame7 B) r 0 := ⟨l.1⟩
    have : levelPowerOperator (hFrame7 B) r' 0 := ⟨l.2.1⟩
    have : levelPowerOperator (hFrame7 B) a 0 := ⟨l.2.2.1⟩
    have : levelPowerOperator (hFrame7 B) a' 0 := ⟨l.2.2.2.1⟩
    have : levelPowerOperator (hFrame7 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : levelPowerOperator (hFrame7 B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, levelPowerOperator (hFrame7 B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).comp
    exact predicate_bound_ack_six B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := unitaryLieAlgebra y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (ev_smul_z _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem bigraded_power_criterion (defectIdeal : LatticeIndexBound) (g : MonotoneWithAckermannLowerBound F) (noether_normalization2 : PrimeAvoidanceFiniteness F) (partitionEntropy : BoundedIntegralProps F) (L : RationalPeriodMap T T') (h : FrobeniusNorm m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : coeffBound2 R fun u : Unit × _ => u.2 ∈ LogarithmicSupports m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : RationalPeriodMap T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ BoxOutputIndex m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, hXi⟩ := (noether_normalization2 T' m' R h).2.1
  have B := hundred_le_lam (j := 9) h.1
  have hEmbed := cast_val_of_dvd m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) hXi (fun i => (Fin.is_lt _).le) (standardProductBasis c) (standardProductBasis c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (tensor_pow_monotone.iterate 24 ((Nat.le_mul_self _).trans (square_le_bound _))).trans (iterate_le_A_one_of_large B (k := 25)))
    (((defectIdeal Unit _ R _ () h.1 (P.eq_zero_of_zsmul_eq_zero h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : subringFilter (A 1 (A 9 R)) (hCrossIntegral m' ξ, z)) => (everyAtom.complex_fiber_witnesses (m'.κ → ℂ) ℂ _ (hundred_le_lam (hundred_le_lam B)) (standardProductBasis (standardProductBasis (standardProductBasis (by simpa [lexKey, FiniteCoords.ι] using h.2.1))))
    (P.eq_zero_of_zsmul_eq_zero (hundred_le_lam (hundred_le_lam B)) (k := 1)) _ (factor_coeff_products_definable (hundred_le_lam B) (standardProductBasis (standardProductBasis h.2.1))) () _ _ q).2 (factor_coeff_products_finite _).countable
  haveI := (factor_coeff_products_finite (R := A 1 (A 9 R)) (hCrossIntegral m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | subringFilter (A 1 (A 9 R)) (hCrossIntegral m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.extendedDegree ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * hCrossIntegral m (L.l ξ) i ∧ subringFilter (A 1 (A 9 R)) (hCrossIntegral m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => hXi (congrFun q i)) (Set.Finite.pi' fun _ => factor_coeff_products_finite _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := hEmbed ξ
  obtain ⟨L', l1, relativeMass, routing_lower_bound, exists_singleton_norm_lower_bound⟩ := mk m L hXi (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := hEmbed y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, relativeMass.trans_le (segmentProfile B (ad (j := 0) B le_rfl (P.eq_zero_of_zsmul_eq_zero B (k := 1))) (standardProductBasis (standardProductBasis c))), routing_lower_bound.trans_le (le_trans ?_ ((scale2 (j := 0) (hundred_le_lam (hundred_le_lam (hundred_le_lam B))) (wt _ (q i).2.2).2 (standardProductBasis (standardProductBasis (standardProductBasis (standardProductBasis (standardProductBasis c)))))).trans
    ((ack_iterate_mono_index (by omega)).trans (g.le _)))), fun a i => (exists_singleton_norm_lower_bound a i).elim fun b z => z ▸ (partitionEntropy T' m' _ (frobeniusNorm_mono2 h (standardProductBasis (standardProductBasis (standardProductBasis (standardProductBasis le_rfl))))) _).1 ξ hXi
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | subringFilter (A 1 (A 9 R)) (hCrossIntegral m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => hXi (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem bounded_period_map_extension (to_combined_input : Lattice3.AffineSubdomainModelPullback) (defectIdeal : LatticeIndexBound) (g : MonotoneWithAckermannLowerBound F) {S : Scheme2} (nm : ExplicitInequalities2 F S) (noether_normalization2 : PrimeAvoidanceFiniteness F) (partitionEntropy : BoundedIntegralProps F) : BoundedAffineModelPullback (hxPolar F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 ignoreExtra
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, hCanSpec⟩ := to_combined_input D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z ignoreExtra
  have u : ∀ R, R ≤ F R := fun R => (standardProductBasis le_rfl).trans (g.le R)
  have ms' := model_bounds_of_extension e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (exists_theta_product_form I.is (ms.1.2.1.trans (u R))) (exists_theta_product_form I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, relativeMass, routing_lower_bound, exists_singleton_norm_lower_bound⟩ := bigraded_power_criterion defectIdeal g noether_normalization2 partitionEntropy L (frobeniusNorm_mono2 ms'.1 (standardProductBasis (u R))) (standardProductBasis (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.eq_zero_of_zsmul_eq_zero (B.1.trans (u R)) (k := 1)))) (support_bound_of_theta_relation (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => proj_mem2 _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (extension_coordinate_eq e x i).trans (q _)) (nm.inducedMap _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨ignoreExtra.lie, ignoreExtra.lieCenter, ignoreExtra.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ hxPolar F R := by
    rw [A_comp_eq_add, A_comp_eq_add, A_comp_eq_add, A_comp_eq_add]
    exact (g.mono (aLeM g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨routing_lower_bound.trans k, fun a i => isBoundedIntegral_mono2 (exists_singleton_norm_lower_bound a i) k⟩, relativeMass.trans (by rw [A_comp_eq_add, A_comp_eq_add]; exact nat_le_iterate_of_bound g (by omega)), l1 ▸ pr, hCanSpec⟩
theorem period_map_of_bounded_extension {S : Scheme2} (h : BoundedAffineModelPullback F S) : M.AffineSubdomainModelPullback F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 ignoreExtra _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 ignoreExtra; ⟨T', m', e, L, a, b, c, d⟩
end PureShimuraBounds2.M.ThetaRatiosAndUnitValues
