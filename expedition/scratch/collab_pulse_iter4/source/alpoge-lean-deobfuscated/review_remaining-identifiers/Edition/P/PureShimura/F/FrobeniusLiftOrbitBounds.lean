/- Reading edition
Establishes Frobenius witness data from adapted valuations, Γ-equivariance of the orbit
relation, cross-multiplication identities for chart witnesses, and assembles uniform
bounds and Frobenius congruence orbit lifts from auxiliary inputs.
-/

import P.PureShimura.P.PowerSeriesValuationTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open MvPowerSeries IsLocalRing PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open SquareMatrix3 (IsoData IsAdmissibleData2)
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : IsIntegralAutomorph T} {x y : T.X} {I : LayeredIndex m} {τ : ExponentVector T} {𝓗 : Set T.G}

theorem frobenius_data_of_valuation (G : TaggedIndex m V p) (b : hBound6 m V p s g Φ x I τ) (W : LaurentPoly m V τ w) : IsFrobeniusLiftAt m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, valuation_eq_one_of_unit_constantCoeff W (b.fr _).1 (by rw [b.center2.1.2.2.1, b.pb.1, b.pb.2]; exact valuation_eval_first_coord_eq_one G b.center2.1)⟩,
    fun i l => (W.2 _ (integral_of_small ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem norm2 (inducedMap : GoodReductionBound2) (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) (β : T.G) : ∃ s Φ, encodedChartWitness s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := exists_coordinate_valuation_eq_one G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, hLMem, l1⟩ := exists_div_mem_valuationSubring w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (valuation_eq_one_iff6.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => hLMem (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (inducedMap T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap AlgNumbers T.R c from eq_of_agree_on_eigenvectors fun x => by
      rw [b, termModel.ev_smul_z, map_mul, ev_rho, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ valuation_aeval_le_one (l1 i)), l, by rw [k, div_self hLMem, map_one]⟩
theorem exists_finite_coset_representatives4 (B : IsoData m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => finite_quotient_of_open (m := m) le_rfl (conj_mem_open m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : densityProperty m.Γ (powAct t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((powAct t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem relation_smul_of_mem_gamma {y' : T.X} (h : IsAdmissibleData2 m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : IsAdmissibleData2 m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [ev_smul_of_mem_invariants (m.z_mem_invariants i) a, ev_smul_of_mem_invariants (m.z_mem_invariants i) b]; exact k i⟩

theorem span_le2 (inducedMap : GoodReductionBound2) (binaryEncode : totalVGram) (ge : PrimeToPTorsionGeneration) (hInjective28 : GoodPointStatement) : UniformBounds2 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := exists_adapted_valuation3 hInjective28 G b.center2.1
  have F := frobenius_data_of_valuation G b W
  replace b := b.pb.1
  have J := F.generatorInAdjoin ge hInjective28 G b
  have D := F.exists_scaled_trace_projection G (finiteIndex_inv_lt_and_mem B a).1 b J
  obtain ⟨e, S⟩ := D.sector_and_auxiliary_inputs W.1 (inf_conj_mem_open δ) inf_le_left
  obtain ⟨R, hR⟩ := exists_finite_coset_representatives4 B
  choose d f f1 f2 hCombined3 hConstraint using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.extendedDegree d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → IsAdmissibleData2 m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := norm2 inducedMap G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (frobeniusCrossTerm p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using homogeneous_algebraMap 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := model_hom_ext_of_projection G B a k b b' J (IsFrobeniusLiftAt.generatorInAdjoin ge hInjective28 G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.mem_integral_iff.1 r).1 d (mem_of_integral3 W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (frobeniusCrossTerm p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both using fun i => exists_homogeneous_unit_multiplier G bot_le W.1 mem_invariants_bot2 (o i) ((isHomogeneous_map_iff b').2 (m.hOneLeZ2 i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (zilber_pink_of_orthogonal_to_both i)
    have z := fun i => pow_mem (m.A_top_le_B (V := V) bot_le (m.z_mem2 V i)) p
    have v : (∏ i, t i) * frobeniusCrossTerm p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, degree_mul4 (isHomogeneous_prod2 _ fun i _ => t2 i) (frob_difference_degree_and_invariant b' i l).1, modular_uniform_below_budget (mem_of_integral3 W.1 v) (by rwa [map_mul, valuation_mul_of_valuation_eq_one (by simp [hEstimate13])]),
      fun y u _ h => ((frobenius_minor_valuation_lt_one G.1.ne_zero b' h (fun i => termModel.ev_mem h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, hN⟩ := S.exists_pow_mul_mem_B_bot G binaryEncode b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, hDeg⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := dropUnit le_rfl (mul_mem (mul_mem (mem_B_bot S.mem) (hN i)) P) T.ι (fun _ => mem_of_integral3 W.1) (by simp [S.one, u, hCombined3])
  obtain ⟨k, h3⟩ := h3 _ (degree_mul4 (degree_mul4 hDeg (degree_mul4 (extended_degree_pow hDeg N) ((isHomogeneous_map_iff b).2 (m.hOneLeZ2 i)))) (isHomogeneous_prod2 R fun r _ => f2 r))
  refine ⟨k, ⟨h, mem_top_of_mem_bot G (mem_B_bot h1) (m.mem_integral_iff.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (smallValuationSubmonoid (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, ev_rho]
      exact small (valuation_lt_one_of_ne_one (termModel.ev_mem (o.smul (inv_mem l)).1 (mul_mem (mul_mem (mem_B_bot S.mem) (hN i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (termModel.ev_mem o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => termModel.ev_mem o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := valuation_eq_one_of_mul_eq_one5 (mul_mem (t _ (mem_B_bot S.mem)) (t _ (hN i))) (t _ P) v
  obtain ⟨v1, v2⟩ := valuation_eq_one_of_mul_eq_one5 (t _ (mem_B_bot S.mem)) (t _ (hN i)) v1
  refine ⟨γ, l, ?_, fun β k hK => ?_⟩
  · obtain ⟨I', τ', c⟩ := (hInjective28 T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := relation_smul_of_mem_gamma (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (valuation_eq_one_iff6.1 v2).1
      rw [← valuation_mul_of_valuation_eq_one v2]
      convert (S.integral_and_block_of_mem G binaryEncode hInjective28 c v1 (frob_difference_degree_and_invariant b n i).2 (mem_of_valuation_lt_one (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), termModel.ev_smul_z]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := hConstraint r _ (valuation_eq_one_of_mul_eq_one5 (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using relation_smul_of_mem_gamma hK l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem chart_witness_cross_mul_eq (b : encodedChartWitness s g Φ) (b' : encodedChartWitness s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := eq_of_agree_on_eigenvectors fun x => by
  simp only [map_mul, b _ _, b' _ _, termModel.ev_smul_z]; ring
theorem exists_integral_conjugate (G : TaggedIndex m V p) (l : m.logT A) (le : H ≤ m.Γ) (u : m.IsAdaptedValuation2 V w) (u' : m.IsAdaptedValuation2 V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.fixedPoints A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := finite_quotient_of_open le l.op
  have := Fintype.ofFinite (densityProperty H A)
  choose P hMulBound6 BinaryPolynomial2 using fun q : densityProperty H A => AsympMonotone.T.exists_prime_of_valuation ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => mem_of_integral3 u (rho_mem_B_bot (le q.out.2) b.2)
  obtain ⟨Q, -, hQ⟩ := AsympMonotone.T.exists_prime_of_valuation (T.ι.comp (m.B V A).subtype) w' fun b => mem_of_integral3 u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := densityProperty H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => hMulBound6 i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.mem_integral_iff.1 b.2).1
    have t := fun q : densityProperty H A => rho_mem_B_bot (le q.out.2) b.2
    refine (h (∏ q : densityProperty H A, T.ρ q.out b.1) (m.mem_integral_iff.2 ⟨by simpa [Polynomial.coeff_zero_prod] using coeff_orbit_poly_mem_invariants a 0,
      mem_B_bot_iff_isIntegral.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : densityProperty H A)), rho_one_coset_out a, map_mul]
      exact small ((hQ b).1 r) (mem_of_integral3 u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => modular_uniform_below_budget (mem_of_integral3 u (t q)) fun z => n (Set.mem_biUnion trivial ((BinaryPolynomial2 q b).2 z))
  have a := inv_mem (le q.out.2)
  have hValOne : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => modular_uniform_below_budget (mem_of_integral3 u' (rho_mem_B_bot a b))
    fun z => ((BinaryPolynomial2 q _).1 (k ((hQ ⟨_, l.diagonal_equalizer_stable V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (rho_rho_inv _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, hC3⟩ := exists_small_scalar_rescale G u t
    obtain ⟨e, e1, e2, e3⟩ := exists_valuation_one_mul_mem G l.le u ((IsTrivialOn A).mul_mem ((IsTrivialOn A).algebraMap_mem _) b) c2
    rw [hC3, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.valuation_const_lt_one_iff c).2 c1) (mem_of_mul_mem_of_valuation_eq_one3 (hValOne e e1 e2) (by rw [← map_mul, ← map_mul]; exact mem_of_integral3 u' (rho_mem_B_bot a e3)))
  · obtain ⟨e, e1, e2, e3⟩ := exists_valuation_one_mul_mem G l.le u b (mem_of_valuation_eq_one2 t)
    rw [← valuation_mul_of_valuation_eq_one (hValOne e e1 e2), ← map_mul T.ι, ← map_mul]; exact hValOne _ e3 (by simp [e2, t])

theorem frobenius_orbit_lift_of_inputs (inducedMap : GoodReductionBound2) (ge : PrimeToPTorsionGeneration) (hInjective28 : GoodPointStatement) (intervalProjection2 : integral_expansion_and_rigid_ring_maps) (cn : lift_preserves_integral_frob_congruence) : FrobeniusCongruenceOrbitLift := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a hA b' c ⟨u, -, -, -, h⟩ σ Ψ A hAProp hStab lv eA
  obtain ⟨w, W, -⟩ := exists_adapted_valuation3 hInjective28 G hA.center2.1
  obtain ⟨w', W', k⟩ := exists_adapted_valuation3 hInjective28 G c
  have F := frobenius_data_of_valuation G hA W
  have b := hA.pb.1
  have t := c.2.2.1
  have z := valuation_eval_first_coord_eq_one G c
  set i := I' 0
  have zp := fun l => (pow_prime_mem_derivSubring (valuation_prime_lt_one3 G) ((hInjective28 T m V p G y).2 I' τ' c (intCastMatrixHom m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, termModel.ev_smul_z, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, termModel.ev_smul_z, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, Condition V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (chart_witness_cross_mul_eq b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, rescaleRange V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (integral_of_small (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := valuation_eq_one_of_sub_lt_one (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from iota_injective (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := norm2 inducedMap G W'.1 δ
  have F₁ : IsFrobeniusLiftAt m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : Condition V (u * τ' (frobeniusCrossTerm p Φ l n)) := by
      convert small_sub (small_mul_integral (h l) (zp n)) (small_mul_integral (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, intCastMatrixHom]; ring
    convert valuation_mul_lt_one_right (o i) ((k _ _ u (integral_of_small this) (h1 i) (not_block_of_unit_constantCoeff (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * chart_witness_cross_mul_eq b b₁ i l - m.z l ^ p * chart_witness_cross_mul_eq b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.exists_normal_level_subgroup ((T.up A lv.1).2.1 _ (conj_mem_open lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := exists_integral_conjugate G l (H := m.Γ ⊓ powAct δ m.Γ) inf_le_left W.1 W'.1 fun f r q => valuation_lt_one_of_coeffs T.ι fun j => eq_zero_of_zsmul_eq_zero G (finiteIndex_inv_lt_and_mem B a).1 b b₁
    (F.generatorInAdjoin ge hInjective28 G b) (F₁.generatorInAdjoin ge hInjective28 G b₁) (m.mem_integral_iff.1 (termModel.coeff_torusConjugate_mem_B r j)).1 (coeff_torusCoaction_homogeneous f j) (mem_of_integral3 W.1 (termModel.coeff_torusConjugate_mem_B r j)) (grw W'.1 r q j)
  obtain ⟨hBaseCase, hBaseCaseAux⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) hStab lv eA
  replace intervalProjection2 := (intervalProjection2 T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := chart_smul G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => map_mem_invariants_inf_conj b (m.z_mem_invariants l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (valuation_eq_one_iff6.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [termModel.ev_smul_z, ← b, ev_smul_of_mem_invariants (map_mem_invariants_inf_conj b (m.z_mem_invariants l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.CoordinateFamily V y' := fun y' q => termModel.membership_iff.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (mem_of_valuation_lt_one (q l)) (pow_mem (c.1.1 l) p),
      (termModel.membership_iff.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => valuation_eq_one_of_sub_lt_one (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (hInjective28 T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.A_top_le_B lv.2.1 (m.z_mem2 V l))
    rwa [← mv _ (mem_invariants_of_le2 lv.2.1 (m.z_mem_invariants l)), hStab.2.1, ev_smul_of_mem_invariants (m.z_mem_invariants l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [eq_sum_coefficients f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := termModel.coeff_torusConjugate_mem_B ((hBaseCase f).1 d) j
  have hCo : T.extendedDegree j (co f j) := coeff_torusCoaction_homogeneous f j
  generalize co f j = f at d hCo ⊢
  have d' := (hBaseCase f).2 d
  have hLevelAux5 := hStab.1.2.1 j f hCo
  have hLevelMem := fun l => mem_invariants_of_le2 (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (map_mem_invariants_inf_conj (H := m.Γ) b (m.z_mem_invariants l))
  have D := (hBaseCaseAux j f d hCo).2 i
  rw [pow_one] at D
  have D := (g2 _ ((IsTrivialOn N).sub_mem ((IsTrivialOn N).mul_mem ((IsTrivialOn N).pow_mem (mem_invariants_of_le2 l.le (m.z_mem_invariants i)) _) (mem_invariants_of_le2 le (map_mem_invariants_inf_conj b (m.mem_integral_iff.1 d').1)))
    ((IsTrivialOn N).mul_mem ((IsTrivialOn N).pow_mem (hLevelMem i) j) ((IsTrivialOn N).pow_mem (mem_invariants_of_le2 (le.trans inf_le_left) (m.mem_integral_iff.1 d).1) p)))).1
    ((W.2 _ (integral_of_small D)).2.2 D)
  have U := (g2 _ (hLevelMem i)).2 (F.num2 (W.1.eq_one_of_unit (a := intCastMatrixHom m V i) fun v => (termModel.exists_coordinate_polynomial c.1.1 v).ne z))
  rw [φ] at U
  have hPowMem := fun {F : productCoeff T ℂ} (h : rescaleRange V F) n => integral_iff_mem.2 (pow_mem (integral_iff_mem.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert integral_sub6 (integral_mul3 (hPowMem (zp i) j) ((integral_of_frobenius_lift_mul_pow G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ hLevelAux5 (intervalProjection2 _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (integral_mul3 (hPowMem (h1 i) j) (hPowMem (intervalProjection2 _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, intCastMatrixHom, φ, m.z_mem_invariants i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using hPowMem (h1 i) j) (not_block_of_unit_constantCoeff (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, mem_of_valuation_eq_one2 h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.mem_integral_iff.1 d).1, ← valuation_mul_of_valuation_eq_one z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (termModel.ev_mem c₁.1.1 d) p)))
    (valuation_mul_lt_one_right (mem_of_valuation_eq_one2 z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.z_mem_invariants i _ (inv_mem g1.1), ev_rho, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from hLevelAux5 r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end PureShimura2.hwLe
