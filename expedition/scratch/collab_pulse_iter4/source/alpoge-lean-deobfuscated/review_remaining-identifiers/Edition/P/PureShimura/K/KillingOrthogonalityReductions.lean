/- Reading edition
Transfers Killing orthogonality from rational subspaces to their real spans, characterizes
vanishing of the shift derivation via centralizers, and combines chart and Galois
hypotheses into reduction statements.
-/

import P.PureShimura.R.RoutingSymmetryAndKillingCasts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)

variable {D : Datum2} {u u' : ℕ → SquareMatrix D.n ℤ} {y : Vec2 D.n ℝ}

theorem killing_cast_eq_zero_of_orth {U : RationalSubspace D.n} {r : Vec2 D.n ℚ} (o : ∀ a ∈ U, bounded_generated_field_properties D r a = 0) {w : Vec2 D.n ℝ} (hw : w ∈ project2 U) :
    bounded_generated_field_properties D (countable_algebraicClosure_rat r) w = 0 := by
  have z := PrimeFiltrationFamily.map_real_span_mem (Matrix.toLinearMap₂' ℝ (killingMatrix2 D.L ℝ) (countable_algebraicClosure_rat r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', PrimeFiltrationFamily.killing_pairing_rat_cast_real, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem reduction_main2 (m0 : FrobeniusNorm) (hIgnore : Transfer4) (hk : ProjectiveHeightLaws) (el : SpecialPointFixingAutomorphism) : ChartVariationExists := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, hLast⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, b2, first_index_card_le_two_pow_T, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (hIgnore D u u' w).2.2.1 a _ (hLast ▸ (hIgnore D u u' w).2.2.2 α β Q b2)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : realMatrix (β - 1) = realMatrix β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [IsKilledByAd, ad_mul_vec_antisymm, ad_rat_cast_real, ← c2, mul_comm, map_mul, ratMatrixToReal_mul, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← first_index_card_le_two_pow_T, sub_self, mulVec_zero, neg_zero]

theorem chart_reduction_assembly : PositiveFormRigidityReduction := by
  intro hTraj m0 hIgnore sp pc reduction_main2 D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (correspondenceOfDatum C) σ y y u m).1
  obtain ⟨hy, -, hThird, -⟩ := C.wf _ _ _ _ m
  have l1 := (hIgnore D u u' w).1
  let c : Vec2 D.n ℤ →+ Vec2 D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.lieCenter (D.partner y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, shareChannel u (matrixCentralizer a.1) (matrixCentralizer b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := reduction_main2 D (correspondenceOfDatum C) σ y y u _ (pc D D C C) m ((mem_partner_subalgebra_iff hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (mem_partner_subalgebra_iff hy).2 h1⟩, h2, h3⟩
  have key := hTraj A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -bounded_generated_field_properties D a.1 b.1) fun b b' => by
      rw [← neg_add, bounded_generated_field_properties, bounded_generated_field_properties, bounded_generated_field_properties, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -bounded_generated_field_properties D (a.1 + a'.1) b.1 = -bounded_generated_field_properties D a.1 b.1 + -bounded_generated_field_properties D a'.1 b.1 by rw [bounded_generated_field_properties, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (killing_symm (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (countable_algebraicClosure_rat (matrixCentralizer a.1)) ((mem_partner_subalgebra_iff hy).1 a.2) (by
        rw [bounded_generated_field_properties, PrimeFiltrationFamily.killing_pairing_rat_cast_real, show _ ⬝ᵥ _ = _ from killing_cast_int a.1 a.1]; exact_mod_cast e)
      simpa [countable_algebraicClosure_rat, matrixCentralizer] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [killing_cast_int, killing_cast_int] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (hThird i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.lieCenter (D.partner y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (mem_partner_subalgebra_iff hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : RationalSubspace D.n} (h : D.TorsionMatrixCompatibility U y) (a : Vec2 D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, bounded_generated_field_properties D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (killingMatrix2 D.L ℚ)).orthogonal U → ∀ x ∈ U, bounded_generated_field_properties D z x = 0 := fun z hz x hx =>
    (killing_symm z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (killingMatrix2 D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', killing_symm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => PrimeFiltrationFamily.trace_form_nondegenerate h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem shift_derivation_eq_bot_iff : D.shiftDerivation (D.partner y) = ⊥ ↔ D.partner y ≤ D.lieCenter (D.partner y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => mem_centralizer_iff2.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ mem_centralizer_iff2.1 (h ha) x hx⟩
theorem le_centralizer_comm {U : RationalSubspace D.n} : U ≤ D.lieCenter (D.lieCenter U) := fun a ha => mem_centralizer_iff2.2 fun x hx => by
  rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 hx a ha, neg_zero]

theorem galois_reduction_assembly : InertiaFinitenessReduction := by
  intro m0 k hIgnore sp pc reduction_main2 rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (correspondenceOfDatum C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := can_route_symm w
  rw [shift_derivation_eq_bot_iff] at cm
  have h1 : ∀ a ∈ D.lieCenter (D.partner y), ∃ a' ∈ D.lieCenter (D.partner y'), shareChannel u a a' := fun a h =>
    (reduction_main2 D (correspondenceOfDatum C) σ y y' u a (pc D D C C) m ((mem_partner_subalgebra_iff hy).1 h)).imp fun _ e => ⟨(mem_partner_subalgebra_iff hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.lieCenter (D.partner y'), ∃ a' ∈ D.lieCenter (D.partner y), shareChannel u' a a' := fun a h =>
    (reduction_main2 D (correspondenceOfDatum C) _ y' y u' a (pc D D C C) m' ((mem_partner_subalgebra_iff hy').1 h)).imp fun _ e => ⟨(mem_partner_subalgebra_iff hy).2 e.1, e.2⟩
  have c1 := (hIgnore D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((hIgnore D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.lieCenter (D.lieCenter (D.partner y)) ≤ D.lieCenter (D.partner y) from fun z hz => mem_centralizer_iff2.2 fun x hx =>
    mem_centralizer_iff2.1 hz x (cm hx))] at r2
  have hEq := le_centralizer_comm.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', shift_derivation_eq_bot_iff.2 hEq⟩, (hIgnore D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (compatible_of_admissible (admissible_minimal_subspace hy')) a'
  have hSubMem := sub_mem a1 (hEq s1)
  obtain ⟨b, b2, first_index_card_le_two_pow_T⟩ := h2 _ hSubMem
  replace first_index_card_le_two_pow_T := ((hIgnore D u' u w').1 _ _ first_index_card_le_two_pow_T).1
  have e1 := rc D C σ y y' u _ _ m ((mem_partner_subalgebra_iff hy).1 b2) first_index_card_le_two_pow_T
  rw [show bounded_generated_field_properties D y' (countable_algebraicClosure_rat (a' - s)) = 0 from (killing_symm _ _).trans (killing_cast_eq_zero_of_orth s2 (admissible_minimal_subspace hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.partner y ≤ D.partner y ⊓ LinearMap.ker (toBilin' (killingMatrix2 D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [mem_centralizer_iff2.1 (cm hz.1) x hx.1]; exact zero_mem _, realSpan_inf.ge ⟨(admissible_minimal_subspace hy).2.2, mem_real_span_iff_rho_add_central.2 fun φ => by
      have := congrArg φ ((killing_symm _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, countable_algebraicClosure_rat, killingMatrix2, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : bounded_generated_field_properties D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((hIgnore D u u' w).1 _ _ first_index_card_le_two_pow_T).2.2.1 _ _ a2).2.2.1] at e2
  have hSp := ((sp D).2 y' hy').2.1 _ ((mem_partner_subalgebra_iff hy').1 hSubMem) (by
    rw [bounded_generated_field_properties, PrimeFiltrationFamily.killing_pairing_rat_cast_real, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun hSp i))
  exact ⟨_, s1, a2⟩

end PureShimura2.LinearGroup.CoordinateAgreement
