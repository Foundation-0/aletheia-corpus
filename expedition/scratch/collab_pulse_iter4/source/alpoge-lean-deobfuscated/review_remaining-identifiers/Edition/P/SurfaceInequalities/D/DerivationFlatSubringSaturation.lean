/- Reading edition
Shows residue maps detect nonunits under compatible valuations, defines the subring of
valuation elements whose derivative is a nonunit, proves it saturated, and assembles a
core statement.
-/

import P.SurfaceInequalities.L.LocalIndependenceAndUniformizers
import P.SurfaceInequalities.S.ScaledLevelEstimatesAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice

open ValuedFunctionFields Coordinates4 Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem residue_eq_zero_iff_map_mem_nonunits (h : Scheme.IsCompatible6 Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, algebraMap_mem_nonunits_iff h, ValuationSubring.coe_mem_nonunits_iff]

theorem residue_eq_of_sub_mem_nonunits (h : Scheme.IsCompatible6 Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_map_mem_nonunits h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem HasLocalDenominatorsIn.up {A B : Set E} (h : HasLocalDenominatorsIn A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : IsClosedUnderInversionAwayFromNonunits V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, hsSpec8⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (algebraMap_mem_nonunits_iff fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ hsSpec8)
  rwa [map_mul, inv_mul_cancel_left₀ (ne_zero_and_inv_mem_of_not_nonunit s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (mul_mem_nonunits_of_right a.1 b.2) (mul_mem_nonunits_of_right b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem flat_isSaturated (D : Derivation E K K) : IsClosedUnderInversionAwayFromNonunits V (flat V D) := fun s a b =>
  ⟨(ne_zero_and_inv_mem_of_not_nonunit b).2, D.leibniz_inv s ▸ mul_mem_nonunits_of_right (neg_mem (pow_mem (ne_zero_and_inv_mem_of_not_nonunit b).2 2)) a.2⟩

end

structure CoordinateFamily {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra Qbar K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring Qbar) where
  i : Fin n
  P : Place5 Qbar K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap Qbar K (π b) ∈ P.R.nonunits

theorem core_of_lifting_and_scaling : CoreReduction2 := by
  intro hS hL hAux sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he heAux
  replace hAux := fun j => hAux F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have hSLProp := ((rounding_balance_identity hS hL).varietyBounds F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap Qbar K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have hPhiAlgebraMap : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F Qbar a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F Qbar K a)
  have hPhiBMemA : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have hValComap : ∀ W : ValuationSubring K, Scheme.IsCompatible6 Q W → Scheme.IsCompatible6 O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from hPhiAlgebraMap a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    algebraMap_mem_nonunits_iff fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have regular_functions_locally_clear_denoms : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → IsClosedUnderInversionAwayFromNonunits W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.regular_functions_locally_clear_denoms i j).1.up (fun x l => a (hPhiBMemA i x l)) (fun x l => b (hPhiBMemA j x l)) s
      fun x l => k (hPhiBMemA j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.regular_functions_locally_clear_denoms i j).2 (W.comap φ) (fun x l => a (hPhiBMemA i x l)) fun x l => b (hPhiBMemA j x l)
  have exists_dualising_nodal_derivation2 : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.exists_dualising_nodal_derivation2, map_div₀, hd]
  have gen : ∀ j (P : Place5 Qbar K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.order3 (φ (θ j)) = -X.K P := fun j P h => by
    have o : SmoothCurveData.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from hPhiAlgebraMap a ▸ P.algebraMapMem _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (hPhiBMemA j x l)
    obtain ⟨b, hbMem27, hbEq9⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at hbEq9
    refine ⟨⟨⟨b, hbMem27⟩, exists_dualising_nodal_derivation2 j _ ▸ hbEq9⟩, ?_⟩
    obtain ⟨z, D, hProdMem13, -, hzNotMem6, hzCond3, hSpecAux, hSpecExtra⟩ := uniformizer5 hL X P
    have sp := pluriform_transfer_reduction_proof.mem_span_of hS hK hadj
    have := (hS.familyData F K₀ Qbar K hK pluriform_transfer_reduction_proof.algebraicClosure_isAlgebraic hadj).1
    obtain ⟨y, hyMem41, y2, hySpec⟩ := pluriform_transfer_reduction_proof.exists_regular_base_element_deriv_unit (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.algebraMapMem a) l) (sp a))) hProdMem13 D hzNotMem6
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y hyMem41
    rw [map_div₀, ← hd, hzCond3, hL.hMemIff, P.upperTail_iff_of_ne_zero (div_ne_zero (mul_ne_zero hSpecAux y2) (t0 j)),
      P.order_div9 hL.existence3 (mul_ne_zero hSpecAux y2) (t0 j), hL.existence3 _ _ _ _ _ hSpecAux y2] at l
    rw [hzCond3, mul_comm, mul_div_assoc] at hbEq9
    have := mt (mul_mem_nonunits_of_right (pluriform_transfer_reduction_proof.deriv_mem_of_uniformizer_deriv_eq_one hL P hProdMem13 D hzNotMem6 _ (h' hbMem27))) hbEq9
    rw [← order_ge_one_iff_mem_nonunits hL, P.upperTail_iff_of_ne_zero (div_ne_zero hSpecAux (t0 j)), P.order_div9 hL.existence3 hSpecAux (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have hPhiMapO : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (hPhiAlgebraMap a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have hMuTmul : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have hMuInj : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, hMuTmul, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using hMuTmul j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using hMuTmul j ⟨a, k⟩ 1⟩
  choose V hV using fun P : Place5 Qbar K => exists_valuation_of_residue_surjective Q P.algebraMapMem fun a k =>
    ⟨_, (order_ge_one_iff_mem_nonunits hL ..).1 (P.sub_val_upperTail hL.valMul ((hL.hMemIff ..).1 k))⟩
  have on : ∀ p : CoordinateFamily K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).four_point_height_bound a).2
  have hFamProp := fun (p : CoordinateFamily K B Q) b => mem_nonunits_of_le (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : CoordinateFamily K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := hAux j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (order_ge_one_iff_mem_nonunits hL ..).1 (P.sub_val_upperTail hL.valMul (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have hFamSub : ∀ p p' : CoordinateFamily K B Q, (∃ j, A j ≤ commonResidueSubring Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := regular_functions_locally_clear_denoms p.i j _ _ (on p) (fun x l => (k l).1) (controlledApprox_isSaturated (hV _).four_point_height_bound (hV _).four_point_height_bound) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (hPhiBMemA _ b b.2)
      move (hV _).four_point_height_bound (hV _).four_point_height_bound (hFamProp p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, haProp, rel, ⟨q₀, unit⟩, node⟩ := exists_separated_relation_with_unit_coeff (fun (p : CoordinateFamily K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ commonResidueSubring Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨hMap5, hRatio22⟩ := hFamSub p p' k
      have u0 := ratio _ _ _ (on p') hMap5
      obtain ⟨-, -, u, u1, huUnit2, -⟩ := (hV _).controlled_approx_of_same_point u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (residue_eq_of_sub_mem_nonunits (hV _).four_point_height_bound (hRatio22 _) ?_).trans (map_mul _ _ _)⟩
      convert mul_sub_mul_mem_nonunits (mul_mem u0 u0) (on p' (hPhiBMemA _ _ (g _ j).2)) (mul_sub_mul_mem_nonunits u0 u0 huUnit2 huUnit2) (hFamProp p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (dvr_finite_residue F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (algebraMap_mem_nonunits_iff hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have hVarpiNeZero : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 huUnit2 using h
        obtain ⟨v, hvSpan⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, hyMem41, y2⟩ := AdaptedIntegrality.descentMultiplicity hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (hvSpan.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ hVarpiNeZero)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (hvSpan.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (huUnit2 i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ hVarpiNeZero (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, hSubring3, hNonunit2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (hPhiBMemA i _ (g i l).2)
      obtain ⟨k, hMap5, ⟨ε, hEpsProp, hEpsAux⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := mul_mem_nonunits_of_right (mul_mem l (hSubring3 ((B i).algebraMap_mem y))) (hNonunit2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact one_not_mem_nonunits2 this, fun l => hSubring3 ((B i).algebraMap_mem ⟨x, l⟩)⟩, hSubring3⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [hMuInj i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.hMemIff ..).1
          (le i P.R.toSubring (fun b k => (hL.hMemIff ..).2 (h b k)) (fun a _ => P.algebraMapMem a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ hMap5
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, hMuInj i ?_⟩
        rw [map_mul, hMuTmul, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => hPhiBMemA i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (hPhiMapO i a))).trans (hEpsProp _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => hEpsAux ?_⟩
      rw [show (⟨_, hMap5⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, hMuTmul, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, hEpsProp, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => heAux l l' fun b => by
      obtain ⟨hMap5, hRatio22⟩ := hFamSub ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (hFamProp ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, hsSpec8⟩ := (S.regular_functions_locally_clear_denoms (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => hMap5 (hPhiBMemA _ x k))
        (fun x k => o (hPhiBMemA _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, hsSpec8⟩, fun z => s2 ((cm ..).1 ((nonunits_iff_of_sub (o' ⟨s, s1⟩)).2
        ((residue_eq_zero_iff_map_mem_nonunits (hV _).four_point_height_bound).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine residue_eq_of_sub_mem_nonunits (hV _).four_point_height_bound ?_ (o' _)
      simpa using mul_sub_mul_mem_nonunits (o (hPhiBMemA _ s s1)) (hMap5 (hPhiBMemA _ _ b.2)) (o' ⟨s, s1⟩) (hRatio22 b)) (by simpa only [← hr] using dep)
  have hOnLe := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := finite_poles2 hL (P := fun q => (p q).P) (fun q q' k => haProp q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).controlled_approx_of_same_point (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (hOnLe q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (hSLProp ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, hPhiAlgebraMap, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have hRatioMulEq : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine false_of_uniform_scalar_bound (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => haProp q q' ⟨j, k⟩) (fun W k => (S.cover _ (hValComap W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) regular_functions_locally_clear_denoms (fun j W hSubring3 hNonunit2 => ?_) (fun j ⟨W, hSubring3, hNonunit2⟩ z hProdMem13 hzNotMem6 hzCond3 => ?_)
    (fun j q k z hProdMem13 hzNotMem6 => ?_) fun k s s1 s2 hsSpec8 => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (hPhiMapO j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, hsSpec8⟩ := S.is_ample_iff_is_stable_of_nodal_cover _ (hValComap W hSubring3)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => hPhiBMemA j _ (s1 j).1, (hsSpec8 _ j fun x k => hNonunit2 (hPhiBMemA j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => hNonunit2 (hPhiBMemA j x k)) s2 (controlledApprox_isSaturated hSubring3 hSubring3) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(hSubring3 a).2 l, (hSubring3 a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (hsSpec8 _ j fun x l => k (hPhiBMemA j x l)).2 l y⟩
  · obtain ⟨k, hMap5, -, U, u1, huUnit2, hUExtra, b, hbMem27, hbEq9⟩ := (sc j).1 ⟨_, hValComap W hSubring3, fun x k => hNonunit2 (hPhiBMemA j x k)⟩ _ hzCond3 fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.hMemIff ..).2 (h b k)) fun a _ => P.algebraMapMem a
      rw [← hL.hMemIff]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact hRatioMulEq _ j z ▸ mul_mem (ratio _ _ _ h' (hOnLe q)) ((mem_iff_of_sub_mem_nonunits (f2 q z (hzNotMem6 q h'))).2 (mul_mem ((p q).P.algebraMapMem _)
          (deriv_div_mem_of_neg_canonical_order hL (t0 _) (gen _ _ (hOnLe q)).2 (h' hProdMem13))))
      · exact mul_mem ((hL.hMemIff ..).2 (add_neg_cancel (X.K P) ▸ P.bounded_mul67 hL.existence3 (f1 P k) (.inr (gen j P h').2.ge)))
          (h' hProdMem13)
    rw [Algebra.smul_def, ← mul_assoc] at hMap5 hUExtra
    exact ⟨k, hMap5, U, u1, le j U.toSubring huUnit2 fun a => (u1 a).2, hUExtra, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (hPhiBMemA j b hbMem27); hbEq9 a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine hRatioMulEq _ j z ▸ mul_mem_nonunits_of_right (ratio _ _ _ k (on _)) ((nonunits_iff_of_sub (mem_nonunits_of_le (hV _).le (f2 q z hzNotMem6))).2 (e z ▸
      (regular_functions_locally_clear_denoms j _ _ _ k (on (p q)) (flat_isSaturated _) (le _ _ (fun b l => ⟨on _ (hPhiBMemA _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) hProdMem13).2))
    rw [e, exists_dualising_nodal_derivation2 _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ mul_mem_nonunits_of_right (on _ (hPhiBMemA _ _ (δ _ _).2))
        ((residue_eq_zero_iff_map_mem_nonunits (hV _).four_point_height_bound).1 ((residue_eq_zero_iff _).2 h))
    · refine mul_mem_nonunits_of_right (k (mQ j _ (a q).2)) ((nonunits_iff_of_sub (hFamProp _ _)).2 ((residue_eq_zero_iff_map_mem_nonunits (hV _).four_point_height_bound).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize hOnLe q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (eq_zero_of_algebra_map_mem_nonunits p.P.algebraMapMem (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [hPhiMapO]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [hMuTmul, ρ, mul_sub, c, φ, π] using mul_mem_nonunits_of_right (p.P.algebraMapMem a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (hsSpec8 _ (sub_mem (hPhiBMemA _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine mem_of_mul_mem_of_not_mem_nonunits (mul_not_mem_nonunits (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((nonunits_iff_of_sub (mem_nonunits_of_le (hV _).le σ2)).trans
      (algebraMap_mem_nonunits_iff (hV _).four_point_height_bound)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ hOnLe).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, exists_dualising_nodal_derivation2] at this
      convert mul_mem_nonunits_of_right (p.P.algebraMapMem k) (add_mem (mul_mem_nonunits_of_right (hOnLe s1) this) (mul_mem_nonunits_of_right (p.P.algebraMapMem (a q₀))
        (mul_sub_mul_mem_nonunits (hOnLe s1) (hOnLe (hPhiBMemA _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := exists_tensor_lift_of_leibniz π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (hMuInj _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, hMuTmul, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice
