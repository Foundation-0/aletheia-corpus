/- Reading edition
Defines the generic integer polynomials whose vanishing encodes the determinant and
interpolation conditions. It proves their evaluation compatibility and tower complexity
bounds, with growth estimates and a final real inequality combination.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.I.IteratedFormHeightsOverBaseField
set_option autoImplicit false

namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P
variable [HeightEliminationData]
open MvPolynomial hiding funext
open BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta Finset Matrix
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : depth4 M κ δ} {R : ArithmeticDescentData D k j G U} (Γ : BoundedRepresentation R m g₁ g)
abbrev FirstAuxIndex := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev SecondAuxIndex := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev PackedInputIndex := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ FirstAuxIndex Γ ⊕ SecondAuxIndex Γ
abbrev LayeredIndex := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : PackedInputIndex Γ → A)
def VertexInputIndex (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := hFixedPair (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def weightedTensorSum (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, VertexInputIndex Γ u a (T i) i
def ExponentVector : Option (LayeredIndex Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => VertexInputIndex Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => VertexInputIndex Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.selectionMatrix l).1))) * VertexInputIndex Γ u 0 (Γ.selectionMatrix l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * VertexInputIndex Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * VertexInputIndex Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * weightedTensorSum Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * weightedTensorSum Γ u t.1 t.2.1
theorem aeval_generic_eq [Algebra ℤ A] (o) : aeval (R := ℤ) u (ExponentVector Γ X o) = ExponentVector Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (VertexInputIndex Γ X a l i) = VertexInputIndex Γ u a l i := fun a l i =>
    (map_homogeneous_eval3 (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ hFixedPair (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (PackedInputIndex Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [ExponentVector, weightedTensorSum, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] TowerBounded hFixedPair in
theorem generic_badTail (h : M ≤ m) (h' : g₁ ≤ m) (o) : TowerBounded 12 m (ExponentVector Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => card_fun_le_tower card_fin_le_tower (card_fin_le_tower (by have := r a; omega))
  have p : ∀ a l i, TowerBounded 4 m (VertexInputIndex Γ X a l i) := fun a l i => bounded_homogeneous_eval h (by have := a.2; omega) (fun _ => bounded_variable4 _) fun _ => bounded_variable4 _
  have s : ∀ a J, TowerBounded 7 m (weightedTensorSum Γ X a J) := fun a J => bounded_sum22 (c a 4) fun T => (bounded_variable4 _).mul (bounded_prod21 card_fin_le_tower fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [ExponentVector]
  · exact (TowerBounded.mul (j := 9) (bounded_prod21 (card_prod_le_tower card_fin_le_tower card_fin_le_tower) fun _ => bounded_variable4 _) (TowerBounded.mul (bounded_prod21 card_fin_le_tower fun a => (bounded_det4 (card_fin_le_tower (by have := r a; omega))
      fun _ _ => p _ _ _).mul (bounded_det4 (c a 2) fun _ _ => bounded_variable4 _)) (bounded_prod21 (card_option_le_tower (card_sigma_fin_two_le_tower fun a => c a 3)) fun _ => bounded_variable4 _))).up
  · exact (TowerBounded.sub2 (j := 5) (p _ _ _).up ((bounded_variable4 _).mul (p _ _ _))).up
  · exact (((bounded_variable4 _).mul ((bounded_variable4 _).mul (p _ _ _))).sub2 (bounded_sum22 card_fin_le_tower fun _ => (bounded_variable4 _).mul (p _ _ _))).up
  · exact (((bounded_variable4 _).mul (s _ _)).sub2 ((bounded_variable4 _).mul (s _ _))).up
theorem HasLocalSubmoduleApproximation {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (T_le_tower_one a x).trans (slotDegree_mono2
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (le_T_of_le_T (mul_le_tower_succ (j := 0) (m := x) special_sets_and_minimal_closure special_sets_and_minimal_closure))) 1)
theorem monotone_W {x y : ℕ} (h : x ≤ y) : W x ≤ W y := slotDegree_mono2 (T_mono le_rfl h) 1
theorem self_le_W (x : ℕ) : x ≤ W x := (self_le_T 0 x).trans (HasLocalSubmoduleApproximation zero_le)
theorem three_step_bound_combination {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (w0 : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l w0]) e0

attribute [local irreducible] W SupplementaryConsequences.T hFixedPair algebraicTupleLogHeight in
set_option maxHeartbeats 1600000 in
theorem uniform_tensor_bounds_of_local_inputs : special_conjugation_invariance := fun hPowAdjoint gen hInduction hCeilLtSize M κ δ D k G ok k' j m G₀ U hLevelSteps hMulAdd hCVar hRegular g1 hPlaceExt low R => by
  have hOkLe := ok.le
  have l1 := R.le
  have hBoundTrans := (self_le_T 50 j).trans hCVar
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) hMulAdd m hCVar (hPowAdjoint M κ δ k' j G₀ U D R (by omega) hMulAdd)
  obtain ⟨nil, snoc⟩ := hInduction M κ δ k' j G₀ U D R (by omega) hMulAdd (W (W m)) hRegular
  have hGammaLe := Γ.le.trans hCVar
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => card_fun_le_tower card_fin_le_tower (card_fin_le_tower (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.coeff_weight_le a).trans (mul_le_tower_succ special_sets_and_minimal_closure ((add_assoc _ _ _).trans_le (add_le_tower_succ special_sets_and_minimal_closure special_sets_and_minimal_closure)))
  obtain ⟨c, φ, H⟩ := hCeilLtSize Γ.L _ _ (FirstAuxIndex Γ) (SecondAuxIndex Γ) (LayeredIndex Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.IsUniformizingCoord Γ.v
    (finiteIndex R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (ExponentVector Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => intStep R (Γ.w a) m X) R.b ok.deg Γ.boundedPolyCount_bound Γ.weightedColumnBlocks
    (le_T_of_le_T (add_le_tower_succ (j := 8) (add_le_tower_succ (add_le_tower_succ (card_sum_le_tower (card_sigma_fin_two_le_tower fun a => card_prod_le_tower (card_fin_le_tower (by have := r a; omega)) (card_fun_le_tower card_fin_le_tower (card_fin_le_tower (by have := a.2; omega))))
      (card_sum_le_tower (card_prod_le_tower (card_prod_le_tower card_fin_le_tower card_fin_le_tower) (card_option_le_tower card_fin_le_tower)) (card_sigma_fin_two_le_tower fun a => card_prod_le_tower (cf a 0) (cf a 0)))) (card_option_le_tower (card_sigma_fin_two_le_tower fun a => cf a 2))) (pow_le_tower_add_two2 special_sets_and_minimal_closure special_sets_and_minimal_closure))
      ((Fin.sum_univ_two _).trans_le (add_le_tower_succ (add_le_tower_succ (cf 0 4) (card_prod_le_tower (card_option_le_tower card_fin_le_tower) (card_fun_le_tower card_fin_le_tower card_fin_le_tower))) (add_le_tower_succ (cf 1 4) (card_prod_le_tower (card_option_le_tower card_fin_le_tower) (card_fun_le_tower card_fin_le_tower card_fin_le_tower)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (generic_badTail Γ (by omega) hCVar o).up) (fun a o => (bounded_fibre_interp_int R (by omega) (by omega) le_rfl le_rfl (le_T_of_le_T (wl a m (by omega))) o).up)
    (fun o => by
      rw [aeval_generic_eq]
      rcases o with _ | l | w | t <;> simp only [ExponentVector, weightedTensorSum, VertexInputIndex, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.hSupport20 l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (aeval_fibre_interp_int R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → BaseField) → PackedInputIndex Γ → Qbar, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : BaseField) : Qbar)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → BaseField) (h : ∀ i, (fun l => (z i l : Qbar)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : Qbar)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [aeval_generic_eq, aeval_fibre_interp_int] at H
  have hkOne : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, algebraicTupleLogHeight ![1, (R.b i : Qbar)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : Qbar)] = algebraMap BaseField Qbar ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.PolynomialHeightBounds.affineHeight_comp_embedding]
    exact R.low i
  have hDeltaPowLe : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((boostedConfig 2 0 ((Le.pairSub special_sets_and_minimal_closure).pow (Le.pairSub special_sets_and_minimal_closure)) le_rfl).trans
    (HasLocalSubmoduleApproximation (x := m) (by omega)))).trans (self_le_W _)
  have lw : ∀ x ∈ D.P 1, algebraicTupleLogHeight x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := monotone_W ((T_comp_le le_rfl).trans (HasLocalSubmoduleApproximation (by omega)))
  have H2 := fun z h (e : ¬ Exceptional2 (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ finiteIndex R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le hkOne hPlaceExt)
    (fun ⟨Q, a, b, d⟩ => e (B.Counting5.reindex2 Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.Construction16.bounded_mono184 ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((ProjPolynomial.affine_height_comp_le _ ![R.e 0, p.2]).trans (lw _ (D.lower_left_trace_eq_zero (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) hDeltaPowLe) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) hkOne))
      exact le_of_eq (congrArg algebraicTupleLogHeight (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have hStep : ∀ l < m, ∀ x, hRelation3 R (W (W m)) l x → ∃ H, D.IsAdapted (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → hRelation3 R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((T_comp_le (k := 2) (by
      have := (self_le_W m).trans (self_le_W _)
      exact add_le_tower_succ (add_le_tower_succ special_sets_and_minimal_closure special_sets_and_minimal_closure) (mul_le_tower_succ special_sets_and_minimal_closure special_sets_and_minimal_closure))).trans (HasLocalSubmoduleApproximation (by omega))), b.2⟩⟩, fun z h => a.2 z (D.lower_left_trace_eq_zero (self_le_W _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, hRelation3 R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, hRelation3 R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (hStep l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.lower_left_trace_eq_zero g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [ExponentVector, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → FinSuccPolynomial M Qbar, ∀ a l, P a l = C.polynomialFromCoefficients fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ is_homogeneous_form _
  have ev : ∀ z a l i, VertexInputIndex Γ (u z) a l i = aeval (fun l => (z i l : Qbar)) (P a l) := fun z a l i => by rw [hP, aeval_homogeneous_form, hu]; rfl
  have huInrInl : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have huInlInr : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X Qbar i)
  have hHomogEval : ∀ Q : FinSuccPolynomial M Qbar, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → BaseField, ExponentVector Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : Qbar)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((add_le_tower_succ (j := 0) special_sets_and_minimal_closure special_sets_and_minimal_closure).trans ((HasLocalSubmoduleApproximation (x := m) (by omega)).trans
        ((self_le_W _).trans (self_le_W _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, hyMem, y2, hyEq⟩ := exists_normalized_point_of_coord_ne_zero a b.2.2
    rw [hyEq, IntegralChangeOfBasis.ev_smul q, IntegralChangeOfBasis.ev_smul d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.lower_left_trace_eq_zero ((self_le_W _).trans g1) y2, hyMem, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.selectionMatrix l,
      (Ideal.Quotient.eq.2 (hHomogEval _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [ExponentVector, ev, huInlInr, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [huInrInl] using (n₀.2.1 a).2, hRelation3 R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    hStep, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : Qbar)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ Qbar D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (hHomogEval (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ Qbar _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [ExponentVector, ev, huInlInr, huInrInl, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((huInrInl z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ Qbar D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [ExponentVector, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => exists_valuation_eq_coordinate O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (valuation_fibre_interp_int R O _ _ _).trans ?_⟩
    rw [max_eq_left (show maxValuation2 O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (right_base_of_compatible_forms R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : Qbar, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ toTensor2 (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (weightedTensorSum Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have hCrossEq : u z (.inr (.inr (some ⟨a, J₀⟩))) * weightedTensorSum Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * weightedTensorSum Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (weightedTensorSum Γ _ a J₀), ← hCrossEq, mul_div_cancel_left₀ _ (n.2.2 _), weightedTensorSum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, huInrInl, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact IntegralChangeOfBasis.ev_smul (hom a _) _ _)
  have hHeightLe : algebraicTupleLogHeight (intStep R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (affineHeight_outer_mul_le (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : Qbar)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => hFixedPair ((fun i => (R.b i : Qbar)) ∘ R.f l) x)^[m] (fun l => (z i l : Qbar)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((affine_height_tensor_le_sum m fun i l => (fun x l => hFixedPair ((fun i => (R.b i : Qbar)) ∘ R.f l) x)^[m] (fun l => (z i l : Qbar)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [affineHeight_pow, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((affine_height_option_le_sum _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := iterate_eq_smul_of_mem_scaled_points R ok m 1 (D.lower_left_trace_eq_zero hDeltaPowLe (h' i).1)
      rw [affineHeight_pow, e]
      exact mul_le_mul_of_nonneg_left ((affine_height_smul_le t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg algebraicTupleLogHeight ht).trans_le ((affine_height_smul_le _ _).trans (le_trans (le_of_eq (congrArg algebraicTupleLogHeight (funext fun J => congrFun (hu z) _))) ((three_step_bound_combination (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add hHeightLe le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans HeightEliminationData.one))))))
  exact_mod_cast (add_le_tower_succ (j := 6) (le_T_of_le_T (add_le_tower_succ (mul_le_tower_succ (mul_le_tower_succ special_sets_and_minimal_closure special_sets_and_minimal_closure) special_sets_and_minimal_closure) (wl a k' le_rfl))) (mul_le_tower_succ special_sets_and_minimal_closure special_sets_and_minimal_closure) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end DynamicalHeightDescent.P
