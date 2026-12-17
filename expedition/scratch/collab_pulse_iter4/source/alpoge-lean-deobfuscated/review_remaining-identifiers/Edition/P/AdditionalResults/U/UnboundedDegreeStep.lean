/- Reading edition
Combines growth of degree parameters with pullback properties and valuation inputs to
prove the unbounded degree step statement for the specialized dynamics.
-/

import P.AdditionalResults.S.SpecializedDynamicsOnProjectiveLine
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
theorem unbounded_degree_step_holds : ChainDataFromCountBound := fun hInput hAux hCoprime30 δ S f hf u => by
  have two := S.two
  have st := eventually_specializedSelfMap_step S hf
  have hSeq := hundred_le_lam S hf u
  choose e e1 e2 using fun j => eventually_const_of_bounded ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (baseSet6 : ℕ → Finset hMulBound6) (fiberSet : ℕ → hMulBound6 → Finset hMulBound6), ∀ᶠ n in hyperfilterNat, FiberStructure (applyMap (specializedSelfMap S n j)) (specializedSelfMapDegree S n j) (baseSet6 n) (fiberSet n) ∧
      ∀ (G : ArithmeticCompatibleForms Qbar 1) d, G.IsHomogeneous d → ∀ a, (IsSingularPoint G (applyMap (specializedSelfMap S n j) a).rep → IsSingularPoint (bind₁ (specializedSelfMap S n j).F G) a.rep) ∧
        (a ∉ baseSet6 n → IsSingularPoint (bind₁ (specializedSelfMap S n j).F G) a.rep → IsSingularPoint G (applyMap (specializedSelfMap S n j) a).rep) := fun j =>
    ((st j).mono fun n h => joinedRays (specializedSelfMap S n j) h.1).choice.imp fun _ h => h.choice
  choose baseSet6 fiberSet ln using this
  have hSmallCard : ∀ j (T : ℕ → Finset hMulBound6), (∀ᶠ n in hyperfilterNat, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in hyperfilterNat, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (hSeq j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in hyperfilterNat, (baseSet6 j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have hStepImage : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (applyMap (specializedSelfMap S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (eventually_residue_map_at S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2}, CoordDual A → ∀ n j, (bind₁ (S.ι n j) (S.specializePoly n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.specialize_isHomogeneous h.2 n).aeval _ (S.prob n j).hom.1
  have hPullDivides : ∀ j A, CoordDual A → ∀ᶠ n in hyperfilterNat, ∀ a, (IsSingularPoint (bind₁ (S.ι n (j + 1)) (S.specializePoly n A)) (applyMap (specializedSelfMap S n j) a).rep →
      IsSingularPoint (bind₁ (S.ι n j) (S.specializePoly n (f.pull A))) a.rep) ∧ (a ∉ baseSet6 j n → IsSingularPoint (bind₁ (S.ι n j) (S.specializePoly n (f.pull A))) a.rep →
        IsSingularPoint (bind₁ (S.ι n (j + 1)) (S.specializePoly n A)) (applyMap (specializedSelfMap S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, eventually_pull_bind_eq_C_mul S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, singular_C_mul_iff c0] at this
  have hEvalVanish : ∀ j A, CoordDual A → ∀ᶠ n in hyperfilterNat, ∀ a, eval (point2 (S.ι n (j + 1)) (applyMap (specializedSelfMap S n j) a).rep) (S.specializePoly n A) = 0 →
      eval (point2 (S.ι n j) a.rep) (S.specializePoly n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [eventually_pull_bind_eq_C_mul S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := exists_scalar_rep_map (specializedSelfMap S n j) a
    have z := (eval_compose _ _ _).trans z
    rw [y, eval_smul_of_isHomogeneous2 (hom h n (j + 1)), ← SupplementaryConditions.HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, k, map_mul, eval_C] at z
    exact (eval_compose _ _ _).symm.trans (by simpa [c0, c1] using z)
  have hPullClosed : ∀ v {A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2}, CoordDual A → CoordDual (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec CoordDual h (fun _ h => (f.pull_form_and_total_degree h).1) v
  have hTendsto : ∀ j, Tendsto (fun n => S.m n j) hyperfilterNat atTop := fun j => tendsto_atTop.2 (hSeq j)
  refine ⟨e, fun j a z => ?_, fun j a => coeff_vector_smul.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (hStepImage j _ h)⟩, hStepImage, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (hSmallCard _ (fun n => (baseSet6 j n).image (applyMap (specializedSelfMap S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => germ_eq_iff_eventually.2 ?_, fun j A a x => (aeval_eq_zero_iff_eventually_eval_bind S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, hSmallCard j (baseSet6 j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((eventually_cmFixed_eq_pointToModel S j a).and (eventually_rep_zero (K := Qbar))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.prob n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [eventually_cmFixed_eq_pointToModel S (j + 1) (S.φ j a), eventually_residue_map_at S j a, eventually_cmFixed_eq_pointToModel S j a, st j,
      eventually_all.2 fun i => S.specialize_aeval (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := exists_scalar_rep_map (specializedSelfMap S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show germFamilyRep n (f.map_mem2 (S.p j a)) i = _ from w i, z]
    refine (eval_smul_of_isHomogeneous2 ((S.prob n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← SupplementaryConditions.HomogeneousSelfMap.eval_bind_eq_eval_arithmeticAction, k, map_mul, eval_C, eval_compose, ← mul_assoc]; rfl
  · have : ∀ᶠ n in hyperfilterNat, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.joinShiftedUnit i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.prob n 0).scaled_adjoint_product_nonneg
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (fiberSet j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (specializedSelfMapDegree S n j) x]
    · filter_upwards [b _ y, eventually_residue_map_at S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ hyperfilterNat hMulBound6) = b := (action_eq_iff_eventually S).2 ((hg.and (eventually_out_coe g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← ncard_of_eventually_card (T := fun n => fiberSet j n (a.at n)) (((eventually_not_of_not y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (action_eq_iff_eventually S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(action_eq_iff_eventually S).1 x, eventually_residue_map_at S j a', coeff_vector_smul.1 y, eventually_cmFixed_eq_pointToModel S j a, eventually_cmFixed_eq_pointToModel S j a', eventually_not_of_not (mt S.aeval_eq_zero_iff_eventually_specialize.2 z), eventually_specialize_jacobian S f,
      st j, hf.2] with n x1 hProjEq7 ⟨c', y⟩ p p' z jacobianDeterminant ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans hProjEq7).symm
    rw [p, p'] at y
    rw [p, jacobianDeterminant] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (hAux Qbar _ _ _ (S.prob n j)).2.2.2.2 (toD ((S.d n).f.toHomogeneousSelfMap2.map (S.d n).σ) (by omega)) (toD (specializedSelfMap S n j) e0) _ _ c
      (S.prob n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.eventually_specialize_mul A B).mono fun n x => by rw [x, map_mul, mul_iff2])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← aeval_eq_zero_iff_eventually_eval_bind, ← aeval_eq_zero_iff_eventually_eval_bind]; rfl
  · filter_upwards [hPullDivides j A h, eventually_residue_map_at S j a, eventually_not_of_not x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := exists_finite_field_of_definition S f A B
    obtain ⟨c₀, hCoprime30⟩ := hCoprime30 s
    have hRelPrime : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (hInput.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.aeval_eq_zero_iff_eventually_specialize.1 y.1).and (S.aeval_eq_zero_iff_eventually_specialize.1 y.2)).and (eventually_cmFixed_eq_pointToModel S j x)).mono fun n w =>
      w.2 ▸ w.1) (card_preimage_bound S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (point2 (S.ι n j) x.rep)
        (S.specializePoly n (f.pull^[v] A)) = 0 ∧ eval (point2 (S.ι n j) x.rep) (S.specializePoly n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((hCoprime30 _ _ _ (fun n => S.prob n j) (hTendsto j) _ (coordDual_map_algebraMap (hPullClosed v a)) (hs v).1).1 _ (coordDual_map_algebraMap (hPullClosed v b)) (hs v).2
          (isRelPrime_map_algebraMap (hRelPrime v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((hEvalVanish j _ (hPullClosed v a)).and (hEvalVanish j _ (hPullClosed v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := exists_finite_field_of_definition S f H H
    obtain ⟨c₀, hCoprime30⟩ := hCoprime30 s
    have hPowPull : ∀ v (A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.pow_zero_pull
      | succ v ih => exact fun A => (ArithmeticBackground.HomogeneousSelfMap.comp_pull _ _ A).trans (ih _)
    refine card_preimage_bound S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => IsSingularPoint (bind₁ (S.ι n j)
      (S.specializePoly n (f.pull^[v] H))) x.rep) c₀ (fun v j => (hCoprime30 _ _ _ (fun n => S.prob n j) (hTendsto j) _ (coordDual_map_algebraMap (hPullClosed v h)) (hs v).1).2
        (squarefree_map_algebraMap (hPowPull v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (hPullDivides j _ (hPullClosed v h)).mono fun n w x => (w x).1

end SupplementaryConditions.TraceForms.U
