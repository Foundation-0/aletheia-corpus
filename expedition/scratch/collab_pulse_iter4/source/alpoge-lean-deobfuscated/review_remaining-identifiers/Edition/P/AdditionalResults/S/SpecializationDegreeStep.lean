/- Reading edition
Combines the specialization data, nondegeneracy of evaluations at the base point and
eventual properties of induced maps to prove the specialization degree step statement.
-/

import P.AdditionalResults.S.SpecializationRingHomToGerms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open ArithmeticBackground (indexWeight IndexSet)
set_option maxHeartbeats 800000 in
theorem specialization_degree_step_holds : FieldDataFromColumns := fun paramK δ S f hf u => by
  have st := eventually_specializedSelfMap_step S hf
  have hEval := eventually_homogeneous_eq_zero_of_aeval_bind S paramK hf u
  choose θ hθ using fun j => doubleLowerThreshold (evalGermHom S j) fun A d a z => S.eq_iff_eventually_specialize.2 (((Germ.coe_eq.1 z).and (hEval j d)).mono fun n x =>
    (x.2 _ (S.specialize_isHomogeneous a n) x.1).trans (by rw [DescentSequence.specializePoly, map_zero, slice_zero2]))
  have hq : ∀ j A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ j (survives A B) = RatFunc.C (germRingHom4 Φ (ev S j A / ev S j B)) :=
    fun j A B d a b => (hθ j A B d a b).trans (congrArg _ (Germ.coe_div _ _).symm)
  have hc : ∀ j c, θ j (algebraMap S.LimitAlgebraicClosure _ c) = RatFunc.C (germRingHom4 Φ fun n => algebraMap Qbar Φ (germRep (c : Q) n)) := fun j c => by
    rw [algebraMap_eq_ratio, hθ j _ _ 0 (isHomogeneous_C _ _) (isHomogeneous_one _ _), map_one, div_one]; exact congrArg _ (castIntegral_ev_C S j c)
  obtain ⟨O, hO⟩ : ∃ O : IntermediateField S.LimitAlgebraicClosure (Frame2 S.LimitAlgebraicClosure), ∀ a, a ∈ O ↔ a ∈ ratioField S.LimitAlgebraicClosure ∧
      ∀ j, ∃ w ∈ boundedHeightSubfield fun n => S.m n j, RatFunc.C w = θ j a :=
    ⟨ratioField _ ⊓ (⨅ j, ((boundedHeightSubfield fun n => S.m n j).map RatFunc.C).comap (θ j)).toIntermediateField fun c => Subfield.mem_iInf.2
      fun j => ⟨_, mem_slowDegreeSubfield_iff.2 fun _ => .of_forall fun n => by rw [degree_algebraMap_eq_zero]; exact Nat.zero_le _, (hc j c).symm⟩,
      fun a => IntermediateField.mem_inf.trans (and_congr_right' Subfield.mem_iInf)⟩
  have hCoeffGrowth : ∀ {a j} {w : ℕ → Φ}, a ∈ O → θ j a = RatFunc.C (germRingHom4 Φ w) → ∀ c, ∀ᶠ n in hyperfilterNat, c * indexWeight Qbar (w n) ≤ S.m n j :=
    fun {a j w} m e => let ⟨_, x, y⟩ := ((hO a).1 m).2 j; mem_slowDegreeSubfield_iff.1 (RatFunc.C_injective (y.trans e) ▸ x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Frame2 S.LimitAlgebraicClosure →+* Frame2 S.LimitAlgebraicClosure, ∀ A B, ρ (survives A B) = survives (f.pull A) (f.pull B) :=
    ⟨IsFractionRing.lift (g := (algebraMap _ _).comp f.pull.toRingHom) ((IsFractionRing.injective _ _).comp f.pull_injective),
      fun A B => by rw [survives, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl⟩
  haveI : Nonempty (Φ →ₐ[Qbar] Φ) := ⟨.id _ _⟩
  choose φ hφ using fun j => ((st j).mono fun n h => star (specializedSelfMap S n j) h.1).choice
  have x1 := isHomogeneous_X (σ := Fin 3) S.LimitAlgebraicClosure
  have hEvAeval : ∀ j, ∀ᶠ n in hyperfilterNat, ∀ i, ev S j (X i) n = aeval basePoint (S.ι n j i) := fun j => eventually_all.2 fun i =>
    (S.specialize_X i).mono fun n h => by rw [ev, h, bind₁_X_right]
  have key : ∀ j, ∀ a ∈ ratioField S.LimitAlgebraicClosure, ρ a ∈ ratioField S.LimitAlgebraicClosure ∧ ∃ w : ℕ → Φ, θ (j + 1) a = RatFunc.C (germRingHom4 Φ w) ∧
      θ j (ρ a) = RatFunc.C (germRingHom4 Φ fun n => φ j n (w n)) := fun j a m => by
    induction m using IntermediateField.adjoin_induction with
    | mem _ h =>
      obtain ⟨⟨i, l⟩, rfl⟩ := h
      rw [hρ, f.pull_X, f.pull_X]
      refine ⟨ratio_mem_ratioField2 (f.hom i) (f.hom l), _, hq _ _ _ 1 (x1 i) (x1 l), (hq _ _ _ _ (f.hom i) (f.hom l)).trans
        (congrArg _ (Germ.coe_eq.2 ?_))⟩
      filter_upwards [hEvAeval (j + 1), hφ j, st j] with n a ⟨_, c, c0, b⟩ ⟨_, _, _, c', c1, k⟩
      have h := (S.prob n (j + 1)).hom.1
      rw [Pi.div_apply, Pi.div_apply, a, a, map_div₀, b _ _ (h i), b _ _ (h l), k, k, mul_div_mul_left _ _ (pow_ne_zero _ c0),
        map_mul, map_mul, mul_div_mul_left _ _ (by simpa using c1)]
      rfl
    | algebraMap c =>
      have : ρ (algebraMap S.LimitAlgebraicClosure _ c) = algebraMap S.LimitAlgebraicClosure _ c := by
        rw [algebraMap_eq_ratio, hρ, map_one]; exact congrArg (survives · 1) (f.pull.commutes c)
      rw [this]
      exact ⟨algebraMap_mem _ c, _, hc _ c, (hc j c).trans (by simp only [AlgHom.commutes])⟩
    | add a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_add, RingHom.map_add, RingHom.map_add, p, p', q, q', ← RingHom.map_add RatFunc.C, ← RingHom.map_add RatFunc.C,
        ← (germRingHom4 Φ).map_add, ← (germRingHom4 Φ).map_add]
      exact ⟨add_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_add (φ j n) _ _).symm))⟩
    | mul a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_mul, RingHom.map_mul, RingHom.map_mul, p, p', q, q', ← RingHom.map_mul RatFunc.C, ← RingHom.map_mul RatFunc.C,
        ← (germRingHom4 Φ).map_mul, ← (germRingHom4 Φ).map_mul]
      exact ⟨mul_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_mul (φ j n) _ _).symm))⟩
    | inv a _ x =>
      obtain ⟨x, w, p, q⟩ := x
      rw [map_inv₀ ρ, map_inv₀, map_inv₀, p, q]
      exact ⟨inv_mem x, w⁻¹, (map_inv₀ _ _).symm.trans (congrArg _ (Germ.coe_inv w).symm), (map_inv₀ _ _).symm.trans
        (congrArg _ ((Germ.coe_inv _).symm.trans (congrArg (germRingHom4 Φ) (funext fun n => (map_inv₀ (φ j n) _).symm))))⟩
  refine ⟨O, lt_of_le_not_ge (fun a m => ((hO a).1 m).1) fun l => ?_, fun a m al => (hO a).2 ⟨m, fun j => ?_⟩,
    fun A B m => ?_, fun r d A h s li i => (hO _).2 ⟨ratio_mem_ratioField2 (h i).2.2 (h 0).2.2, fun j =>
      ⟨_, mem_slowDegreeSubfield_iff.2 fun c => ?_, (hq j _ _ d (h i).2.2 (h 0).2.2).symm⟩⟩⟩
  · obtain ⟨n, a, b, c⟩ := ((hEvAeval 0).and ((hEval 0 1).and (eventually_all.2 fun i =>
      hCoeffGrowth (l (ratio_mem_ratioField2 (x1 i) (x1 0))) (hq 0 _ _ 1 (x1 i) (x1 0)) 4))).exists
    have := (height_eval_homogeneous_eq (S.prob n 0).hom.1 (S.prob n 0).nz).ge.trans (ArithmeticBackground.height_le_sum_degree_ratios _ (j := 0) fun z => X_ne_zero 0
      (b _ (isHomogeneous_X _ 0) (by rwa [bind₁_X_right])))
    simp only [Pi.div_apply, a] at c
    rw [Fin.sum_univ_three] at this
    have p := le_mul_of_one_le_right (Nat.cast_nonneg (S.m n 0)) (show 1 ≤ ArithmeticBackground.ht Qbar basePoint from height_basePoint_pos)
    have := c 0; have := c 1; have := c 2; have := (S.prob n 0).scaled_adjoint_product_nonneg
    omega
  · obtain ⟨p, pm, e⟩ := al.isIntegral
    obtain ⟨-, w, a1, -⟩ := key (j - 1) a m
    rw [sub_add_cancel] at a1
    choose v v1 v2 using fun i : Fin (p.natDegree + 1) => ((hO _).1 (p.coeff i).2).2 j
    refine ⟨_, mem_slowDegreeSubfield_of_monic_root v1 (RatFunc.C_injective (by
      rw [v2, Fin.val_last, pm.coeff_natDegree, RingHom.map_one]; exact (θ j).map_one))
      (RatFunc.C_injective ?_), a1.symm⟩
    have e := (Polynomial.hom_eval₂ p _ (θ j) a).symm.trans ((congrArg (θ j) e).trans (θ j).map_zero)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at e
    rw [map_sum, RingHom.map_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [RingHom.map_mul, RingHom.map_pow, v2, a1]; rfl
  · rw [← hρ]
    refine (hO _).2 ⟨(key 0 _ ((hO _).1 m).1).1, fun j => ?_⟩
    obtain ⟨-, w, a1, a2⟩ := key j _ ((hO _).1 m).1
    refine ⟨_, mem_slowDegreeSubfield_iff.2 fun c => ?_, a2.symm⟩
    filter_upwards [hCoeffGrowth m a1 (c * δ), hφ j, st j] with n x ⟨y, _⟩ ⟨_, _, z, _⟩
    rw [y]
    exact Nat.le_of_mul_le_mul_left (c := δ) (by nlinarith [Nat.mul_le_mul_left (specializedSelfMapDegree S n j) x]) (two_pos.trans_le S.two)
  · obtain ⟨K, hKSpec⟩ := degree_ratio_bound_of_vanishing_sum r (Nat.pos_of_ne_zero (by rintro rfl; exact (h 0).2.1 (by simpa using s)))
    choose T t1 t2 using fun i => (h i).1 j ((r + 1) * (2 * (c * K)))
    have z : ∀ i, ∀ᶠ n in hyperfilterNat, ∀ a : hMulBound6, eval a.rep (bind₁ (S.ι n j) (S.specializePoly n (A i))) = 0 → a ∈ T i n := fun i => eventually_forall_of_forall_seq fun x => by
      by_cases e : aeval (S.p j (x : Germ hyperfilterNat hMulBound6)) (A i) = 0
      · exact ((t2 i _ e).and (eventually_out_coe x)).mono fun n y _ => (congrArg (· ∈ T i n) y.2).mp y.1
      · exact ((eventually_not_of_not (mt (aeval_eq_zero_iff_eventually_eval_bind S).2 e)).and (eventually_out_coe x)).mono fun n y w =>
          (y.1 (by rwa [show Place2.at (x : Germ hyperfilterNat hMulBound6) n = x n from y.2])).elim
    have s0 : germRingHom4 Φ (∑ i, ev S j (A i)) = germRingHom4 Φ 0 := by
      rw [map_sum, map_zero]; exact (map_sum (evalGermHom S j) A _).symm.trans (by rw [s, map_zero])
    filter_upwards [eventually_all.2 t1, eventually_all.2 z, Germ.coe_eq.1 s0, eventually_linearIndependent_specialize S li, hEval j d,
      hundred_le_lam S hf u j (2 * (c * K))] with n a b e l k w
    have := hKSpec (fun i => bind₁ (S.ι n j) (S.specializePoly n (A i))) _ (Finset.univ.biUnion fun i => T i n)
      (fun i => (S.specialize_isHomogeneous (h i).2.2 n).aeval _ (S.prob n j).hom.1) ((Finset.sum_apply n _ fun i => ev S j (A i)).symm.trans e)
      (Fintype.linearIndependent_iff.2 fun g y => congrFun (l g (k _ (.sum _ _ _ fun i _ => (S.specialize_isHomogeneous (h _).2.2 n).C_mul _)
        (by simpa only [map_sum, map_mul, bind₁_C_right, aeval_C, Algebra.smul_def] using y))))
      (fun i x y => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, b i x y⟩) i
    have q := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => a i
    rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at q
    have q := (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans (Nat.le_of_mul_le_mul_left q r.succ_pos)
    exact (Nat.mul_le_mul_left c this).trans (by nlinarith)

end SupplementaryConditions.TraceForms.U
