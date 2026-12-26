/- Reading edition
Defines the effective orbit-vanishing bound for invariant functions and proves it from
bounded word-length reduction and coordinate step relations induced by a symmetric
generating set.
-/

import P.SpecialPoints.O.OrbitClosureStabilizationBounds
import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.A.AckermannIterationScaleCalculus
import P.PureShimura.E.EtaleInvariantRingReduction
import P.PureShimura.D.DegreeSpansAndFinitePointReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds MvPolynomial Set PureShimuraBounds2.K
open scoped Classical
def OrbitVanishingBound (F : ℕ → ℕ) : Prop := ForAllBoundedModels fun T m R => ∀ (E : Set T.G) x, m.CoordinatesIn AlgNumbers x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ generators6 m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem OrbitVanishingBound.mono : J.MonotoneInScale OrbitVanishingBound := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace OrbitVanishing
theorem exists_short_word {G α : Type} [Group G] {E : Set G} (hyPolar : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := diagonal_equalizer_stable (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (hyPolar s n) p
variable {T : AuxiliaryBounds} (m : T.termModel) {E : Set T.G} {g : T.G} {R : ℕ}
theorem aeval_evalCoords_eq_ev (x : T.X) (P : MvPolynomial m.κ AlgNumbers) : aeval (hCrossIntegral m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem aeval_coords_mem_inv (P : MvPolynomial m.κ AlgNumbers) : aeval m.z P ∈ T.fixedPoints m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).ge ⟨P, rfl⟩)
theorem exists_poly_of_mem_inv {f} (h : f ∈ T.fixedPoints m.Γ) : ∃ P : MvPolynomial m.κ AlgNumbers, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).le ((m.full f).1 h)
theorem evalCoords_smul_of_mem_gamma (h : g ∈ m.Γ) (x : T.X) : hCrossIntegral m (g • x) = hCrossIntegral m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.z_mem_invariants i g h)).symm.trans (T.ev_smul_action g _ x)
theorem ev_rho_inv_eq_ev_smul (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [ev_rho, inv_inv]
theorem curve_valuation_ratio_cases (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin AlgNumbers (range (hCrossIntegral m x))) (T.ev x f) :=
  ((m.isIntegral_over_A_top f).map_of_comp_eq (T := Algebra.adjoin AlgNumbers (range (hCrossIntegral m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin AlgNumbers (range (hCrossIntegral m x))) fun a => m.aLeM (S := (Algebra.adjoin AlgNumbers (range (hCrossIntegral m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin AlgNumbers _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := AlgNumbers) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def CoordStepRel (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = hCrossIntegral m a ∧ y = hCrossIntegral m (g • a)
theorem coordStepRel_refl (o : 1 ∈ E) (a : T.X) : CoordStepRel m E (hCrossIntegral m a) (hCrossIntegral m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem coordStepRel_spec (o : 1 ∈ E) : LocalPowers AlgNumbers (CoordStepRel m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact coordStepRel_refl m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact rank_le_of_algebraic fun i => (T.ev_smul_action g (m.z i) a).subst (curve_valuation_ratio_cases m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.periodPoints2 _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.periodPoints2 w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [aeval_evalCoords_eq_ev, e, map_zero])⟩
    exact coordStepRel_refl m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => exists_poly_of_mem_inv m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ AlgNumbers) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [ev_rho, ev_rho_inv_eq_ev_smul, ← aeval_evalCoords_eq_ev]
        exact z _ t _ ⟨g, e, _, (evalCoords_smul_of_mem_gamma m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, aeval_evalCoords_eq_ev, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, aeval_evalCoords_eq_ev, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, ev_rho_inv_eq_ev_smul, ← aeval_evalCoords_eq_ev] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem exists_short_word_hCrossIntegral_eq (b : 0 < R) (c : Fintype.card m.κ ≤ R) (hyPolar : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : generators6 m R m g) {a a' : T.X}
    (e : hCrossIntegral m a = hCrossIntegral m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ hCrossIntegral m (g • a') = hCrossIntegral m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := exists_poly_of_mem_inv m h
    exact (aeval_evalCoords_eq_ev m a' P).symm.trans (e ▸ aeval_evalCoords_eq_ev m a P)
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties fourCoordinateTensor using s
  obtain ⟨t, t1, t2, hTProp⟩ := exists_short_word (E := E ∩ m.Γ) (fun g h => ⟨hyPolar g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, rho_mul_apply s⁻¹, rho_mul_apply s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (cartanForm_map_one j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := theta_structure_properties j i
          rw [p]
          exact aeval_coords_mem_inv m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [fourCoordinateTensor, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (complement_mul_add j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun hTProp j)
  rwa [ev_rho_inv_eq_ev_smul, ev_rho_inv_eq_ev_smul, ev_rho_inv_eq_ev_smul, ev_rho_inv_eq_ev_smul] at this
theorem chain_of_normal (defectIdeal : LatticeIndexBound) (adjugateTracePairing : complexEquivalenceExtension) {F : ℕ → ℕ} (G : MonotoneWithAckermannLowerBound F) (inducedMap : IntegralEvaluationRangeCoefficientBound F) : OrbitVanishingBound (hxPolar (integerLogHeight (hxPolar F))) := by
  intro T m R a E x r o s l j hj f fx dg z g u
  have : Countable AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgNumbers) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have hJG := J.le_ground_apply G R
  have G' := J.ground_self_iterate (J.ground_iterate99 G)
  obtain ⟨P, rfl⟩ := exists_poly_of_mem_inv m fx
  rw [ModPFrobenius.aeval_eq_aeval_homogeneousComponent m j P dg] at z ⊢
  have n1 : levelPowerOperator (scaleOfGrowthBound G' b) (F R) 1 := ⟨(J.ground_le_iterate99 G R).trans (J.ground_le_self_iterate (J.ground_iterate99 G) R)⟩
  have hAckBound : levelPowerOperator (scaleOfGrowthBound G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.ground_iterate99 G).mono.le_iterate_of_le (fun R => aLeM G (by decide) R) _ _).trans
    (J.ground_iterate_mono_count (J.ground_iterate99 G) (J.le_ground_apply (J.ground_iterate99 G) _) _)).trans ((G'.mono (le_affineLineGrading_of_le (scaleOfGrowthBound G' b) _ 2)).trans ((scaleOfGrowthBound G' b).succ_of_scale_by_q 2).ge)⟩
  refine (aeval_evalCoords_eq_ev m _ _).symm.trans ((growthBound_scale defectIdeal adjugateTracePairing (coordStepRel_spec m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = hCrossIntegral m (t.prod • x)}) (O := {hCrossIntegral m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.predicate_bound_mono (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨coordStepRel_refl m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((ev_rho_inv_eq_ev_smul _ x _).subst (termModel.isAlgebraic_ev r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, hTail⟩ := exists_short_word_hCrossIntegral_eq m (K.P.eq_zero_of_zsmul_eq_zero b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [hTail, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, hCrossIntegral m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := inducedMap T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => ev_rho_inv_eq_ev_smul g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => ev_rho_inv_eq_ev_smul g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (aeval_evalCoords_eq_ev m _ _).trans (z t (t1.trans (le_affineLineGrading_of_le (scaleOfGrowthBound G' b) _ 99)) t2)

end OrbitVanishing
end PureShimuraBounds2.M
