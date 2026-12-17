/- Reading edition
Studies the constant subfield of a derivation and derivation-stable subrings, proving
integral and étale extensions preserve stability and that transition matrix entries lie in
a bounded integral subring.
-/

import P.PureShimura.R.ReductionSchemeAxiomsAssembly
import P.PureShimura.S.SubringChartsAndValueCompatibility
import P.PureShimura.D.DerivationsOfMatricesAndFrameTransport
set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.HeightBoundStatement3
open Matrix MvPolynomial NumberField PureShimura2.normProduct Subring CompatibleTransport
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def HasLocalProductExpansion (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def width4 : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def conjDerivation4 (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem inv_mem_derivationClosure (h : a ∈ HasLocalProductExpansion δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ HasLocalProductExpansion δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem derivation_mem_of_etale_inclusion (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem mem_constants_of_integral (l : S ≤ (width4 δ).toSubring) (i : IsIntegral S a) : a ∈ width4 δ := by
  replace i : IsIntegral (width4 δ) a := isIntegral_mono l i
  let d : Derivation (width4 δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (width4 δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem constantLift_le_constants [Algebra AlgNumbers F] {O} : constantLift F O ≤ (width4 δ).toSubring := lift_le2 fun c _ => mem_constants_of_integral le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (width4 δ)) (algebraMap AlgNumbers F) (RingHom.ext_rat _ _))
end
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {W : CompatibleTransport D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : SquareMatrix D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem integer_mem_integralClosure (a : 𝓞 K) : W.κ a ∈ W.normalization4 S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem pi_mem_sup : ∀ a ∈ S ⊔ constantLift W.F O, W.π α a ∈ W.pS α S ⊔ constantLift W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ constantLift W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ constantLift W.F O) (mem_pullSubring_iff.2 ⟨a, m, rfl⟩))
    (lift_le2 fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ constantLift W.F O) (mem_constantLift_iff.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.logT (3 * d ^ 2) ⊓ W.normalization4 (W.S j ⊔ W.pS α (W.S j') ⊔ constantLift W.F O)
variable (W j j' α) in
def evalSup : SquareMatrix s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.FieldOfDefinition H N)
include A
theorem sup_eq_inf (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.logT M ⊓ W.normalization4 (W.S j ⊔ constantLift W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.baseChart_le_invariantSubring m) (le_sup_left.trans le_intClosure)) (inf_le_inf_left _ (intClosure_mono A.chartSubring_le_sup))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.normalization4 (W.Z O (W.i j)) := eval_mem_of_coeffs_mem integer_mem_integralClosure (fun l => le_intClosure (ratio_mem_chartSubring l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.baseChart_le_invariantSubring m (mul_mem (natCast_mem _ N) (A.generator_mem_baseChart (j := j) j))
  obtain ⟨n, k⟩ := intClosure_le_awaySubring g1 (sup_le (A.S_le_iff.2 ⟨⟨fun a => le_awaySubring _ (integer_mem_integralClosure a), fun l => le_awaySubring _ (le_intClosure (ratio_mem_chartSubring l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans le_intClosure).trans (le_awaySubring _))) u.2
  exact awaySubring_le (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.S_le_iff.1 le_rfl).2.1 (A.S_le_iff.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem d_mem (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.intervalProjection2 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem diagonal_equalizer_stable (e : W.EtaleIdentityChart O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  derivation_mem_of_etale_inclusion l e (fun _ k => (sup_le (c := HasLocalProductExpansion (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (d_mem A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from constantLift_le_constants m).symm ▸ zero_mem _⟩) k).2) m
theorem derivation_mem_sup_charts (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := derivation_mem_of_etale_inclusion le_sup_left
  (awaySubring_inclusion_etale _ (A.generator_action_ne_zero absoluteHeight_self (A.exists_ev_ne_zero j)) (A.sup_baseChart_eq_away le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (d_mem A k)) m
variable (h : IsBoundedIsogeny D D d α)
include h
theorem hIntegralAt3 : W.ZetaRatioIntegral ⊤ d := ⟨A.levelSubgroupEtaleReduction_holds _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem S_le_and_pS_le : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.baseChart_le_invariantSubring (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans le_intClosure),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.action_mem_invariantSubring h (A.baseChart_le_invariantSubring dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans le_intClosure)⟩
section
variable (o : W.ZetaRatioIntegral O d)
include o
theorem zeta_ratio_mem (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.normalization4 (W.pS α (W.S j') ⊔ constantLift W.F O) := by
  rw [← rationalAut_inv_mul h, ← (A.spliceComm _ _ _ _ h (rationalAut_inv h)).1]
  exact map_mem_intClosure (W.π α : W.F →+* W.F) (fun x m => le_intClosure (pi_mem_sup x (A.chartSubring_le_sup m))) (o.2 _ (rationalAut_inv h) _ l)
theorem inv_transition_factor_mem : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨inv_mem_invariantSubring (A.generator_action_mem_invariant h), intClosure_mono (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.generator_action_eq h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (zeta_ratio_mem A h o _) e) (le_intClosure (le_sup_left (a := W.pS α _) ⟨_, (A.S_le_iff.1 le_rfl).2.2, rfl⟩)))⟩
theorem exists_localization_bound : ∃ m, Qq W O d α j j' ≤ awaySubring (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.normalization4 (W.S j ⊔ constantLift W.F O) := fun l => intClosure_mono A.chartSubring_le_sup (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := eval_mem_of_coeffs_mem integer_mem_integralClosure w _
  have s1 := (le_sup_left.trans le_intClosure).trans (le_awaySubring m)
  rw [sup_eq_inf A (dvd_mul_right _ _)]
  exact ⟨⟨A.generator_action_mem_invariant h, m⟩, fun a u => (intClosure_le_awaySubring m (sup_le (sup_le s1 (A.pullSubring_le_of_inverses h (A.exists_ev_ne_zero j) (fun a => s1 (A.integer_mem_baseChart a))
    (s1 (A.S_le_iff.1 le_rfl).2.1) (fun l => le_awaySubring _ (w l)) (inv_mem_awaySubring _))) ((le_sup_right.trans le_intClosure).trans (le_awaySubring m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.generator_action_mem_invariant h) n) u.1, k⟩⟩
theorem derivation_mem_bounded_subring (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := exists_localization_bound A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (sup_eq_inf A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (intClosure_mono (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ HasLocalProductExpansion (W.d j b) _ := fun _ m => ⟨l m, l (diagonal_equalizer_stable A o.1 m)⟩
  exact (awaySubring_le m (A.generator_action_ne_zero h (A.exists_ev_ne_zero j)) l' (inv_mem_derivationClosure (l' m) (inv_transition_factor_mem A h o)) (k u)).2
end
theorem bounded_subring_le_constants (l : W.S j ≤ (width4 δ).toSubring) : Qq W ⊤ d α j j' ≤ (width4 δ).toSubring := by
  obtain ⟨m, k⟩ := exists_localization_bound A h (hIntegralAt3 A h) (j := j) (j' := j')
  have l' := (sup_eq_inf A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => mem_constants_of_integral (sup_le l (constantLift_le_constants (O := ⊤))) u.2
  exact k.trans (awaySubring_le m (A.generator_action_ne_zero h (A.exists_ev_ne_zero j)) l' ((width4 δ).inv_mem (l' m)))
theorem base_scale_input : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * evalSup W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • conjDerivation4 (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (matrixSubring2.P.sum_smul_apply _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ width4 δ := fun l => mem_constants_of_integral (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.intervalProjection2 j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) constantLift_le_constants)
    (zeta_ratio_mem A h (hIntegralAt3 A h) l)
  have k1_2 : ∀ a, W.κ a ∈ (width4 δ).toSubring := fun a => constantLift_le_constants (A.integer_mem_constantLift ⊤ a)
  have hFMemSubring : ∀ l, W.f (W.i j) l ∈ (width4 δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.zeta_action_ne_zero h (A.exists_ev_ne_zero j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ width4 δ)
  have : δ _ = 0 := A.S_le_iff.2 ⟨⟨k1_2, hFMemSubring⟩, (width4 δ).inv_mem (natCast_mem _ N), (width4 δ).inv_mem (eval_mem_of_coeffs_mem k1_2 hFMemSubring _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.intervalProjection2 j).2.2.2.1, ((A.intervalProjection2 j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : matrixSubring2.AlgebraicRelationProperty)
include int
theorem algebraMap_mem5 (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, evalSup W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.intervalProjection2 j).2.1 (A.intervalProjection2 j').2.1 (A.hk j j' d α h).1
  (base_scale_input A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem mem_coeffRing_of_mem (o : W.ZetaRatioIntegral O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  algebraMap_mem5 A h int (S_le_and_pS_le A h).1 (S_le_and_pS_le A h).2 (fun _ _ => derivation_mem_bounded_subring A h o) fun a b => ⟨mem_invariantSubring_iff.2 fun γ m => by
    have := congrArg (·.map (W.π (queryKey γ.1))) (base_scale_input A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (queryKey γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      mem_invariantSubring_iff.1 (derivation_mem_bounded_subring A h o ((S_le_and_pS_le A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (base_scale_input A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (mem_pullSubring_iff.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.action_inv_right2 h x).symm ▸ m)))
    exact map_mem_intClosure (W.π α : W.F →+* W.F) (fun x m => le_intClosure (sup_le_sup_right l _ (pi_mem_sup x m))) (derivation_mem_bounded_subring A (rationalAut_inv h) o
      ((S_le_and_pS_le A (rationalAut_inv h)).2 (mem_pullSubring_iff.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.action_inv_right2 h _)⟩))).2⟩
omit A h

theorem reg2 : GramDeterminantAndGenerationBounds := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨hIntegralAt3 A h, fun O o => ⟨mem_coeffRing_of_mem A h int o, A.generator_action_ne_zero h (A.exists_ev_ne_zero j), inv_transition_factor_mem A h o,
    (S_le_and_pS_le A h).2, fun a u => (exists_localization_bound A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.grading_rep a
    exact ((sup_eq_inf A m.2).le (diagonal_equalizer_stable A (A.levelSubgroupEtaleReduction_holds M m) ((sup_eq_inf A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (queryKey γ.1) a = a := fun a u => mem_invariantSubring_iff.1 (sup_le (A.baseChart_le_invariantSubring dvd_rfl) (A.baseChart_le_invariantSubring dvd_rfl) u) γ m
  refine algebraMap_mem5 A (rationalAut_of_mem_congruenceSubgroup m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.congruence_fixes_baseChart m u)).symm ▸ u))
    (fun _ _ => derivation_mem_sup_charts A) fun a b => ?_
  have := derivation_mem_sup_charts A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [evalSup, of_apply, (W.π _).symm_apply_eq.2 (A.congruence_fixes_baseChart m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem conjugates_agree_on_chart (A : W.FieldOfDefinition H N) {σ u Ψ} (f : Invariant2 K σ) (t : W.GroupAction2 σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have k1_2 : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.ackermannBound2 a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.S_le_iff.2 ⟨⟨k1_2, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (eval_mem_of_coeffs_mem k1_2 q _)⟩
theorem consistentBlockSum_galois (A : W.FieldOfDefinition H N) {σ u Ψ y y' z} (t : W.GroupAction2 σ u Ψ) (m : C.GaloisCompatibleData σ y y' u) (e : W.consistentBlockSum y a z) : W.consistentBlockSum y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.grading_rep a; (t.lv M k a).2 v y y' u z m sameValueAt_refl e
theorem chart_le_field_of_conjugate (A : W.FieldOfDefinition H N) {σ u y y'} (f : Invariant2 K σ) (m : C.GaloisCompatibleData σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (consistentBlockSum_galois (a := a) A t m (consistentBlockSum_ev (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).mem_hom_iff_intertwines
  rwa [show Ψ a = a from conjugates_agree_on_chart A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem matrix_cancel_of_period_rank (A : W.FieldOfDefinition H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : SquareMatrix s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (exists_point4 m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem commute_conj_iff (int : matrixSubring2.AlgebraicRelationProperty) (sigma_equivariant : transferAcrossDomain) : galoisConjugationCompatibility := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' hCond => by
  obtain ⟨β', h', k, -⟩ := (sigma_equivariant D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((sigma_equivariant D C σ d α y y' u h m).2.1 _ _ _ _ m' hCond).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' hCond
  have s1 : ∀ a ∈ W.S j, Ψ a = a := conjugates_agree_on_chart A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := conjugates_agree_on_chart A f t (e := W.π α) (e' := W.π β') A.action_integer_fixed A.action_integer_fixed fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.action_ratio_eq h, A.action_ratio_eq h', ← div_div_div_cancel_right₀ (A.exists_ev_ne_zero j), map_div₀, z, z, div_div_div_cancel_right₀ (A.exists_ev_ne_zero j)]
  have hPsiCommute : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (bounded_subring_le_constants A h (δ := W.d j b - conjDerivation4 (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (d_mem A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have hPsiComp : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (hPsiCommute i _ ((S_le_and_pS_le A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have hMapComm : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => hPsiCommute i _ (mem_coeffRing_of_mem A h int (hIntegralAt3 A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.intervalProjection2 j).2.1 (A.intervalProjection2 j').2.1 r' (base_scale_input A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have hMapMap : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := matrixSubring2.P.intertwining_map_ringHom r.lie.2 ψ
      simp only [m1, hMapMap] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.projection_relation
      simp only [matrixSubring2.isChartPlace.ad, matrixSubring2.P.comp_mulVec4, matrixSubring2.P.structureCombination_map, hMapMap, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, matrixSubring2.isChartPlace.localPairing, map_sum] at this
      simp only [RingHom.mapMatrix_apply, hMapComm, m1, Matrix.map_smul' _ _ _ ψ.map_mul, hMapMap, hPsiComp] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, hMapMap] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => hPsiComp i _))
  have c1 : ∀ a b z, W.consistentBlockSum y (W.c j j' α a b) z → W.consistentBlockSum y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ consistentBlockSum_galois A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ consistentBlockSum_galois A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (chart_le_field_of_conjugate A f m l) (chart_le_field_of_conjugate A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← matrix_cancel_of_period_rank A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).model_hom_ext_of_projection (c1 a b _ (p a b))]
end PureShimura2.extendLie.HeightBoundStatement3
