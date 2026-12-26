/- Reading edition
Combines certificate degree estimates, growth bounds and preservation of derivative ideals
under injective renaming to establish the elimination reduction after a forward step.
-/

import P.Vojta.P.ProjectiveLevelBoundAssembly
import P.Vojta.A.AffineChartDerivativeTransfer
import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators
import P.Arithmetic.P.PairedCoordinateGrowthScales
import P.CoordinateModels.W.WittLimitLatticeConstruction

open MvPolynomial
noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.Lifts3.TruncCongr ArithmeticCore.V.Lifts3.Affine
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial pull)
open ArithmeticCore.UniformSelection.IsSplitGadget (coordMap6)
open ArithmeticCore.PolynomialElimination (certificateDegreeBound)

private theorem four_mul_le_add_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem certificate_degree_bound_le_baseGrowth {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    certificateDegreeBound (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ baseGrowth a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have hSuccMulKLe : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have hCostLeAPow : certificateDegreeBound (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold certificateDegreeBound
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have hDoubleProductLeAPow : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have hFourthLeAPow : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have hDoubleProductLeTwiceSq : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := hDoubleProductLeTwiceSq.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := hFourthLeAPow
  have hEdgeExpansion : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have hSuccSumBound := four_mul_le_add_sq (s + 1) m
    have hSumSqLeASq : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hASqAddFiveLe : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc certificateDegreeBound (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hEdgeExpansion
    _ = baseGrowth a k := by rw [hA]; rfl

private theorem le_iterate_nine_of_admissible {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : G b ≤ G^[9] b := by
  have hIdLeG : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : baseGrowth a x ≤ G x := hG.2 x
    unfold baseGrowth at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hIdLeG 8 (G b)

private theorem rename_mem_exactWeight {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : WittCoordinatePolynomial K n σ} (hA : A ∈ exactWeight p _ K 1 γ) :
    rename (coordMap6 n e) A ∈ exactWeight p _ K 1 γ := by
  refine mem_exactWeight_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := ArithmeticCore.UniformSelection.IsSplitGadget.exists_of_mem_support_rename he hb
  rw [ArithmeticCore.UniformSelection.IsSplitGadget.indexWeight_mapDomain2, Pi.one_comp]
  exact mem_exactWeight_iff.1 hA a ha

private theorem pull_mem_derivativeIdeal {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : WittCoordinatePolynomial K n σ} (hR : R ∈ derivativeIdeal p c A) :
    pull p K n e R ∈ derivativeIdeal p c (pull p K n e A) := by
  have hle : derivativeIdeal p c A ≤ (derivativeIdeal p c (pull p K n e A)).comap (pull p K n e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ArithmeticCore.UniformSelection.IsSplitGadget.pull_derivative p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [ArithmeticCore.UniformSelection.IsSplitGadget.indexWeight_mapDomain2, Pi.one_comp]
    exact hI
  exact hle hR

theorem elimination_reduction : FrobeniusRepresentationFromElimination := by
  intro clear elim a G G' hG2 s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := certificateDegreeBound (s + 1) m ((m + 1) * k + 1) with hKappa4
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (certificate_degree_bound_le_baseGrowth hsn).trans
      ((hG2.1.2 k).trans ((le_iterate_nine_of_admissible hG2.1 k).trans (hG2.2 k))),
    fun p _ hp K _ _ _ Q hQNeZero hQCondition => ?_⟩
  classical
  obtain ⟨Qs, hQsBound, hQsEval⟩ := clear p K (Fin s) (m + 1) k Q hn hQCondition
  have hEvalEq : ev K _ (affineChart p K s (m + 1)) Qs = Q := by
    have h1 := hQsEval (WittCoordinatePolynomial K (m + 1) (Fin s)) 1 (wittVariables p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_witt_variables] at h1
    exact h1
  have hQsNeZero : Qs ≠ 0 := fun h => hQNeZero (by rw [← hEvalEq, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have hFinSuccInjective : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have hPullInverse :
      pull p K (m + 1) (finSuccEquiv s) (pull p K (m + 1) (finSuccEquiv s).symm Qs) = Qs := by
    rw [ArithmeticCore.UniformSelection.IsSplitGadget.pull_eq_rename, ArithmeticCore.UniformSelection.IsSplitGadget.pull_eq_rename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [coordMap6]) rfl)
  have hPullNeZero : pull p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    hQsNeZero (by rw [← hPullInverse, h0, map_zero])
  have hPullMem : pull p K (m + 1) (finSuccEquiv s).symm Qs ∈ exactWeight p _ K 1 (((m + 1) * k : ℕ) : ℝ) := by
    rw [ArithmeticCore.UniformSelection.IsSplitGadget.pull_eq_rename]
    exact rename_mem_exactWeight he hQsBound
  obtain ⟨h', δ, hAuxNeZero, hTwistAux, hDeltaLeKappa, hElimBound⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (pull p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) hPullNeZero hPullMem (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with hDef2
  have hHNeZero : h ≠ 0 := fun h0 =>
    hAuxNeZero ((rename_injective _ hFinSuccInjective).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := hTwistAux.rename_isHomogeneous
  have hTransformedHMem : wittFrobeniusSubstitution p (fun _ : Option (Fin s) => m + 1) K h ∈
      derivativeIdeal p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := pull_mem_derivativeIdeal (p := p) (K := K) (n := m + 1) hFinSuccInjective hElimBound
    rw [hPullInverse, ArithmeticCore.UniformSelection.IsSplitGadget.pull_frobeniusLift] at h1
    convert h1 using 2
    push_cast
    ring
  have hHomFamilyBound := mem_span_derivative_products hQsBound (homogeneous_lift_exactWeight (fun _ => hn) hhom) hTransformedHMem
  obtain ⟨gridSet, hG⟩ : ∃ gridSet : Set (WittCoordinatePolynomial K (m + 1) (Fin s)), gridSet = {x | ∃ J : WittMultiIndex fun _ : Fin s => m + 1,
      indexWeight p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : WittMultiIndex fun _ : Option (Fin s) => m + 1, indexWeight p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ weightAtMost p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (affineChart p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K gridSet := by
    intro I hI A hA
    have hw := weight_le_of_indexWeight_le (p := p) hn hI
    obtain ⟨t, cf, hEdgeExpansion, hcf⟩ := affine_coeff_weight_bound (k := k) (N := c * p ^ (m + 1 - 1) + 1)
      (Nat.succ_pos _) hQsEval I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hEdgeExpansion, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hCfZero : cf J = 0
    · rw [hCfZero, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J hCfZero
    have hA' : A ∈ weightAtMost p _ K 1 (κ : ℝ) :=
      mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hA a ha).trans (by exact_mod_cast hDeltaLeKappa)
    have h1 : cf J ∈ weightAtMost p _ K 1 ((c : ℕ) : ℝ) := coeff_mem_weightAtMost hn hcF (hJI.trans hw)
    have h2 := mul_mem_weightAtMost h1 (ev_affineChart_mem_weightAtMost hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (indexWeight_le_of_weight_le hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      cf J * ev K _ (affineChart p K s (m + 1)) A,
      mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (affineChart p K s (m + 1)) (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K gridSet := by
    refine (Submodule.span_le
      (p := (Submodule.span K gridSet).comap (ev K _ (affineChart p K s (m + 1))).toLinearMap)).2 ?_ hHomFamilyBound
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_affineChart_frobeniusLift hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : WittMultiIndex fun _ : Fin s => m + 1, indexWeight p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : WittCoordinatePolynomial K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hIndexJ A hA hgA using hg
  refine ⟨r, J, fun i => f i • A i, dehomogenize7 K s h, dehomogenize_ne_zero hhom hHNeZero,
    (totalDegree_dehomogenize_le hhom).trans (hDeltaLeKappa.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hIndexJ i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end ArithmeticCore.V.FourPointHypotheses
