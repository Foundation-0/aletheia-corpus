/- Reading edition
Combines lattice, Gram determinant and cell projection estimates to prove that twisted
orbits of matrices either commute with a vector or admit a congruence modulus bounded by
B^c.
-/

import P.AdditionalResults.C.CardinalityBoundsForPairs
import P.Siegel.L.LieCoreAndCongruenceStatements
import P.Siegel.D.DerivedSubalgebraLatticeIndexBound
import P.Siegel.I.IntegralGramDeterminantBounds
import P.Siegel.N.NestedPowerArithmeticBound
import P.Siegel.M.MatrixEntryBoundsAndChains
import P.Siegel.T.TraceFormsAndRealSpanSymplecticLie
import P.Siegel.R.RealSpanAndPairingLemmas
import P.Siegel.T.TwistedOrbitSetsAndConjugationLemmas
import P.Siegel.R.RealSpanTransportOfLieConditions
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace Siegel2.uniformHeightOrSubspace
theorem integer_lattice_cramer_bounds_holds : IntegerLatticeCramerBounds := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hPAddOneLeBPow : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have hPowLeBPowProduct : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have hOneLeBSq : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have hnLeP : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := coeff_abs_le_of_small_combination B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast hnLeP
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n hnLeP
          · exact hPowLeBPowProduct n hnLeP
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, hEvalBound, hDeltaSpec⟩ := exists_bounded_denominator_span B hB1 s hs
    refine ⟨Δ, hΔ, hEvalBound.trans ?_, hDeltaSpec⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (hPowLeBPowProduct P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
theorem gram_reduction : GlobalPositivityFromOnePoint → IntegerLatticeCramerBounds → CongruenceDichotomy := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g)
  have b₀ : Fintype.card p ≤ GrowthBounds.E 1 R₀ := GrowthBounds.le_E_one_of_Le hR (GrowthBounds.Le.card_prod_prod_le (GrowthBounds.Le.pairSub hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [GrowthBounds.E_comp] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) b₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) b₁)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : TensorMatrix g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ TensorMatrix g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : IsAffineModFour fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | placeDividesInt l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : TensorMatrix g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end Siegel2.uniformHeightOrSubspace
end

section
set_option linter.deprecated false
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}
theorem heightBound_of_stabilizer : StabilizerFixesCentralizerModLevel → TwistedOrbitSpanGenerators := by
  intro hGroupBounds g R₀ hR hg₀
  obtain ⟨hmul, hGroupAux, -⟩ := hGroupBounds g
  set N := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hN
  refine ⟨Module.finrank ℝ (TensorMatrix g ℝ) + 2 * (N + 2), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : Control 1 (1 : TensorMatrix g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* SubFamily g, (∀ a ∈ A, Control B (τ a).1 ∧ Control B (τ a)⁻¹.1) → ∀ k γ, IsShortProduct A k γ →
        Control (B ^ ((N + 2) * k)) (adjointKron (τ γ)) ∧ Control (B ^ ((N + 2) * k)) (adjointKron (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, hListEntries, rfl⟩
      suffices h : Control (B ^ ((N + 2) * L.length)) (adjointKron (τ L.prod)) ∧ Control (B ^ ((N + 2) * L.length)) (adjointKron (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨bound_mono7 h.1 this, bound_mono7 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [hGroupAux] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => hListEntries x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (hListEntries δ List.mem_cons_self)
        have hProductStepBound : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨bound_mono7 (entry_bound_mul (entry_bound_tensor_conj h4 h5) h2) hProductStepBound,
          bound_mono7 (entry_bound_mul h3 (entry_bound_tensor_conj h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (TensorMatrix g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨bound_mono7 (entry_bound_mul (entry_bound_mul h2 hy) h4) ?_, bound_mono7 h2 h5, bound_mono7 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (TensorMatrix g ℝ) * (k + 1))])
  set o : G → TensorMatrix g ℤ := fun γ => adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : TensorMatrix g ℤ, toReal2 (a * b) = toReal2 a * toReal2 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (TensorMatrix g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // IsShortProduct A k γ} => toReal2 (o γ))
  have hGeneratedMono : ∀ k m γ, k ≤ m → IsShortProduct A k γ → IsShortProduct A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_stable_of_increasing_chain U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, hGeneratedMono _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have hOrbitMul : ∀ a γ, toReal2 (o (a * γ)) = toReal2 (adjointKron (σ a)) * toReal2 (o γ) * toReal2 (adjointKron (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have hClosureImageMem : ∀ γ ∈ Submonoid.closure A, toReal2 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [hOrbitMul]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (toReal2 (adjointKron (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (toReal2 (adjointKron (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, hOrbitMul _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, hSpanEq, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // IsShortProduct A k γ} => toReal2 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => hGeneratedMono _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (hSpanEq.symm.le (hClosureImageMem γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end Siegel2.uniformHeightOrSubspace
end

section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem cell_projection_bounds_of_estimates : coefficientNorm2 → hCoordBounds → LocalUniformization → SpecialLieStructure → StabilizerFixesCentralizerModLevel → HodgeFormRealization → CellProjectionCommutatorBounds := fun l1 _ locUnif hAuxInput _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg₀)
    refine GrowthBounds.real_le_E_of_le_E (GrowthBounds.real_le_E_succ_of_abs_le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, hHBound6, hScalars, hDeltaLe⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, hLevelProperties⟩ := hAuxInput g 𝔩 τ hn
  obtain ⟨b1, hActionOnImage, hIndexBound, hVanishing⟩ := hLevelProperties N v hp
  change ∀ Y, map_mem2 (toReal2 v) Y ∈ _ at b1
  change ∀ Y ∈ _, map_mem2 (toReal2 v) Y = _ at hActionOnImage
  change ∀ Y Z, (map_mem2 (toReal2 v) Y * Z).trace = (Y * map_mem2 (toReal2 v) Z).trace at hIndexBound
  change ∀ Y, map_mem2 (toReal2 v) _ = _ * map_mem2 (toReal2 v) Y - map_mem2 (toReal2 v) Y * _ at hVanishing
  change ∀ A B, flattenMatrix A ⬝ᵥ H *ᵥ flattenMatrix B = _ at hDeltaLe
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have hImageMulSelf : toReal2 v * toReal2 v = (N : ℝ) • toReal2 v := eq_of_act_eq fun Y => by rw [act_mul6, smul_left3, hActionOnImage _ (b1 Y)]
  have hIndexJ := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ project2 𝔩, ∀ B, flattenMatrix Y ⬝ᵥ H *ᵥ flattenMatrix B = (hcLe2 τ * Y * hcLe2 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (isInfinitesimallySymplectic_of_mem_span2 locUnif hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * hcLe2 τ * B * hcLe2 τ) = Y * hcLe2 τ * B * hcLe2 τ := by
      linear_combination (norm := noncomm_ring) -(hIndexJ * Y * hcLe2 τ * B * hcLe2 τ)
    rw [hDeltaLe, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (toReal2 v)ᵀ * H * toReal2 v = (N : ℝ) • ((toReal2 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (b1 (modular_uniform_below_budget x)) (modular_uniform_below_budget y)
    have e2 := k _ (b1 (modular_uniform_below_budget x)) (map_mem2 (toReal2 v) (modular_uniform_below_budget y))
    rw [← hIndexBound, hActionOnImage _ (a1 _ (b1 (modular_uniform_below_budget x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (toReal2 v *ᵥ x) ⬝ᵥ H *ᵥ (toReal2 v *ᵥ y) = _ • ((toReal2 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (toReal2 v)ᵀ * H = H * toReal2 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_eq_of_posSemidef hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := commutator_bound_of_quadratic hH hN hs hImageMulSelf
  refine ⟨eq_of_act_eq fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((locUnif g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α hAlpha hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [pairAd_apply, act_sub, act_mul6, apply_adTensor, apply_zero3, hVanishing, sub_self]
  · rw [hHBound6, hHBound6]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (trace_mul_pos hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine bound_mono8 (entryBound_intCast_iff.1 (f2 _ (hScalars B h).1 (hScalars B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => map_mem2 z (toR A)) hx
    simp only [pairAd_apply, act_sub, act_mul6, apply_adTensor, apply_zero3, hActionOnImage _ (toR_mem_span hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((project2 𝔩).smul_mem_iff hN.ne').1 (e ▸ b1 _)
  · obtain ⟨c1, c2⟩ := hp.2 (map_mem2 (adjointKron α⁻¹) A)
    have e : ∀ (β : SubFamily g) X, intToRat (map_mem2 (adjointKron β) X) = conjAction3 ℚ β (intToRat X) := fun β X => by
      rw [act_kroneckerConj_int, rat_matrix_mul, rat_matrix_mul]; rfl
    rw [act_mul6, act_mul6, e]
    refine ⟨(mem_iff_conj_mem_of_transport hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (conjAction3 ℚ α⁻¹ Y) ((mem_iff_conj_mem_of_transport hc _).2 (by rwa [conjAct_conjAct_inv]))
    rw [← trace_conjAct_eq α, conjAct_mul_apply, conjAct_sub, conjAct_conjAct_inv, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← conjAct_conjAct_inv α (intToRat A)]
    simp only [conjAction3, mul_smul_comm, smul_mul_assoc]
end Siegel2.uniformHeightOrSubspace.G
end

section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem commutator_bound_implication : GramTraceBound → HodgeFormRealization → CellProjectionEstimates → CommutingOrBoundedPrimeModulus := fun hInitialInput t2 hEstimate13 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  set P : ℕ := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hP
  obtain ⟨c, e₁, hc⟩ := GrowthBounds.exists_pow_bound_const_mul ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, hHBound6, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := hEstimate13 𝔩 τ N v hn hp
  let φ : Module.End ℝ (TensorMatrix g ℝ) := LinearMap.mulRight ℝ (toReal2 v) - LinearMap.mulLeft ℝ (toReal2 v)
  have hφ : ∀ y, φ y = y * toReal2 v - toReal2 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (toReal2 y) = toReal2 (y * v - v * y) := fun y => by rw [castReal_sub, castReal_mul, castReal_mul, hφ]
  have cm : Commute (DomainSizeBound (hcLe2 τ) (hcLe2 τ)) φ := by
    ext1 y
    rw [pairAd_apply] at d0
    simp only [Module.End.mul_apply, pairAd_apply, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : realSpan3 (Set.range x) = Submodule.span ℝ (Set.range fun i => toReal2 (x i)) := by
    rw [realSpan3, ← Set.range_comp]; rfl
  let pairingMatrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => weightedTracePairing (x i) (x j)
  let commutatorPairingMatrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => weightedTracePairing (x i * v - v * x i) (x j * v - v * x j)
  have := hInitialInput _ (shiftedVertexProduct (WeightedTensor g ℝ) (WeightedTensor g ℝ)) (thetaTerm7 (hcLe2 τ)) φ n (fun i => toReal2 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix pairingMatrix) ((Int.castRingHom ℝ).mapMatrix commutatorPairingMatrix)
    (fun u w => (hHBound6 u w).trans ((trace_pairing_symm2 (transpose_eq_of_posSemidef hH.inv.posSemidef) (transpose_eq_of_posSemidef hH.posSemidef) _ _).trans (hHBound6 w u).symm))
    (fun u hu => (trace_mul_pos hH.inv hH hu).trans_eq (hHBound6 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := intCast_mem_realSpan (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [thetaTerm7, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨symplecticPairing_intCast _ _, by rw [hφ', hφ']; exact symplecticPairing_intCast _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact realSpan_map_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix pairingMatrix).adjugate * (Int.castRingHom ℝ).mapMatrix commutatorPairingMatrix).trace =
      ((pairingMatrix.adjugate * commutatorPairingMatrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(pairingMatrix.adjugate * commutatorPairingMatrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix pairingMatrix i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := abs_trace_le_card_mul_bound (coeff_degree_bound_mul (coeff_degree_bound_mul (coeff_degree_bound_mul (entryBound_intCast_iff.2 (hx i)) symplectic_form_entries_le_one) (entryBound_transpose (entryBound_intCast_iff.2 (hx j)))) symplectic_form_entries_le_one)
      refine ((congrArg abs (symplecticPairing_intCast (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => dvdEntries_mul_left _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => dvdEntries_mul_right (dvdEntries_mul_right (dvdEntries_mul_right (hl i) _) _) _ p p
end Siegel2.uniformHeightOrSubspace.G
end

section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem orbit_commutes_or_bounded_modulus (height_bound_of_growth_and_placement : TwistedOrbitSpanGenerators) (cg : CommutingOrBoundedPrimeModulus) (g R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* SubFamily g) (A : Set G)
    (y : TensorMatrix g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → Control B y → TaggedSlotIndex σ A B → TaggedSlotIndex σ' A B → TorsionMatrixCompatibility 𝔥 τ → IsCellProjection 𝔥 N v →
    (N : ℝ) ≤ B → Stab (DomainSizeBound (hcLe2 τ) (hcLe2 τ)) (twoSidedOrbit σ σ' A y) → (∀ z ∈ realSpan3 (twoSidedOrbit σ σ' A y), z * toReal2 v = toReal2 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ twoSidedOrbit σ σ' A y, placeDividesInt l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 3) b₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 3) b₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 3) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := height_bound_of_growth_and_placement G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹) ⊆ twoSidedOrbit σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : realSpan3 (Set.range fun i => adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹) = realSpan3 (twoSidedOrbit σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (realSpan_map_mem_of_generators LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (scale_le_level_bound hB _)) (hN.trans (scale_le_level_bound hB _))
    (fun i => bound_mono8 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem unipotent_core_or_modulus_of_estimates : coefficientNorm2 → StabilizerFixesCentralizerModLevel → TwistedOrbitSpanGenerators → CellProjectionEstimates → CommutingOrBoundedPrimeModulus → UnipotentConjugatesCoreOrModulus := fun l1 _ height_bound_of_growth_and_placement hEstimate13 cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := orbit_commutes_or_bounded_modulus height_bound_of_growth_and_placement cg g R₀ hR hg₀
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := twoSidedOrbit (ρ false) (ρ false) A (adTensor ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (realSpan3 Λ).comap (adLinear ℝ), conjAction3 ℝ (ρ false γ) x ∈ (realSpan3 Λ).comap (adLinear ℝ) := fun γ x hx => by
    change adTensor (_ : MatrixFamily g ℝ) ∈ realSpan3 Λ
    rw [commOp_conj_eq_adjoint_conj]; exact realSpan_mul_mem_of_stable (conj_mem_twoSidedOrbit (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (realSpan_map_mem_of_generators _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, infinitesimallySymplectic_intCast h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l hl => base_ad_cube_mul_vec l ?_⟩
  · obtain ⟨Z, hSplitLeft, hSplitRight⟩ := F.split false
    have m := intCast_mem_realSpan hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [adjoint_conj_commOp_eq_conj_element, castReal_adMatrix, map_cast_sub_one] at m ⊢
    have := hSplitRight _ hU s hs _ m
    have e := hSplitLeft (γ * T * γ⁻¹)
    have e' := castMatrix_inv_mul2 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [pairAd_apply, ← adMatrix_commutator]
    change adTensor (_ : MatrixFamily g ℝ) ∈ realSpan3 Λ at this
    convert this using 2
    unfold conjAction3 at e
    generalize repMatrix ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize repMatrix ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (hEstimate13 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change adTensor (_ : MatrixFamily g ℝ) ∈ realSpan3 Λ
    rw [← castReal_adMatrix]; exact intCast_mem_realSpan mem_twoSidedOrbit_self
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := infinitesimallySymplectic_intCast h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := trace_mul_pos a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * extendModuli (s false) * xᵀᵀ * 1 = 0 := by
        unfold IsInfinitesimallySymplectic at k
        rw [transpose_transpose, extendModuli]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * hcLe2 (s false) * h2'
          - k * hcLe2 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [adjoint_conj_commOp_eq_conj_element] using hl γ
theorem twistedCommutatorBound_holds : coefficientNorm2 → StabilizerFixesCentralizerModLevel → TwistedOrbitSpanGenerators → CellProjectionEstimates → CommutingOrBoundedPrimeModulus → GradedFamilyClosureStable → TwistedCommutatorBound := fun l1 _ height_bound_of_growth_and_placement hEstimate13 cg hFinalInput g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := orbit_commutes_or_bounded_modulus height_bound_of_growth_and_placement cg g R₀ hR hg₀
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := pairOrbit_isPairingInvolution (ρ := ρ) gen
  have hStabB : Stab (DomainSizeBound (hcLe2 b) (hcLe2 b)) (pairOrbit ρ A) := realSpan_map_mem_of_generators _ _ (pairOrbit_induction
    (by rw [castReal_one, pairAd_apply, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((hFinalInput g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have hStabFalse : Stab (DomainSizeBound (hcLe2 (s false)) (hcLe2 (s false))) (pairOrbit ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (hStabB y hy)
    rwa [pairAd_sub, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : TaggedSlotIndex (MonoidHom.fst (SubFamily g) (SubFamily g)) (generatorPairs ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : TaggedSlotIndex (MonoidHom.snd (SubFamily g) (SubFamily g)) (generatorPairs ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (bound_mono8 isLinearApproach_one (by linarith)) s1 s2 hn hp hN hStabFalse).imp
    (fun h => ⟨hcLe2 (s true) - hcLe2 (s false), infSymplectic_sub ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (eq_of_commute l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l v' hl => base_ad_cube_mul_vec l (pairOrbit_reduction_commute hl)⟩
  · refine (hEstimate13 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [commOp_conj_eq_adjoint_conj]
    refine realSpan_mul_mem_of_stable (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
    rwa [castReal_one, pairAd_apply, mul_one, one_mul, ← adMatrix_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end Siegel2.uniformHeightOrSubspace.G
end

section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem smallCore_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (defectIdeal : DerivedSubalgebraIndexBound) :
    SmallCoreStatement := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, defectIdeal⟩ := defectIdeal g R₀ hR hg₀
  refine ⟨c, GrowthBounds.up b₁, fun G _ ρ 𝒯 𝔥 hPrime N F s hs τ hτ ha ⟨x, x1, hXAux, hXBound⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, hNormalizerBound⟩ := exists_conj_invariant_lie_torsionMatrixCompatibility l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif map_arithmeticAction2 F 𝔥.normalizer hs (lie_image_span_mono 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, hKLeN, hKProperties, hLower, hFirstTerm⟩ := (minLie g 𝔫 _).1 (hNormalizerBound s hs)
  have pf := ((minLie g 𝔨 _).2 hKProperties).2.1
  have hIndexJ := ((l1 g).1 _ hn.1).1
  have hMemIffAnticommute : ∀ Y, Y ∈ anticommutingSubmodule (s false) ↔ hcLe2 (s false) * Y + Y * hcLe2 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ partner (s false) := hKProperties.2 _ fun Y ⟨hYMem, y2⟩ => by
    have hAtOne := ((mem Y).1 (lie_image_span_mono hKLeN hYMem)).2 1
    rw [map_one, conjAct_one] at hAtOne
    have hYAction := commutator_mem_of_span2 (((locUnif g).2.2.1 𝔥 Y).1 hAtOne) _ ha.1.2.2
    have hPartnerAction := commutator_mem_of_span2 (x := hcLe2 (s false)) (U := project2 (partner (s false))) (fun A hA => by
      have := commutator_mem_of_span2 (x := toR A) (U := project2 (partner (s false))) (fun B hB => by
        have := toR_mem_span (ha.2 A hA B hB)
        rwa [toR_sub2, toR_mul6, toR_mul6] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ hYAction
    have hYAnticommute := (hMemIffAnticommute Y).1 y2
    refine ((project2 (partner (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert hPartnerAction using 1
    linear_combination (norm := noncomm_ring) hIndexJ * Y + 3 * Y * hIndexJ - 2 * hYAnticommute * hcLe2 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (hBlock5 g _).2.1 hPrime ha'.1
  have rho_inv_mul_rho : 𝔨 ≤ hPrime := m1.trans (((locUnif g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have base_ad_cube_mul_vec : partner (τ false) ≤ 𝔫.normalizer :=
    ((locUnif g).2.2.2.2 _ ha'.1.1).2 _ (((locUnif g).2.2.1 𝔫 _).2 (hNormalizerBound τ hτ).2.2)
  obtain ⟨N', n1, hNewLevelSpec⟩ := defectIdeal hPrime 𝔨 _ N hn hKProperties.1 rho_inv_mul_rho (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (base_scale_input pf (fun a h => hFirstTerm (base_scale_input pf (fun a h => base_ad_cube_mul_vec (ha'.2 y hy a (rho_inv_mul_rho h))) hKLeN a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => hXBound ?_, hKProperties, m1, hNewLevelSpec, by exact_mod_cast n1⟩
  have := (((energyBounds g 𝔫 _ (hNormalizerBound s hs)).2.2.2.1 𝔨 hKProperties.1).1.1 hLower.symm.subset)
    ⟨commutator_mem_of_span2 (hNormalizerBound s hs).2.2 x ((mem x).2 ⟨x1, hXAux⟩), (hMemIffAnticommute _).2 (by linear_combination (norm := noncomm_ring) hIndexJ * x - x * hIndexJ)⟩
  have z := linearMap_mem_of_realSpan (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end Siegel2.uniformHeightOrSubspace.G
end
