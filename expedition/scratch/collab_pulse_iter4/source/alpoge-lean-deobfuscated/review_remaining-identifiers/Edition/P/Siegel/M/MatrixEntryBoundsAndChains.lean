/- Reading edition
Gives entry-size bounds for matrix products, for monotonicity and for tensor conjugation
of symplectic matrices. It also shows that an increasing chain of subspaces stabilizes
within the dimension.
-/

import P.Siegel.A.AdjointLatticeCongruenceStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem entry_bound_mul {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : Control P A) (hB : Control Q B) : Control (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem bound_mono7 {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : Control P A) (h : P ≤ Q) : Control Q A :=
  fun i j => (hA i j).trans h

theorem entry_bound_tensor_conj {B : ℝ} {γ : SubFamily g} (h : Control B γ.1) (h' : Control B (γ⁻¹).1) : Control (B ^ 2) (adjointKron γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem exists_stable_of_increasing_chain {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem height_bound_of_growth_and_placement : SpanCongruenceAssembly := by
  intro hGroupSpec g
  obtain ⟨hmul, hGroupAux, -⟩ := hGroupSpec g
  set N := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hN
  refine ⟨Module.finrank ℝ (TensorMatrix g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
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
