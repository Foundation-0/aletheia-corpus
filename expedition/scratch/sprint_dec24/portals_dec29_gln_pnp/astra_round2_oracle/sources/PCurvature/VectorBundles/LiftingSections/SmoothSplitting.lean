import PCurvature.VectorBundles.LiftingSections.Representations
import PCurvature.VectorBundles.HolomorphicApproximation
import PCurvature.Cusps.SmoothSection
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

namespace PCurvatureTheory
open scoped ContDiff

variable {P : Finset ℂ} {e : ℕ}

namespace Lift

variable {G G' V V' : Type} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [Monoid G'] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [DistribMulAction G' V'] [SMulCommClass G' ℂ V'] {M : Cochain P G} {M' : Cochain P G'}

theorem isRep_prod (h : IsRep e M) (h' : IsRep e M') : IsRep e fun i j => (M i j, M' i j) := by
  have word (γ) : holonomy (fun i j => (M i j, M' i j)) γ = (holonomy M γ, holonomy M' γ) := by induction γ <;> simp [*, Prod.one_eq_mk]
  exact ⟨⟨fun i => Prod.ext (h.refl i) (h'.refl i), fun a b c => Prod.ext (h.trans a b c) (h'.trans a b c)⟩,
    fun c => word _ ▸ Prod.ext (h.turn c) (h'.turn c)⟩

theorem exists_hom (h : IsRep e M) (h' : IsRep e M') {Λ : ℝ} (h₀ : 0 ≤ Λ) (le : NormLE V M Λ) (le' : NormLE V' M' Λ) :
    ∃ N : Cochain P (Module.End ℂ (V' →L[ℂ] V)), IsRep e N ∧ NormLE (V' →L[ℂ] V) N (Λ * Λ) ∧ ∀ i j T v, N i j T v = M i j • T (M' j i • v) := by
  let N : Cochain P (Module.End ℂ (V' →L[ℂ] V)) := fun i j =>
    { toFun T := (DistribSMul.toLinearMap ℂ V (M i j)).mkContinuous Λ (le i j) ∘L T ∘L (DistribSMul.toLinearMap ℂ V' (M' j i)).mkContinuous Λ (le' j i)
      map_add' := by simp
      map_smul' := by simp }
  have hN (i j T v) : N i j T v = M i j • T (M' j i • v) := rfl
  let ρ : G × G'ᵐᵒᵖ →* Function.End (V' → V) :=
    { toFun g T v := g.1 • T (g.2.unop • v)
      map_one' := funext₂ fun T v => show _ = T v by simp
      map_mul' g g' := funext₂ fun T v => show _ = g.1 • g'.1 • T (g'.2.unop • g.2.unop • v) by simp [mul_smul] }
  refine ⟨N, isRep_of_eval (fun _ : Unit => (isRep_prod h h'.op).map ρ) (fun (T : V' →L[ℂ] V) _ => (T : V' → V))
    (fun _ _ h => DFunLike.coe_injective (congrFun h ())) fun _ _ _ _ => rfl, fun i j T => (N i j T).opNorm_le_bound (by positivity) fun v => ?_, hN⟩
  grw [hN, le i j, T.le_opNorm, le' j i]; linarith

theorem dbar_apply_holo {J : ℂ → V' →L[ℂ] V} {f : ℂ → V'} {z : ℂ} (hJ : DifferentiableAt ℝ J z) (hf : DifferentiableAt ℂ f z) :
    dbar (fun z => J z (f z)) z = dbar J z (f z) := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ V' V ℝ ℝ).hasFDerivAt.comp z hJ.hasFDerivAt).clm_apply (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [dbar, HasFDerivAt.fderiv (f := fun z => J z (f z)) this]
  simp [dbar, smul_smul]; abel

theorem fubini_le_far (z : ℂ) : fubini z ≤ far z := Real.sqrt_le_iff.2 ⟨(far_pos z).le, by unfold far; nlinarith [norm_nonneg z]⟩

theorem far_le (z : ℂ) : far z ≤ 3 * fubini z := by
  have : 1 ≤ fubini z := Real.le_sqrt_of_sq_le (by simp)
  have : ‖z‖ ≤ fubini z := Real.le_sqrt_of_sq_le (by simp)
  unfold far; linarith

end Lift

open Lift in
theorem exists_lift (P : Finset ℂ) (he : 0 < e) : ∃ C : ℕ,
    ∀ (G V G' V' : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V]
      [Monoid G'] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [DistribMulAction G' V'] [SMulCommClass G' ℂ V']
      (M : Cochain P G) (M' : Cochain P G') (p : V →L[ℂ] V') (s : V' →L[ℂ] V) (n k : ℕ), IsRep e M → IsRep e M' →
      NormLE V M (2 ^ n) → NormLE V' M' (2 ^ n) → (∀ v, ‖s v‖ ≤ ‖v‖) → (∀ v, p (s v) = v) → (∀ i j v, p (M i j • v) = M' i j • p v) → 0 < n → C * n ≤ k →
    ∀ f', IsSection M' f' → AtMost f' (far · ^ k) →
      ∃ f, IsSection M f ∧ AtMost f (C ^ k * far · ^ k) ∧ ∀ i : Chart P, ∀ z ∈ i.set, p (f i z) = f' i z := by
  obtain ⟨K, hK, hP, A, smooth⟩ := Cusp.exists_smooth P he
  obtain ⟨B, correct⟩ := IsSmooth.correct he hK hP
  refine ⟨2 ^ B * 2 ^ (A * 2) * 3 + 2 ^ (A * 2) + B, fun G V G' V' _ _ _ _ _ _ _ _ _ _ _ M M' p s n k hM hM' le le' hs ps pM hn hk f hf hle => ?_⟩
  have nk : n ≤ k := (Nat.le_mul_of_pos_left n (by positivity)).trans hk
  obtain ⟨N, rep, norm, hN⟩ := exists_hom hM hM' (by positivity) le le'
  obtain ⟨J, hJ, -, hull, bound⟩ := smooth _ (V' →L[ℂ] V) N rep s
  obtain ⟨leJ, leD⟩ := bound (2 * n) (by rwa [two_mul, pow_add]) (by omega)
  have pJ (i : Chart P) (z) (h : z ∈ i.set) : ∀ v, p (J i z v) = v := by
    refine convexHull_min (t := {T : V' →L[ℂ] V | ∀ v, p (T v) = v}) ?_ (fun T hT T' hT' a b _ _ h v => by simp [hT v, hT' v, ← add_smul, h]) (hull i z h)
    rintro _ ⟨γ, ⟨hγ, -⟩, rfl⟩
    induction γ with
    | nil => exact ps
    | cons q γ ih =>
      obtain ⟨⟨w, h₁, h₂⟩, rest⟩ := List.forall_mem_cons.1 hγ
      refine fun v => (congrArg p (hN q.1 q.2 (holonomy N γ • s) v)).trans ?_
      rw [pM, ih rest, smul_smul, hM'.inv h₁ h₂, one_smul]
  have size : (2 : ℝ) ^ (A * (2 * n)) * ‖s‖ ≤ (2 ^ (A * 2)) ^ k := by
    grw [s.opNorm_le_bound zero_le_one (by simpa), mul_one, ← pow_mul, mul_assoc, nk]; simp
  have diff (i : Chart P) (z) (h : z ∈ i.set) := ((hJ.smooth i).contDiffAt (Chart.mem_nhds h)).differentiableAt (by simp)
  have eq (i : Chart P) (z) (h : z ∈ i.set) := dbar_apply_holo (diff i z h) ((hf.holo i).differentiableAt (Chart.mem_nhds h))
  have ker (i : Chart P) (z) (h : z ∈ i.set) (v t) : p (fderiv ℝ (J i) z t v) = 0 :=
    DFunLike.congr_fun ((((p ∘L .apply ℂ V v).restrictScalars ℝ).hasFDerivAt.comp z (diff i z h).hasFDerivAt).unique
      ((hasFDerivAt_const v z).congr_of_eventuallyEq (Filter.mem_of_superset (Chart.mem_nhds h) fun z h => pJ i z h v))) t
  obtain ⟨u, hu, near, pu⟩ := correct G V M n k hM le hn (le_trans (by gcongr; simp) hk) (fun i z => J i z (f i z)) ((2 ^ (A * 2)) ^ k * 3 ^ k)
    ⟨fun i j z hi hj => by simp [hJ.glued hi hj, hN, hf.glued hj hi], fun i =>
      ((ContinuousLinearMap.restrictScalarsL ℂ V' V ℝ ℝ).contDiff.comp_contDiffOn (hJ.smooth i)).clm_apply
        ((((p.contDiff.comp_contDiffOn ((s.differentiable.comp_differentiableOn (hf.holo i)).contDiffOn i.isOpen)).congr
          fun z _ => (ps (f i z)).symm)).restrict_scalars ℝ)⟩ (by positivity)
    (fun i z h => by
      beta_reduce; rw [eq i z h]
      refine ((dbar (J i) z).le_of_opNorm_le_of_le (leD i z h) (hle i z h)).trans ?_
      by_cases m : z ∈ K
      · have := far_pos z
        simp only [Set.indicator_of_mem m]; rw [mul_assoc _ (3 ^ k), ← mul_pow]; gcongr ?_ * ?_ ^ k; exact Lift.far_le z
      · simp [m])
    p.ker p.isClosed_ker (fun i j v (h : p v = 0) => by simp [pM, h]) fun i z h => by rw [eq i z h]; simp [dbar, ker i z h]
  refine ⟨u, hu, fun i z h => ?_, fun i z h => by simpa [sub_eq_zero, pJ i z h _] using pu i z h⟩
  have := far_pos z
  have h₁ : ‖u i z - J i z (f i z)‖ ≤ (2 ^ B * 2 ^ (A * 2) * 3) ^ k * far z ^ k := (near i z h).trans <| by
    have : 0 ≤ fubini z := Real.sqrt_nonneg _
    rw [mul_pow, mul_pow, ← pow_mul 2 B, ← mul_assoc]; beta_reduce; gcongr
    exacts [one_le_two, Lift.fubini_le_far z]
  grw [norm_le_norm_sub_add (u i z) (J i z (f i z)), h₁, (J i z).le_of_opNorm_le_of_le ((leJ i z h).trans size) (hle i z h)]
  beta_reduce; rw [← add_mul]; gcongr
  refine (pow_add_pow_le (by positivity) (by positivity) (by omega)).trans ?_
  gcongr; simp

end PCurvatureTheory
