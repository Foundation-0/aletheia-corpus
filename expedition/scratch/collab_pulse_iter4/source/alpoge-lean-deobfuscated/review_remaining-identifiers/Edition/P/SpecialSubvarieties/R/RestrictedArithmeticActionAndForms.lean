/- Reading edition
Proves the arithmetic action on Siegel space is a continuous group action, defines locally
holomorphic invariant bounded sections on subsets, and shows global bounded forms restrict
to them under admissible subgroups.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.T.TranslateFinitenessForWeakLoci
import P.Siegel.T.ThetaLevelGroupStructure
import P.Siegel.S.SiegelHolomorphyClosure

set_option autoImplicit false
noncomputable section
namespace Siegel4.commonModelFieldGenerator
open Matrix Complex Siegel2
variable {g : ℕ}

theorem arithmeticAction_mul_apply (a b : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 (a * b).1 τ = act2 a.1 (act2 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [h1, h1, h1, Submonoid.coe_mul, show intToRat (a.1 * b.1) = intToRat a.1 * intToRat b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem arithmeticAction_mem_of_terms (a : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 a.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem arithmeticAction_one_apply {τ : CoordinateFamily g} : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := gram_bounds g
  rw [h1, OneMemClass.coe_one, show intToRat (1 : MatrixFamily g ℤ) = 1 by simp [intToRat]]
  exact (h3 τ).1
theorem inv_action_action (a : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 a⁻¹.1 (act2 a.1 τ) = τ := by
  rw [← arithmeticAction_mul_apply _ _ hτ, inv_mul_cancel, arithmeticAction_one_apply]
theorem action_action_inv (a : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 a.1 (act2 a⁻¹.1 τ) = τ := by
  rw [← arithmeticAction_mul_apply _ _ hτ, mul_inv_cancel, arithmeticAction_one_apply]
theorem continuousOn_arithmeticAction (a : SubFamily g) : ContinuousOn (act2 a.1) (siegelProof g) := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [show act2 a.1 = rationalSymplecticAction (intToRat a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def IsHolomorphicOn (W : Set (CoordinateFamily g)) (u : CoordinateFamily g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def restrictedStabilizer (W : Set (CoordinateFamily g)) : Subgroup (SubFamily g) where
  carrier := {γ | ∀ τ ∈ siegelProof g, act2 γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [arithmeticAction_mul_apply _ _ hτ, ha _ (arithmeticAction_mem_of_terms b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [arithmeticAction_one_apply]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (arithmeticAction_mem_of_terms a⁻¹ hτ), action_action_inv _ hτ]
structure AdmissibleSubgroup (M : ℕ) (W : Set (CoordinateFamily g)) (Δ : Subgroup (SubFamily g)) : Prop where
  le : Δ ≤ diagonal_equalizer_stable g M
  hCeilLe : Δ ≤ restrictedStabilizer W
  fin : (Δ.subgroupOf (restrictedStabilizer W)).FiniteIndex
structure IsRestrictedBoundedForm (W : Set (CoordinateFamily g)) (Δ : Subgroup (SubFamily g)) (M b : ℕ) (u : CoordinateFamily g → ℂ) : Prop where
  holomorphic : IsHolomorphicOn W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = act2 δ.1 τ) ∧ thetaConstantAtLevel M τ' = s • thetaConstantAtLevel M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖thetaConstantAtLevel M τ‖ ^ b

variable {W : Set (CoordinateFamily g)} {Δ : Subgroup (SubFamily g)} {M : ℕ} {u : CoordinateFamily g → ℂ}
theorem restricted_of_isBoundedThetaForm {b : ℕ} (hW : W ⊆ siegelProof g) (h : IsBoundedThetaForm M b u) : IsRestrictedBoundedForm W Δ M b u :=
  ⟨h.holomorphic.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem admissible_inf_stabilizer {𝒯 : Finset (Finset (LayeredIndex g M))} (hL : GradingRep g M 𝒯) (W : Set (CoordinateFamily g)) : AdmissibleSubgroup M W (diagonal_equalizer_stable g M ⊓ restrictedStabilizer W) := by
  have := (theta_level_group_properties g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem differentiableOn_comp_chart {τ₀ : CoordinateFamily g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → CoordinateFamily g} (hΦ : GaussianRayAgreement W τ₀ m D Φ)
    (hu : IsHolomorphicOn W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.holomorphic fun w hw => hΦ.commutant_bound_of_pow_sub.le ⟨w, hw, rfl⟩
theorem differentiableAt_action_on_line (γ : SubFamily g) (σ S : CoordinateFamily g) (hu : IsHolomorphicOn W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ siegelProof g)
    (hz' : ∀ᶠ w in nhds z, act2 γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (act2 γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => act2 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      SiegelHolomorphy.differentiableAt_comp_action_line gram_bounds γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => act2 γ.1 (σ + w • S) i j)
      {w | act2 γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem eq_of_comp_equiv_symm_eq {𝔩 : Lie g} {τ₀ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ₀) (hΔ : AdmissibleSubgroup M (lieLocus 𝔩 τ₀) Δ) {C : Set (CoordinateFamily g)} (hC : C ⊆ siegelProof g)
    (hc : IsCompact C) : ∃ K ⊆ lieLocus 𝔩 τ₀, IsCompact K ∧ ∀ (γ : SubFamily g), ∀ τ ∈ lieLocus 𝔩 τ₀, act2 γ.1 τ ∈ C → τ ∈ orbitSet Δ K := by
  have h1 := (local_finiteness_and_translate_lifting2 g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : translatesMeeting (lieLocus 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : translatesMeeting (lieLocus 𝔩 τ₀) C × (restrictedStabilizer (lieLocus 𝔩 τ₀) ⧸ Δ.subgroupOf (restrictedStabilizer (lieLocus 𝔩 τ₀))),
      act2 (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((continuousOn_arithmeticAction _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(locus_structure_properties g _ _ hN).2.2.1 _ (arithmeticAction_mem_of_terms _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : translatesMeeting (lieLocus 𝔩 τ₀) C := ⟨act2 γ.1 '' lieLocus 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : act2 γ.1 '' lieLocus 𝔩 τ₀ = act2 (y Z).1 '' lieLocus 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ restrictedStabilizer (lieLocus 𝔩 τ₀) := fun σ hσ => by
      rw [arithmeticAction_mul_apply _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (act2 γ⁻¹.1) e1
        rw [action_action_inv _ (arithmeticAction_mem_of_terms _ hσ), inv_action_action _ hw.1, inv_action_action _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, inv_action_action _ hw.1]
    let q : restrictedStabilizer (lieLocus 𝔩 τ₀) ⧸ Δ.subgroupOf (restrictedStabilizer (lieLocus 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.hCeilLe d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (arithmeticAction_mul_apply _ _ hτ.1).symm⟩⟩,
      (inv_action_action _ hτ.1).symm⟩

end Siegel4.commonModelFieldGenerator
