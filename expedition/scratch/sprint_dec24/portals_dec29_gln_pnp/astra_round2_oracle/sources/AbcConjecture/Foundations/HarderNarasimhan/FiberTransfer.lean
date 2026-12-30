module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxMaps
public import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity
import AbcConjecture.Foundations.HarderNarasimhan.LaxLimits.Ultraproducts

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → FiberFiltration M) (s : OnePoint K)
theorem bot_step {V : FiberFiltration M} (h : ip V (hInf p N z s) ≤ ∑ v ∈ N, ip V (z v)) (a : ℝ) :
    ip (Fil.ind (V.step a)) (hInf p N z s) ≤ ∑ v ∈ N, ip (Fil.ind (V.step a)) (z v) :=
  Fil.inner_indicator_step_le_sum N (fun _ => LaxLimits.sum_inner_le p N z s _) (hInf_mean p N z s) h a
theorem bot_chain (C : M.FChain)
    (h : ∀ j, ip (Fil.ind (C.c j)) (hInf p N z s) ≤ ∑ v ∈ N, ip (Fil.ind (C.c j)) (z v)) :
    C.grFil (hInf p N z s) = hInf p N (fun v => C.grFil (z v)) s := by
  obtain ⟨ρ, hρ⟩ := exists_lax_gr C
  refine Fil.eq_of_step_le_of_mean (LaxLimits.gr_step_le p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.grFil x).mean = x.mean := fun x => Fil.mean_mapVal _ _ _ x
  simp only [hInf_mean, mean, le_refl]
theorem sq_hInf {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : Lat M, FiniteLengthSystem.lg O ≤ δ →
    dist (hInf p N (fun v => inducedFiltration₂ ⊤ O le_top (z v)) s) (inducedFiltration₂ ⊤ O le_top (hInf p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := LaxLimits.exists_sum_dist_clip_lt N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → FiberFiltration M, w = fun v => (z v).clip A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, nrm (w v)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => nrm_nonneg _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (hInf_lip p N (fun v => inducedFiltration₂ ⊤ O le_top (z v)) (fun v => inducedFiltration₂ ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => dist_inducedFiltration_le _ _ _ _ _)
  have h₂ := (dist_inducedFiltration_le ⊤ O le_top _ _).trans (hInf_lip p N z w s)
  have h₃ : dist (inducedFiltration₂ ⊤ O le_top (hInf p N w s)) (hInf p N (fun v => inducedFiltration₂ ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((LaxLimits.sq_bounded p N w s A.coe_nonneg (fun v _ => hw ▸ Fil.within_clip_self _ _) O).trans ?_)
    have root : √(FiniteLengthSystem.lg O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (FiniteLengthSystem.lg O)]
  have h₄ := dist_triangle4 (hInf p N (fun v => inducedFiltration₂ ⊤ O le_top (z v)) s)
    (hInf p N (fun v => inducedFiltration₂ ⊤ O le_top (w v)) s) (inducedFiltration₂ ⊤ O le_top (hInf p N w s)) (inducedFiltration₂ ⊤ O le_top (hInf p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem strongFiber_clip_tail_le (A : ℝ≥0) : dist (hInf p N z s) ((hInf p N z s).clip (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).clip A) := by
  have within : (hInf p N (fun v => (z v).clip A) s).Within (N.card * A : ℝ≥0) := by
    simpa using LaxLimits.within_hInf p N (fun v => (z v).clip A) s fun v _ => Fil.within_clip_self (z v) A
  exact (Fil.dist_clip_le_two_mul_of_within within).trans (mul_le_mul_of_nonneg_left (hInf_lip p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteLengthSystem.{0} K} {M' : FiniteLengthSystem.{0} K} (U : FiniteLengthSystem.IsUltra 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem uniformIntegrable_strongFiber (hx : ∀ v ∈ N, UniformlySquareIntegrableFamily 𝒰 (x v)) : UniformlySquareIntegrableFamily 𝒰 fun i => hInf p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := exists_clip_of_uniformIntegrable N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (strongFiber_clip_tail_le p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem hInf_ultra (hx : ∀ v ∈ N, UniformlySquareIntegrableFamily 𝒰 (x v)) (y : OnePoint K → FiberFiltration M') (hy : ∀ v ∈ N, IsLim U (x v) (y v)) :
    IsLim U (fun i => hInf p N (fun v => x v i) s) (hInf p N y s) := by
  obtain ⟨H, hH⟩ := (uniformIntegrable_strongFiber p N s hC x hx).exists_isLim U hC
  suffices h : ∀ ε > 0, dist H (hInf p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, near⟩ := LaxLimits.exists_approx p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have Q0 : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (uniformIntegrable_of_within fun i => LaxLimits.within_of_intLab (hw v i)).exists_isLim U hC
  have lim := LaxLimits.isLim_inv_smul p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at near lim
  have ui : ∀ v, UniformlySquareIntegrableFamily 𝒰 fun i => Q • w v i := fun v =>
    uniformIntegrable_of_within (R := Q * R) fun i => (LaxLimits.within_of_intLab (hw v i)).smul Q
  have h₁ : dist H (hInf p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.dist_le hC (uniformIntegrable_strongFiber p N s hC x hx) (uniformIntegrable_strongFiber p N s hC _ fun v _ => ui v) lim <| near.mono fun i hi =>
      (hInf_lip p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (hInf p N y s) (hInf p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (hInf_lip p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v hv =>
      (hy v hv).dist_le hC (hx v hv) (ui v) ((hW v).smul Q0) (near.mono fun i hi => hi v hv)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (hInf p N y s) (hInf p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.AbcFoundations.HarderNarasimhan.isLim_iff_eq_lim {x : ∀ i, (M i).F} (hx : Fil.UniformlySquareIntegrable 𝒰 x) (y : M'.F) : IsLim U x y ↔ y = U.lim x := by
  have key : ∀ A : ℝ → (PP.pi fun i => (M i).toPP).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.cls fun i => (x i).step b := fun A hA b => by
    rw [show A b = PP.piSub fun i => (x i).step b from PP.Sub.ext fun w => (hA b w).trans PP.mem_piSub.symm]; rfl
  constructor
  · intro h
    refine Fil.ext (funext fun a => ?_)
    rw [h (fun b => PP.piSub fun i => (x i).step b) (fun _ _ => PP.mem_piSub) a, (U.toRkLat Unit).lim_step hx]
    rfl
  · rintro rfl A hA a
    rw [(U.toRkLat Unit).lim_step hx]
    simp only [key A hA, FiniteLengthSystem.IsUltra.toRkLat_cls]
theorem hInf_lim (hx : ∀ v ∈ N, Fil.UniformlySquareIntegrable 𝒰 (x v)) :
    hInf p N (fun v => U.lim (x v)) s = U.lim fun i => hInf p N (fun v => x v i) s :=
  (isLim_iff_eq_lim U (uniformIntegrable_strongFiber p N s hC x hx) _).1
    (hInf_ultra p N s U hC x hx _ fun v hv => (isLim_iff_eq_lim U (hx v hv) _).2 rfl)
end Ultra
theorem bot_ultra {I : Type} {𝒰 : Ultrafilter I} (C : I → M.FChain) {M' : FiniteLengthSystem.{0} K}
    (U : FiniteLengthSystem.IsUltra 𝒰 (fun i => (C i).gr) M') {V : FiberFiltration M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : ip V (hInf p N z s) ≤ ∑ v ∈ N, ip V (z v)) :
    (U.degen fun i => (C i).degen).fil (hInf p N z s) =
      hInf p N (fun v => (U.degen fun i => (C i).degen).fil (z v)) s := by
  simp only [U.degen_fil]
  rw [hInf_lim p N s U (fun i => (C i).degen.mass.le) (fun v i => (C i).degen.fil (z v))
    fun v _ => FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil _ _]
  congr 1
  funext i
  refine bot_chain p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [Fil.ind_top, Fil.inner_const_left, one_mul, hInf_mean, le_refl]
  · simp only [Fil.ind_bot, coneInner_zero_left, Finset.sum_const_zero, le_refl]
  · exact bot_step p N z s h t
end AbcFoundations.JetTheory
