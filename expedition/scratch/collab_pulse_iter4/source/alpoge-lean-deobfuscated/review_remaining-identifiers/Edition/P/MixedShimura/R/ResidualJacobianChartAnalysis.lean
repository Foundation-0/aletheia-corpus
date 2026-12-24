/- Reading edition
Shows coordinates on weakly special charts are analytic with injective derivatives, finds
compact sets of translates near a point, and proves Zariski closures of special loci are
covered by group translates.
-/

import P.MixedShimura.A.AnalyticContinuityAndVanishingTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LevelSaturatedSlices
open Siegel2 MixedShimura2.C Filter Topology MvPolynomial Matrix
open Siegel2.F (coordForm embed2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (f : factorization3) {𝒯 : Finset (Finset (LayeredIndex g M))} (b : ThetaFamilyStructure g r M 𝒯) {𝔩 : Lie (g + r)} {T : CoordinateFamily (g + r)}
include f in
theorem analyticOnNhd_of_differentiableOn {D Φ Ξ} (h : WeaklySpecialChart 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w u =>
  analytic_at_co_comp f.hB1 (fun i j => h.hAnalytic2 i j w u) (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1 M
include f b in
theorem theta_tangent_eq_zero_of_proportional {D Φ Ξ} (h : WeaklySpecialChart 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ c, co M (Φ w) c ≠ 0 →
    Function.Injective (fderiv ℂ (fun w => embed2 (co M) c (Φ w)) w) := fun w z c h0 => by
  have mem : ∀ w ∈ D, Φ w ∈ siegelBlockMatrices g r := fun w u => (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1
  have hAnalytic2 := analyticOnNhd_of_differentiableOn (M := M) f h w z
  refine (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan w z).1 y ?_
  have L : HasDerivAt (fun t : ℂ => w + t • y) y 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add w
  have e0 : w = w + (0 : ℂ) • y := by simp
  have ev := (show Tendsto (fun t : ℂ => w + t • y) (𝓝 0) (𝓝 w) by simpa using L.continuousAt.tendsto).eventually
    (Eventually.and (h.op.1.mem_nhds z) ((hAnalytic2 c).continuousAt.eventually_ne h0))
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.hAnalytic2 i j w z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  have d2 := (differentiableAt_pi.2 fun i => ((hAnalytic2 i).div (hAnalytic2 c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => embed2 (co M) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) w y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (w + t • y)) i) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (Φ w)) :=
      (((f.hB1 g r).1 _ (mem w z)).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (Φ w) + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm (Φ w))
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, ← e0]; rfl)).congr_deriv
      (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine b.theta_tangent_eq_zero_of_proportional _ (mem w z) (Matrix.of Δ) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) c) 0 / co M (Φ w) c) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t u => (mem _ u.1).1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c)).congr_of_eventuallyEq (ev.mono fun t u => (div_mul_cancel₀ _ u.2).symm))]
    simp only [Function.comp, ← e0, embed2, Pi.zero_apply]
    ring
include G l b in
theorem hCompact2 (n : TorsionMatrixCompatibility 𝔩 T) (periodLinearMap : ∀ {K}, K ⊆ siegelBlockMatrices g r → IsCompact K → {Z | (∃ γ, FixesLowVectors γ ∧ Z = act2 γ.1 '' lieLocus 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite)
    {x c} (m : x ∈ siegelBlockMatrices g r) (h0 : co M x c ≠ 0) : ∃ K ⊆ siegelBlockMatrices g r ∩ orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 T), IsCompact K ∧
    ∀ᶠ u in 𝓝 (embed2 (co M) c x), ∀ z ∈ lieLocus 𝔩 T, co M z c ≠ 0 → embed2 (co M) c z = u → ∃ p ∈ K, NonzeroScalarProportional (co M p) (co M z) := by
  obtain ⟨⟨U, hU, xU⟩, hOffWitnesses⟩ := b.off x m
  choose cc hc using hOffWitnesses
  have o : ∀ i, co M x i ≠ 0 → ∀ᶠ u in 𝓝 (embed2 (co M) c x), u i ≠ 0 := fun i h =>
    (continuous_apply i).continuousAt.eventually_ne (div_ne_zero h h0)
  obtain ⟨K, K1, K2, hKCompact⟩ := local_compact_nhds (((eventually_all_finset U).2 fun i h => o _ (Finset.prod_ne_zero_iff.1 xU i h)).and
    (eventually_all.2 fun i => o _ (hc i)))
  obtain ⟨K', s1, s2, hPreimageSpec⟩ := b.proper K hKCompact fun y h => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 (K2 h).1⟩, fun o => ⟨_, (K2 h).2 o⟩⟩
  refine ⟨⋃ Z ∈ {Z | (∃ γ ∈ degree_closure_realization g r M, Z = act2 γ.1 '' lieLocus 𝔩 T) ∧ (Z ∩ K').Nonempty}, K' ∩ closure Z, Set.iUnion₂_subset ?_,
    Set.Finite.isCompact_biUnion ((periodLinearMap s1 s2).subset fun _ h => ⟨h.1.imp fun _ u => ⟨fixes_low_of_mem_level_group l u.1, u.2⟩, h.2⟩) fun _ _ =>
      s2.inter_right isClosed_closure, Eventually.mono K1 ?_⟩
  · rintro _ ⟨⟨γ, u, rfl⟩, -⟩ y ⟨hyMem, y2⟩
    obtain ⟨𝔪, e⟩ := exists_conjugate_lie2 G γ 𝔩
    have t := (eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l u) e).2.2 T n.1
    obtain ⟨z, hzMem, hzEq⟩ := t.2.2.1.ge ((l.hPartitionInput g r _ _ (t.1 n)).2.2.1 y (s1 hyMem) (t.2.2.1 ▸ y2))
    exact ⟨s1 hyMem, γ, u, z, hzMem, hzEq.symm⟩
  rintro _ h z hz - rfl
  obtain ⟨γ, u, p, hp, rfl⟩ := hPreimageSpec z hz.1 (co M z c)⁻¹ (Set.mem_of_eq_of_mem (funext fun i => (div_eq_inv_mul _ _).symm) h)
  have : p ∈ act2 γ⁻¹.1 '' lieLocus 𝔩 T := ⟨_, hz, arithmetic_action_inv_apply2 G l (fixes_low_of_mem_level_group l u) (s1 hp)⟩
  exact ⟨p, Set.mem_biUnion ⟨⟨_, inv_mem u, rfl⟩, p, this, hp⟩ ⟨hp, subset_closure this⟩, ((b.mem γ).1 u).2 p (s1 hp)⟩
theorem eval2 {A κ : Type} (θ : A → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial (κ × κ) ℂ} {k} (h : P.IsHomogeneous k) :
    (fun y => eval (fun k => θ y k.1 * x k.2) P) ∈ coordForm θ :=
  ⟨_, _, h.aeval (fun k => X k.1 * C (x k.2)) fun k => (isHomogeneous_X ℂ k.1).mul (isHomogeneous_C _ _), fun _ => trivial,
    funext fun y => RingHom.congr_fun (g := (eval (θ y)).comp (aeval fun k : κ × κ => X k.1 * C (x k.2) : _ →ₐ[ℂ] _).toRingHom)
      (ringHom_ext (by simp) (by simp)) P⟩
include l f in
theorem cast_val_of_dvd (g : ℕ) : EventuallyOnPositiveMultiples fun M => ∀ r (𝔩 : Lie (g + r)) T, TorsionMatrixCompatibility 𝔩 T → ∃ s, ∀ z ∈ siegelBlockMatrices g r,
    (∀ f ∈ coordForm (co M), (∀ y ∈ lieLocus 𝔩 T, f y = 0) → f z = 0) → ∃ δ : SubFamily (g + r), (TorsionMatrixCompatibility 𝔩 (act2 δ.1 s) ∧ hFinMod 𝔩 (act2 δ.1 s) = hFinMod 𝔩 T) ∧
      ∃ γ ∈ degree_closure_realization g r M, act2 γ.1 z ∈ lieLocus 𝔩 (act2 δ.1 s) := EventuallyOnPositiveMultiples.mono (f.modelPairs g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.hMatrixInput g r).2.1
  have m := (q T n.1).1.admissible_inf_normalizer l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : modular_uniform_below_budget g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.minimalSubvarieties g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, hFamilySpec, hFamilyProperty⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, hDeltaSpec⟩ := (hFamilyProperty z hz s s2.1).1 fun P hP => (hFamilySpec P hP).2.elim fun k hk =>
    h _ (eval2 (co M) (co M s) hk) fun y hy => (hFamilyProperty y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [arithmeticAction_one_apply, arithmeticAction_one_apply]
      exact ⟨m.mem_lie_domain_iff_admissible.1 (locus_mono le T hy), s2, ((l.hPartitionInput g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.hPartitionInput g r 𝔩 _ ((((l.hMatrixInput g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.partner_le l).trans inf_le_right))).2.1 _ hDeltaSpec
  have e := (l.indepBound g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 hDeltaSpec c2).2.1
  rw [s2.mixed_dim_eq_kernel_add_projected l c2, m.mixed_dim_eq_kernel_add_projected l c1, ← (l.indepBound g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (mem_own_lie_domain 𝔩 c1.1)⟩
end MixedShimura2.LevelSaturatedSlices
