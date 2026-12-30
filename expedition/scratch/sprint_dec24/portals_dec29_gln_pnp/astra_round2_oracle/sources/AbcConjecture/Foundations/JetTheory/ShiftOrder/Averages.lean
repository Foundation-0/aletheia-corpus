module

public import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.ShiftOrder
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {𝒦 : Set X}

theorem nrm_proj_le (h : IsCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, ip z u ≤ ip z' u) :
    nrm (proj 𝒦 z) ≤ nrm (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := proj_cone h hc z
  have h₁ := (proj_cone h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (abs_coneInner_le (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [nrm_nonneg (proj 𝒦 z')]

theorem proj_eq_of_le (h : IsCone 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, ip z v ≤ ip u v)
    (e' : nrm u ^ 2 ≤ ip z u) : proj 𝒦 z = u := by
  have short := nrm_proj_le h hc e
  rw [proj_eq_self (h.cconv hc) hu] at short
  have near := (proj_cone h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (nrm_nonneg _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem nrm_sq_proj (h : IsCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    nrm z ^ 2 = nrm (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq, (proj_cone h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction Ren X] [MetricSpace X] [HCone X] [Hadamard X] [IsIsometricSMul Ren X]
  [SMulCommClass Ren ℝ≥0 X] {Δ : Type}

def stabOn (Z : NameSampleSpace → Δ) (J : Finset Name) : Subgroup Ren :=
  stab (Setoid.ker Z) ⊓ (symOn J).subgroupOf (GG Name)

theorem mem_stabOn {Z : NameSampleSpace → Δ} {J : Finset Name} {g : Ren} : g ∈ stabOn Z J ↔ variableMap₂ g Z = Z ∧ Renaming g.1 J :=
  and_congr varMove_eq_iff_mem_stabilizer.symm Iff.rfl

theorem finite_stabOn (Z : NameSampleSpace → Δ) (J : Finset Name) : Finite (stabOn Z J) :=
  haveI := finite_symOn J
  Finite.of_injective (fun g : stabOn Z J => (⟨g.1.1, g.2.2⟩ : symOn J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : symOn J => s.1) e))

theorem proj_mem_of_orbit {I I₀ : Finset Name} (hd : Disjoint I I₀) {Z : NameSampleSpace → Δ} (hZ : DependsOn Z (I : Set Name))
    {y : X} (hy : LivesOn I y) {A : Set X} (hA : IsClosedConvexNonempty A)
    (h : ∀ (g : Ren) (J : Finset Name), variableMap₂ g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    prZ Z y ∈ A := by
  let F : Finset Name → Set X := fun J => {v | ∀ g ∈ stabOn Z (J \ I₀), g • v = v}
  have cc : ∀ J, IsClosedConvexNonempty (F J) := fun J => (cone_fixed _).1.cconv (cone_fixed _).2
  have anti : Antitone F := fun J J' hJ v hv g hg =>
    hv g (mem_stabOn.2 ((mem_stabOn.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff hJ le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : Ren) (J : Finset Name), variableMap₂ g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun hv g J hg r hJ => Set.mem_iInter.1 hv J g (mem_stabOn.2 ⟨hg, ?_⟩),
      fun hv => Set.mem_iInter.2 fun J g hg =>
        hv g _ (mem_stabOn.1 hg).1 (mem_stabOn.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint hJ]
  have lim := tendsto_proj_iInter cc anti ⟨0, Set.mem_iInter.2 fun J g _ => g_zero g⟩ y
  rw [inter, sub_off hd hZ hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := finite_stabOn Z (J \ I₀)
  let _ := Fintype.ofFinite (stabOn Z (J \ I₀))
  have : IsIsometricSMul (stabOn Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (stabOn Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun hv g => hv g.1 g.2, fun hv g hg => hv ⟨g, hg⟩⟩
  rw [fixed, ← bary_orbit]
  refine bary_mem _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (mem_stabOn.1 g.2).1 (mem_stabOn.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {Γ Δ : Type} {I I' : Finset Name}

theorem dist_box_left_of_livesOn_livesOff {x y y' : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x) (hy : LivesOff W I y)
    (hy' : LivesOff W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (Blk.names I).g⁻¹ • v = v := fun v => by rw [Blk.names, inv_one, one_smul]
  exact (N_cancel (B := Blk.names I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem cconv_setOf_livesOff_inner_box_le {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x) (hy : LivesOff W I y) (u : W.M.F) :
    IsClosedConvexNonempty {w | LivesOff W I w ∧ ip (x ⊞₂ y) u ≤ ip (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := cone_livesOff (W := W) I
  have cont : Continuous fun w : W.M.F => ip (x ⊞₂ w) u :=
    continuous_coneInner.comp ((continuous_box.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.cconv closed).convex w hw.1 w' hw'.1 t ht
  have geo : x ⊞₂ geo w w' t = geo (x ⊞₂ w) (x ⊞₂ w') t := by
    refine geo_unique ht ?_ ?_
    · rw [dist_box_left_of_livesOn_livesOff hN hx hw.1 mem, dist_box_left_of_livesOn_livesOff hN hx hw.1 hw'.1, dist_geo_left w w' ht]
    · rw [dist_box_left_of_livesOn_livesOff hN hx mem hw'.1, dist_box_left_of_livesOn_livesOff hN hx hw.1 hw'.1, dist_geo_right w w' ht]
  have conc := gconcave_inner u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [geo, coneInner_comm _ u, coneInner_comm _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [coneInner_comm _ u, coneInner_comm _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem inner_box_le_inner_box_prZ (hd : Disjoint I I') {Z' : NameSampleSpace → Δ} (hZ' : DependsOn Z' (I' : Set Name)) {x y u : W.M.F}
    (hN : InInvariantPolarCone x) (hx : LivesOn I x) (hy : LivesOn I' y)
    (hu : ∀ (g : Ren) (J : Finset Name), variableMap₂ g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    ip (x ⊞₂ y) u ≤ ip (x ⊞₂ prZ Z' y) u := by
  refine (proj_mem_of_orbit hd.symm hZ' hy (cconv_setOf_livesOff_inner_box_le hN hx (hy.off hd) u) fun g J hg r hJ => ?_).2
  refine ⟨(hy.off hd).g r hJ.symm, le_of_eq ?_⟩
  rw [← inner_smul_invariant g, g_box, hx g J r hJ.symm, hu g J hg r hJ]

theorem projLivesOn_box (hd : Disjoint I I') {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x) (hy : LivesOn I' y) :
    projLivesOn I (x ⊞₂ y) = x ⊞₂ pr0 y := by
  obtain ⟨cone, closed⟩ := cone_livesOn (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := proj_cone isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 y
  have orth : ip x (pr0 y) = 0 := hN.inner_eq_zero_of_invariant ⟨I, hx⟩ inv
  refine proj_eq_of_le cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v hv => ?_) ?_
  · rw [← proj_const_eq_projInvariant ()]
    exact inner_box_le_inner_box_prZ hd (fun _ _ _ => rfl) hN hx hy fun g J _ r hJ => hv g J r hJ.symm
  · have h₁ := coneInner_box_superadditive (x ⊞₂ y) x (pr0 y)
    have h₂ := coneInner_box_superadditive x x y
    have h₃ := coneInner_box_superadditive (pr0 y) x y
    rw [coneInner_self, inner_eq_zero_of_inN_of_livesOn hd hN hx hy, coneInner_comm] at h₂
    rw [coneInner_comm _ x, orth, coneInner_comm _ y, coneInner_comm (pr0 y)] at h₃
    rw [nrm_box_sq, orth]
    change ip y (pr0 y) = nrm (pr0 y) ^ 2 at sq
    linarith

end AbcFoundations.JetTheory.ShiftOrder
