/- Reading edition
Shows admissibility of a subspace at a point is invariant under congruence elements of the
arithmetic group, and assembles a transport statement from optimal subvariety and Lie
inputs.
-/

import P.Shimura.S.SaturatedProductsAndGenericFibers
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.P.ProductDomainsAndBlockMatrices
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.PeriodBridge
open PureShimura2 MixedDatum Matrix PureShimura2.LinearGroup.SubmoduleModel

theorem admissible_extension_iff_arithmetic_action (x : LieAndAnalyticInputs) {D : Datum2} {γ : IntGL D.n} (h : γ ∈ D.level2 1) (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) :
    D.IsAdmissibleExtension U y ↔ D.IsAdmissibleExtension (U.map (castMap2 γ).mulVecLin) (act2 γ y) := by
  have f : ∀ γ ∈ D.level2 1, ∀ U y, D.IsAdmissibleExtension U y → D.IsAdmissibleExtension (U.map (castMap2 γ).mulVecLin) (act2 γ y) := fun γ h U y a =>
    let n := (PrimeFiltrationFamily.translateWitt x.lv x.map_arithmeticAction2 (((x.lv D 1).1 γ).1 h).1 (PrimeFiltrationFamily.compatible_of_admissible a)).1
    ⟨n.1, n.2.1, PrimeFiltrationFamily.arithmetic_action_mem_mapped_span a.2.2⟩
  have i : castMap2 γ⁻¹ * castMap2 γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [LinearGroup.arithmetic_action_inv_apply2, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem arithmetic_transport_step (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (t : frameTransportUnderBasisChange) : SaturatedActionInvariance := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, hFixed, -⟩ := a.l.orbitEquiv g r g r
  obtain ⟨β, hBetaSpec, -, hBetaLast⟩ := hFixed 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨optSub, hOptSpec⟩ := MixedShimura2.exists_conjugate_lie2 a.G β 𝔥
  have k : ∀ s, ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal s T) ↔ MixedShimura2.IsAdmissibleExtension optSub (MixedShimura2.reindexedBlockDiagonal s (Siegel2.act2 γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l hBetaSpec hOptSpec).2.2 _ h.1).2.1 h
      rwa [hBetaLast s ((m1 _ _).1.1 h.1).1 T hT, MixedShimura2.arithmeticAction_one_apply] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := hBetaLast s s0 T hT
      rw [MixedShimura2.arithmeticAction_one_apply] at e
      have := ((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l (MixedShimura2.fixes_low_inv a.l hBetaSpec) (MixedShimura2.lie_conjugacy_inv β hOptSpec)).2.2 _ h.1).2.1 h
      rwa [← e, MixedShimura2.arithmetic_action_inv_apply2 a.G a.l hBetaSpec ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := MixedShimura2.fixes_low_inv a.l hγ
  have k' : ∀ s, ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal s (Siegel2.act2 γ⁻¹.1 T)) ↔ MixedShimura2.IsAdmissibleExtension optSub (MixedShimura2.reindexedBlockDiagonal s T) := fun s T hT => by
    have := MixedShimura2.arithmetic_action_inv_apply2 a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (MixedShimura2.arithmeticAction_mem_of_terms a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, act2 ε (LinearGroup.prob e₂ p q) = LinearGroup.prob e₂ p (act2 η q) := fun p q => by rw [arithmeticAction_baseChangePointMap e, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have l1 : ε ∈ E₂.level2 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := exists_paired_vector e₂ z
    rw [e, block_diagonal_mulVec_pair, pd.1, pd.1, block_diag_mul, block_diag_mul, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := exists_paired_vector e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (PrimeFiltrationFamily.arithmetic_action_mem_domain h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := exists_paired_vector e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨optSub, G.map (castMap2 ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i ((a.l.subvar g r _
      ((a.l.hOptimalInput g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [admissible_extension_iff_arithmetic_action x l1, ac, (h2 z hz).2]
end MixedShimura3.PeriodBridge
