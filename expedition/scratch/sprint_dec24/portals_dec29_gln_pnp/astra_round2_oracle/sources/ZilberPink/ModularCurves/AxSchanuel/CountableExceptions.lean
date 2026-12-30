import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Estimates
import ZilberPink.ModularCurves.AxSchanuel.CuspExtensionStatement
import ZilberPink.ModularCurves.AxSchanuel.GoodArcs
import ZilberPink.ModularCurves.AxSchanuel.CuspArcs
import ZilberPink.ModularCurves.AxSchanuel.CuspArcsMain
import ZilberPink.ModularCurves.AxSchanuel.ModularGroupAction
import ZilberPink.ModularCurves.LocalBranches.Main
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.ArcEstimate

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem psi_diff {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => Psi θ (z i) (z k)) := by
  simp only [Psi, evalQuadratic, thetaC, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem phi_diffOn {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => Phi θ (z i) (z k)) (HcN n) := by
  have hD : DifferentiableOn ℂ DeltaC UpperHalfPlaneSet₅ := ZilberPinkModularCurves.J.J1_holds.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => DeltaC (z i)) (HcN n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => DeltaC (z k)) (HcN n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((psi_diff θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem inv_arc {n : ℕ} (X : Setup n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (hbr : ∀ p r, θ (br p r) = br (θ p) (θ r))
    (hθ : ∀ ξ ∈ gLie X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : Piece n) (γ γ' : Fin n → SL(2, ℤ)) (hg : Good X.α0 (arcOf γ P))
    (hg' : Good X.α0 (arcOf γ' P)) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) :
    fA θ i k (arcOf γ' P) u = fA θ i k (arcOf γ P) u := by
  have hcomp : ∀ v ∈ UpperHalfPlaneSet₅, act (γ' * γ⁻¹) (arcOf γ P v) = arcOf γ' P v := by
    intro v hv
    rw [LieBracketBasis.arc_mul (γ' * γ⁻¹) γ P hv, inv_mul_cancel_right]
  have hgood : Good X.α0 (fun v => act (γ' * γ⁻¹) (arcOf γ P v)) :=
    LieBracketBasis.good_congr X.α0 hg' (fun v hv => (hcomp v hv).symm)
  have hΓ : InGamma X.α0 (γ' * γ⁻¹) := I1d_holds n X.α0 (γ' * γ⁻¹) (arcOf γ P) hg hgood
  have h5d := I5d_of_I3d cuspArcs_holds n X i hi k hk hik θ hbr hθ (γ' * γ⁻¹) hΓ
  have h5e := I5e_holds θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => h5d p)
  have hz := ZilberPinkModularCurves.I.DenseArcs.arc_mem γ P hu
  show Phi θ (arcOf γ' P u i) (arcOf γ' P u k) = Phi θ (arcOf γ P u i) (arcOf γ P u k)
  rw [← hcomp u hu]
  exact h5e _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem period_arc {n : ℕ} (X : Setup n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (hbr : ∀ p r, θ (br p r) = br (θ p) (θ r))
    (hθ : ∀ ξ ∈ gLie X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : Piece n) (γ : Fin n → SL(2, ℤ)) (hg : Good X.α0 (arcOf γ P)) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) :
    fA θ i k (arcOf γ P) (u + 1) = fA θ i k (arcOf γ P) u := by
  have hg1 := I1e_holds n X.α0 γ P hg
  rw [← inv_arc X hi hk hik θ hbr hθ P γ _ hg hg1 hu]
  simp only [fA, ZilberPinkModularCurves.I.DenseArcs.arc_shift]

def Bad {n : ℕ} (α0 : Piece n) (𝓑 : Set (Piece n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ UpperHalfPlaneSet₅ ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Good α0 (arcOf γ' β) ∧
    ∃ u' ∈ R, α u = arcOf γ' β u'}

theorem fib_countable (c : ℂ) : {w | w ∈ UpperHalfPlaneSet₅ ∧ modularJComplex₂ w = c}.Countable := by
  by_cases h : {w | w ∈ UpperHalfPlaneSet₅ ∧ modularJComplex₂ w = c}.Nonempty
  · obtain ⟨w0, hw0, hj0⟩ := h
    have := ZilberPinkModularCurves.I.DerivationLieAlgebra.countable_SL
    refine (Set.countable_range fun g : SL(2, ℤ) => moebiusActionComplex g w0).mono ?_
    rintro w ⟨hw, hj⟩
    have hjj : modularJ (⟨w0, hw0⟩ : UpperHalfPlane) = modularJ ⟨w, hw⟩ := by
      rw [← jC_coe_eq_jF, ← jC_coe_eq_jF]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := ZilberPinkModularCurves.J.J3c_holds _ _ hjj
    refine ⟨g, ?_⟩
    show moebiusActionComplex g ((⟨w0, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [ZilberPinkModularCurves.I.mobius_eq_coe_smul, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem exists_rep {n : ℕ} (C : Curve n) (𝓑 : Set (Piece n)) (V0 : Set (Fin n → ℂ))
    (hcov : C.V ⊆ V0 ∪ ⋃ β ∈ 𝓑, modularJTuple₂ '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : Piece n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) (hW : arcOf γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ UpperHalfPlaneSet₅) ∧ modularJTuple₂ z ∈ V0}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, arcOf γ P u = arcOf γ' β u' := by
  have hz : ∀ j, arcOf γ P u j ∈ UpperHalfPlaneSet₅ := Set.mem_univ_pi.1 (ZilberPinkModularCurves.I.DenseArcs.arc_mem γ P hu)
  have hV : modularJTuple₂ (arcOf γ P u) ∈ C.V := by
    have e : modularJTuple₂ (arcOf γ P u) = modularJTuple₂ (P.β u) :=
      ZilberPinkModularCurves.P.LocalBranches.jInvariantTuple_act ZilberPinkModularCurves.J.J1_holds γ (fun j => ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : modularJTuple₂ (arcOf γ P u) ∉ V0 := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', hu'R, rfl⟩, hx⟩ := h
    have hcoord : ∀ j, ∃ g : SL(2, ℤ), arcOf γ P u j = moebiusActionComplex g (β.β u' j) := by
      intro j
      have hb := ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc β (R_subset_Hc hu'R) j
      have hjj : modularJ (⟨β.β u' j, hb⟩ : UpperHalfPlane) = modularJ ⟨arcOf γ P u j, hz j⟩ := by
        rw [← jC_coe_eq_jF, ← jC_coe_eq_jF]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := ZilberPinkModularCurves.J.J3c_holds _ _ hjj
      refine ⟨g, ?_⟩
      show arcOf γ P u j = moebiusActionComplex g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [ZilberPinkModularCurves.I.mobius_eq_coe_smul, ← hg]
    choose γ' hγ' using hcoord
    exact ⟨β, hβ, γ', u', hu'R, funext hγ'⟩

theorem bad_countable {n : ℕ} (X : Setup n) (𝓑 : Set (Piece n)) (h𝓑 : 𝓑.Finite)
    (hov : ∀ β ∈ 𝓑, Over β X.C) (V0 : Set (Fin n → ℂ)) (hV0 : V0.Finite)
    (hcov : X.C.V ⊆ V0 ∪ ⋃ β ∈ 𝓑, modularJTuple₂ '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : Piece n)
    (hP : Over P X.C) (hg : Good X.α0 (arcOf γ P)) : (Bad X.α0 𝓑 (arcOf γ P)).Countable := by
  classical
  have := ZilberPinkModularCurves.I.DerivationLieAlgebra.countable_SL
  have : Countable 𝓑 := h𝓑.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ UpperHalfPlaneSet₅) ∧ modularJTuple₂ z ∈ V0} with hWdef
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => fib_countable (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨modularJTuple₂ z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (arcOf γ P) (fun p => arcOf p.1 p.2.1)
  have hA : ∀ m, IsArc X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, hov _ p.2.2, rfl⟩
  let Ex : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    arcOf γ P u = arcOf p.1 p.2.1 v
  have hEx : ∀ u ∈ UpperHalfPlaneSet₅, arcOf γ P u ∉ W → Ex u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', hu'R, he⟩ := exists_rep X.C 𝓑 V0 hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', hu'R, he⟩
  let pick : ℂ → ι := fun u => if h : Ex u then some (Classical.choose h) else none
  have hpick_spec : ∀ u, (h : Ex u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have hpick : ∀ u ∈ UpperHalfPlaneSet₅, arcOf γ P u ∉ W → ∃ v ∈ UpperHalfPlaneSet₅, A (pick u) v = arcOf γ P u := by
    intro u hu hW'
    have h := hEx u hu hW'
    obtain ⟨v, hvR, hv⟩ := Classical.choose_spec h
    refine ⟨v, R_subset_Hc hvR, ?_⟩
    rw [hpick_spec u h]
    exact hv.symm
  have hS : X.C.S.Nonempty := X.S0_ne.mono X.S0_sub
  have hc := I1c_holds n X.C X.α0 (arcOf γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W UpperHalfPlaneSet₅ pick hW
    subset_rfl hpick
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', hgood⟩ := hcon
  have h := hEx u hu hW'
  obtain ⟨v, hvR, hv⟩ := Classical.choose_spec h
  rw [hpick_spec u h] at hgood
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, hgood,
    v, hvR, hv⟩


theorem I6_of_CuspExt (hC : CuspExt) : ZilberPinkModularCurves.I.I6 := by
  intro n X i hi k hk hik θ hbr hθ
  classical
  have hS : X.C.S.Nonempty := X.S0_ne.mono X.S0_sub
  obtain ⟨𝓑, h𝓑f, hov, V0, hV0, hcov⟩ := ZilberPinkModularCurves.P.P5_holds n X.C hS
  set G : Set (Piece n) := {β | β ∈ 𝓑 ∧ ∃ γ, Good X.α0 (arcOf γ β)} with hGdef
  have hGf : G.Finite := h𝓑f.subset fun β h => h.1
  let γs : Piece n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, Good X.α0 (arcOf γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, Good X.α0 (arcOf (γs β) β) := by
    intro β hβ
    simp only [γs, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have hgex : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ UpperHalfPlaneSet₅, g (ee u) = fA θ i k (arcOf (γs β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := arc_estimate_bounded_and_exp_decay θ i k (γs β) β
    exact hC _ K (ZilberPinkModularCurves.I.DenseArcs.arc_comp ⟨_, β, hov β hβ.1, rfl⟩ (phi_diffOn θ i k))
      (fun u hu => period_arc X hi hk hik θ hbr hθ β (γs β) (hγs β hβ) hu) hK
  choose! g hgd hge using hgex
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq hqmax using hmax
  have hHc : ¬ UpperHalfPlaneSet₅.Countable :=
    ZilberPinkModularCurves.I.DerivationLieAlgebra.not_countable_open ZilberPinkModularCurves.I.DerivationLieAlgebra.hc_isOpen ⟨Complex.I, by simp [UpperHalfPlaneSet₅]⟩
  have hgood0 : Good X.α0 (arcOf 1 X.α0) := by rw [arcOf_one]; exact good_self X.α0
  have hGne : G.Nonempty := by
    have hc := bad_countable X 𝓑 h𝓑f hov V0 hV0 hcov 1 X.α0 X.hover hgood0
    have hns : ¬ UpperHalfPlaneSet₅ ⊆ Bad X.α0 𝓑 (arcOf 1 X.α0) := fun h => hHc (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, hub⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Good X.α0 (arcOf γ' β) ∧
        ∃ u' ∈ R, arcOf 1 X.α0 u = arcOf γ' β u' := by
      by_contra hcon
      exact hub ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨β1, hβ1, hβ1max⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf hGne
  set M : ℝ := ‖g β1 (q β1)‖ with hM
  have hboundR : ∀ β ∈ G, ∀ u' ∈ R, ‖fA θ i k (arcOf (γs β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← hge β hβ u' (R_subset_Hc hu')]
    have hq' : ee u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_expTwoPiI₄, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (hqmax β hβ hq').trans (hβ1max β hβ)
  have hboundArc : ∀ (γ : Fin n → SL(2, ℤ)) (P : Piece n), ∀ u ∈ UpperHalfPlaneSet₅,
      u ∉ Bad X.α0 𝓑 (arcOf γ P) → ‖fA θ i k (arcOf γ P) u‖ ≤ M := by
    intro γ P u hu hub
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Good X.α0 (arcOf γ' β) ∧
        ∃ u' ∈ R, arcOf γ P u = arcOf γ' β u' := by
      by_contra hcon
      exact hub ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', hu'R, he⟩ := this
    have hβG : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : fA θ i k (arcOf γ P) u = fA θ i k (arcOf γ' β) u' := by
      simp only [fA, he]
    rw [e1, inv_arc X hi hk hik θ hbr hθ β (γs β) γ' (hγs β hβG) hg' (R_subset_Hc hu'R)]
    exact hboundR β hβG u' hu'R
  have hbad := bad_countable X 𝓑 h𝓑f hov V0 hV0 hcov (γs β1) β1 (hov β1 hβ1.1) (hγs β1 hβ1)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g β1 q0‖ ≤ M := by
    intro q0 hq0
    by_contra hlt
    push Not at hlt
    have hBq : ({0} ∪ ee '' Bad X.α0 𝓑 (arcOf (γs β1) β1) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (hbad.image ee)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g β1) ⁻¹' Set.Ioi M) :=
      (hgd β1 hβ1).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨q2, ⟨hq2b, hq2M⟩, hq2n⟩ :=
      (hBq.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, hq0, hlt⟩
    have hq20 : q2 ≠ 0 := fun h => hq2n (Or.inl h)
    set u2 := Function.Periodic.invQParam 1 q2 with hyp499
    have he : ee u2 = q2 := by
      rw [ee_eq_qParam_one]
      exact Function.Periodic.qParam_right_inv one_ne_zero hq20
    have hu2 : u2 ∈ UpperHalfPlaneSet₅ := by
      show 0 < u2.im
      rw [hyp499, Function.Periodic.im_invQParam]
      have h1 : ‖q2‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq2b
      have h2 : 0 < ‖q2‖ := norm_pos_iff.2 hq20
      have h3 : Real.log ‖q2‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have hu2B : u2 ∉ Bad X.α0 𝓑 (arcOf (γs β1) β1) := fun h => hq2n (Or.inr ⟨u2, h, he⟩)
    have hb := hboundArc (γs β1) β1 u2 hu2 hu2B
    rw [← hge β1 hβ1 u2 hu2, he] at hb
    exact absurd hq2M (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd β1 hβ1) (closedBall_subset_ball hr1 (hq β1 hβ1)) (fun q hq => hball q hq)
  set κ : ℂ := g β1 (q β1) with hκ
  have hfκ : ∀ u ∈ UpperHalfPlaneSet₅, fA θ i k (arcOf (γs β1) β1) u = κ := by
    intro u hu
    rw [← hge β1 hβ1 u hu]
    exact hconst (ZilberPinkModularCurves.P.LocalBranches.expTwoPiI_mem_ball₂ hu)
  let F : (Fin n → ℂ) → ℂ := fun z => Phi θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (HcN n) := (phi_diffOn θ i k).sub_const κ
  have h0 : ∀ u ∈ UpperHalfPlaneSet₅, F (X.α0.β u) = 0 := by
    refine ((hγs β1 hβ1) F hF).1 fun u hu => ?_
    show fA θ i k (arcOf (γs β1) β1) u - κ = 0
    rw [hfκ u hu, sub_self]
  obtain ⟨⟨γ1, P1, -, hg1, e1, he1, hx1⟩, -⟩ := cuspArcs_holds n X i hi
  have h1 : ∀ u ∈ UpperHalfPlaneSet₅, fA θ i k (arcOf γ1 P1) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have hei : 1 ≤ P1.e i := by
    have h := congrFun hx1 0
    simp only [xiArc, sq, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have h0' : P1.e i = 0 := by omega
    rw [h0'] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := arc_estimate_bounded_and_exp_decay θ i k γ1 P1
  have hκ0 : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ UpperHalfPlaneSet₅ := by simp [UpperHalfPlaneSet₅, hy]
      have := hK hei _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, hκ0, sub_zero] at this
  exact this

end

end ZilberPinkModularCurves.I.ArcEstimate
