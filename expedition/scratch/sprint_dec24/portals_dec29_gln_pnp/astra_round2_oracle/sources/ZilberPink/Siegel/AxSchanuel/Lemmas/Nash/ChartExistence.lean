import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

theorem chart_existence_implication : N6b_of := by
  intro hU1 hC0i g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.arc.ne
  have hvW : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : SymmetricCoordinateSpace g → UpperTriangleIndex g → ℂ := fun y p => U.x y (C.f p)
  have hφan : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.an (α u1) (C.sub hvW)) (C.f p)
  obtain ⟨ψ, hψan, hleft, hright⟩ := hC0i (UpperTriangleIndex g) φ (α u1) hφan (C.chart (α u1) hvW)
  have hψv : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.arc.maps hu1
  let ξ' : (d1 ⊕ d2 → ℂ) → UpperTriangleIndex g → ℂ := fun w p => R.ξ w (C.f p)
  have hξ'an : ∀ w ∈ R.D, AnalyticAt ℂ ξ' w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.anξ w hw) (C.f p)
  have hξ'α : ∀ u ∈ R.Δ, ξ' (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [ξ', φ, (R.val u hu).2.1]
  have hdet_an : AnalyticOnNhd ℂ (fun w => (R.gm w).det) R.D :=
    ((hU1 ℂ _ R.D).2.2 _ R.gm R.matrixAnalytic₂).1
  have hdet1 : (R.gm (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, Conn.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ hvW).1)) (C.ne _ hvW).2
  let s : (d1 ⊕ d2 → ℂ) → SymmetricCoordinateSpace g := fun w => ψ (ξ' w)
  have hev : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.gm w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto ξ' (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (hξ'an _ hw1).continuousAt.tendsto
      rwa [hξ'α u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      hψan.eventually_analyticAt.and
        (Filter.Eventually.and (hψan.continuousAt.preimage_mem_nhds
          (by rw [hψv]; exact C.isOpen.mem_nhds hvW)) hright)
    filter_upwards [R.arc.openD.mem_nhds hw1, hT.eventually hz,
      (hdet_an _ hw1).continuousAt.eventually_ne hdet1] with w hwD hzw hd
    exact ⟨hwD, hzw.1.comp (hξ'an w hwD), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hDsub : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, hVsub, hVo, hvV⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.arc.an.continuousOn.isOpen_inter_preimage R.arc.isOpen isOpen_ball
  have hΔ' : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.anα.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have hΔsub : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    gm := R.gm
    arc :=
      { openD := isOpen_ball
        conv := convex_ball _ _
        isOpen := hΔ'
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, hvV⟩
        an := R.arc.an.mono hΔsub
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.arc.ind u (hΔsub hu) }
    sub := hΔsub.trans R.sub
    existsDerivNeZero := fun u hu => R.existsDerivNeZero u (hΔsub hu)
    anσ := R.anσ.mono hDsub
    anξ := R.anξ.mono hDsub
    matrixAnalytic₂ := fun i j => (R.matrixAnalytic₂ i j).mono hDsub
    nashσ := fun p => by
      obtain ⟨P, hP0, hPD⟩ := R.nashσ p
      exact ⟨P, hP0, fun w hw => hPD w (hDsub hw)⟩
    eqs := fun w hw => R.eqs w (hDsub hw)
    val := fun u hu => R.val u (hΔsub hu)
    s := s
    ans := fun w hw => (hball w hw).2.1
    memAndDetNeZero := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    vals := fun u hu => by
      show ψ (ξ' (a u)) = α u
      rw [hξ'α u (hΔsub hu)]
      exact hVsub hu.2 }⟩

end SiegelZilberPink.AxSchanuelOnArc
