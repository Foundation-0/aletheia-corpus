import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma eq_of_algOn_isEmpty {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : AlgOn D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, hev⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v hv
    have := hev v hv
    rw [evP, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem independent_coordinates_implication : N5_of := by
  intro n1 n2a n2b n3a g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, hαr⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have hαD : AnalyticOnNhd ℂ α D := hαr.mono (ball_subset_ball (min_le_left _ _))
  have hWD : Set.MapsTo α D C.W := fun u hu => hεW (ball_subset_ball (min_le_right _ _) hu)
  have hDo : IsOpen D := isOpen_ball
  have hDpc : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have h0D : (0 : ℂ) ∈ D := mem_ball_self hρ
  have hDne : D.Nonempty := ⟨0, h0D⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.an.mono C.sub)) j
  have hαp : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 hαD p
  have hxα : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp hαD hWD
  let F : ℂ → UpperTriangleIndex g ⊕ UpperTriangleIndex g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact hαp p
    · exact hxα (C.f p)
  let Gf : ℂ → NN g × NN g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => Gf u e) D := by
    intro e u hu
    have hW := hWD hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.anμ _ hW).comp (hαD u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.Gt (α u) e.1 e.2) u :=
      (C.anG e.1 e.2 _ (C.sub hW)).comp (hαD u hu)
    have hfun : (fun u => Gf u e) = fun u => (C.μ (α u))⁻¹ * C.Gt (α u) e.1 e.2 := by
      funext u
      simp [Gf, Conn.G]
    rw [hfun]
    exact hμ.mul hG
  obtain ⟨s, hsind, hsalg⟩ := (n3a ℂ (UpperTriangleIndex g ⊕ UpperTriangleIndex g) D F).1 hDne
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have hne : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [hDo.mem_nhds h0D] with u hu
      funext p
      exact eq_of_algOn_isEmpty hDpc (hαp p).continuousOn (hsalg (.inl p)) hu h0D
    · exact h.to_subtype
  obtain ⟨t, htind, htalg⟩ := (n3a ℂ (NN g × NN g) D Gf).2 s (fun u (i : s) => F u i.1) hsind
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => Gf u i.1),
    ⟨hρ, hαD, hWD, ?_, htind, hne, fun p => hsalg (.inl p), ?_, fun i j => htalg (i, j)⟩,
    (n1 s).2 D _ hDpc hFs hsind 0 h0D⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, hR0⟩, hR⟩ :=
      n2a (UpperTriangleIndex g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.chart (hxW j).continuousOn (C.coordinatesAlgebraic j)
        (Set.image_subset_iff.2 hWD) (hDne.image α)
    exact n2b ℂ s (UpperTriangleIndex g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R hDo hDpc (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), hsalg (.inr k)⟩) ⟨u0, hu0, hR0⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end SiegelZilberPink.AxSchanuelOnArc
