import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

theorem levelSet_contains_holomorphic_section : K4e := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨w0, hw0⟩ : ∃ w0 : d → ℂ, MvPolynomial.eval w0 h ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS.ne (MvPolynomial.funext fun x => by simp [hall x])
  obtain ⟨r, hr, 𝓑, hfin, hsec, hcover⟩ := hS.loc w0 hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hopen w0 hw0
  set B : Set (d → ℂ) := ball w0 (min r ε)
  have hBr : B ⊆ ball w0 r := ball_subset_ball (min_le_left _ _)
  have hBh : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    hεsub (ball_subset_ball (min_le_right _ _) hw)
  have hBo : IsOpen B := isOpen_ball
  have hBne : B.Nonempty := ⟨w0, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (hsec σ hσ).2 w (hBr hw)
    obtain ⟨hpan, hpHS⟩ := X.an _ hp
    have hσc : ContinuousAt σ w := ((hsec σ hσ).1 w (hBr hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp hσc
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) hpan.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ HS g' := by
      filter_upwards [hBo.mem_nhds hw] with y hy
      exact (X.an _ ((hsec σ hσ).2 y (hBr hy))).2
    exact (hφ _ hpHS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → Fib g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have hAcov : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (hBh w hw)
    obtain ⟨γ, hγ, σ, hσ, hqeq⟩ := hcover (w, q) hq (hBr hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (hsec σ hσ).2 w (hBr hw)
    have hequi : X.pr (actV γ (σ w).1) = actV (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.equi ⟨γ, hγ⟩ (w, σ w) hp
    have hq1 : q.1 = actV γ (σ w).1 := by
      change q = actF γ (σ w) at hqeq
      rw [hqeq]
      rfl
    rw [hq1, hequi, hinv _ _ (X.an _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact hBo.isClosed_compl
    · exact isClosed_closure
  have hFU : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, hwA⟩ := hAcov w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure hwA⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc hFU).inter_open_nonempty B hBo hBne
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (hsec σ hσ).1 x (hBr hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter hBo).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(hsec σ hσ).2 w (hBr hw.2), ?_⟩
    have hcl := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have himg : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono himg hcl

end SiegelZilberPink.AxSchanuelOnArc
