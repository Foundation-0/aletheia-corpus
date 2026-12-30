import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma continuous_evP {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => evP P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => evP P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold evP
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma continuousAt_coordinate {g : ℕ} {m e : Type} [Fintype m] [Fintype e] (U : Unif g m)
    {q : Fib g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : Fib g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.an _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma exists_local_section {g : ℕ} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : C1a) (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ e)) (w0 : d → ℂ)
    (hw0 : MvPolynomial.eval w0 Q.h ≠ 0) (q : Fib g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 w0, ∃ O : Set (Fib g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → Fib g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, Sol U Q w q' → q' = σ w := by
  by_cases hs : Sol U Q w0 q
  · obtain ⟨σ, hσ, hσ0, hloc⟩ := hA g m d e U Q w0 q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hpb
    have hΩ : ∀ᶠ w in 𝓝 w0, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) w0 := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [hσ0]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and hΩ),
      O, hOo, hqO, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' hsol => hp hw.1 (hO q' hq') hsol⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, evP (Q.P j) w0 (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have hco : ContinuousAt (fun p : (d → ℂ) × Fib g e => Sum.elim (U.x p.2.1) p.2.2 j) (w0, q) :=
      ContinuousAt.comp (g := fun q' : Fib g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (continuousAt_coordinate U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × Fib g e => evP (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (w0, q) :=
      (continuous_evP (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × Fib g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk hco)
    have hne := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hne
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hne
    obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, hqO, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' hsol => (hp hw (hO q' hq') (hsol.2.2 j)).elim⟩⟩

theorem finite_local_sheets_implication : C1c_of := by
  intro hA hB g m d e _ _ _ U Q w0 hw0
  obtain ⟨K, hK, hKΩ, hev⟩ := hB g m d e U Q w0 hw0
  choose N hN O hO hqO σ hσ hσΩ using
    fun q : K => exists_local_section hA U Q w0 hw0 q.1 (hKΩ q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, hqO ⟨q, hq⟩⟩)
  have hall : ∀ᶠ w in 𝓝 w0, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, Sol U Q w q → ∃ γ ∈ U.Γ, actF γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (hev.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball w0 r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => hσΩ i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, hγK⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, hiO⟩ := Set.mem_iUnion₂.1 (ht hγK)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, hiO⟩

end SiegelZilberPink.AxSchanuelOnArc
