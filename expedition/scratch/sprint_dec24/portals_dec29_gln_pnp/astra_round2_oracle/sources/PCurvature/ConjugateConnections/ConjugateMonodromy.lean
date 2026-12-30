import PCurvature.Basic.BaseChange
import PCurvature.Basic.GalochkinCondition
import PCurvature.Basic.Tame
import PCurvature.CircleEstimates.Main
import PCurvature.ConjugateConnections.Descent.Main
import PCurvature.ConjugateConnections.Frames.Main
import PCurvature.ConjugateConnections.GeometricSpaces.Main
import PCurvature.ConjugateConnections.HorizontalMaps.Main
import PCurvature.ConjugateConnections.RationalMaps.Main
import PCurvature.ConjugateConnections.Relations.Main
import PCurvature.ConjugateConnections.ParallelTransport
import PCurvature.RiemannHilbert.Main
import Mathlib.FieldTheory.IsAlgClosed.Classification

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries
open NumberField
open scoped Kronecker

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {S : Sys ℂ ι} {e : F →+* ℂ} {q : ℂ[X]}

theorem exists_extend (e : F →+* ℂ) (τ : F ≃ₐ[ℚ] F) : ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (e x) = e (τ x) := by
  let _ := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let φ := (hs.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ.toRingEquiv)).trans hs.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ, fun x => (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ φ (algebraMap F _ x)).trans ?_⟩
  simp [φ]
  rfl

theorem rigid_fund (hT : S.Tame) (hI : S.Irred) : Rigid fun i : ι × ι => S.fund i.1 i.2 := by
  obtain ⟨w, C, main⟩ := hT.three_circles hI
  refine ⟨w, C, fun N hN h r hr deg close i k => (main N hN (.of fun i j => h (i, j)) r (fun _ _ => deg _)
    (fun n hn => by simpa [Fintype.sum_prod_type] using close n hn) i.1 i.2 k).trans ?_⟩
  rw [mul_comm (C : ℝ), exp_nat_mul]
  gcongr
  linarith [add_one_le_exp (C : ℝ)]

theorem Approximable.exists_isG (h : Approximable e q fun i : ι × ι => S.fund i.1 i.2) (hq : q.eval 0 ≠ 0) (hT : S.Tame) (hI : S.Irred) :
    ∃ (T : Sys ℂ ι) (G d : _), T.IsG ∧ Sys.Gauge S T G d := by
  let V : Sys ℂ (ι × ι) := ⟨S.q, S.A ⊗ₖ 1, S.unit⟩
  have tame : V.Tame := by
    have : Sys.Tame (⟨1, 0, by simp⟩ : Sys ℂ ι) := by
      refine ⟨by simp, fun s => ?_, ?_⟩ <;> refine ⟨1, 0, by simp, Matrix.ext fun i j => ?_⟩ <;> by_cases e : i = j <;> simp [e]
    simpa [Sys.tensor] using hT.tensor this
  obtain ⟨C, -, hC⟩ := S.exists_norm_fund_le
  obtain ⟨q', A, hG, near⟩ := (h.framed hq (rigid_fund hT hI) ⟨C, fun i n => hC n _ _⟩).exists_system hq (rigid_fund hT hI) V fun i => by
    simpa [V, Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply, apply_ite (fun a : ℂ[X] => (a : ℂ⟦X⟧))] using congrFun₂ S.solves_fund i.1 i.2
  exact ((near.isomonodromic S.q_ne_zero hG.1).equivalent tame hG).exists_isG (S := S) hI hG

theorem exists_common {Λ : Type} [Fintype Λ] {S : Λ → Sys ℂ ι} {c : Λ → _} (h : ∀ l, ∃ q, Has (S l) q (c l)) : ∃ q, ∀ l, Has (S l) q (c l) := by
  choose q h using h
  exact ⟨∏ l, q l, fun l => (h l).mono (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
    (by rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => (h l).1)⟩

theorem exists_conjugate [IsGalois ℚ F] (K : Hull.TheoremK) (he : ¬ComplexEmbedding.IsReal e) {T : Sys F ι} {c} (h : Has (T.map e) q (conj e 1 c))
    (hG : T.IsG) (hI : (T.map e).Irred) (hT : (T.map e).Tame) (ρ) :
    ∃ S : Sys ℂ ι, (ρ = 1 → S = T.map e) ∧ S.IsG ∧ S.Irred ∧ S.Tame ∧ ∃ q, Has S q (conj e ρ c) := by
  have all (τ) : ∃ S : Sys ℂ ι, (τ = 1 → S = T.map e) ∧ S.Irred ∧ S.Tame ∧ ∃ q, Has S q (conj e τ c) := by
    obtain rfl | ne := eq_or_ne τ 1
    · exact ⟨_, fun _ => rfl, hI, hT, q, h⟩
    obtain ⟨σ, hσ⟩ := exists_extend e τ
    obtain ⟨S, tame, irred, P, hP⟩ := hT.exists_conjugate hI σ
    obtain ⟨q', h⟩ := h.map (σ : ℂ →+* ℂ) hP
    exact ⟨S, (ne · |>.elim), irred, tame, q', by convert h using 1; ext; simp [conj, hσ]⟩
  by_cases ne : ρ = 1
  · exact ⟨_, fun _ => rfl, (Sys.isG_map e).2 hG, hI, hT, q, ne ▸ h⟩
  choose S one irred tame has using all
  obtain ⟨q, has⟩ := exists_common has
  obtain ⟨V, G, d, isG, g⟩ := (approximable K he has (one 1 rfl) hG (rigid_fund (tame 1) (irred 1)) ρ).exists_isG (has 1).1 (tame ρ) (irred ρ)
  exact ⟨V, (ne · |>.elim), isG, g.irred (irred ρ), g.tame (tame ρ) (IsAlgClosed.splits _), (has ρ).gauge g⟩

end PCurvatureTheory.Conjugate
