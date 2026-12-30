import PCurvature.ConjugateConnections.LucasCongruence
import PCurvature.ConjugateConnections.GeometricSpaces.Main
import PCurvature.Hull.Use.Main
import PCurvature.Basic.BaseChange

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries
open NumberField

variable {F F' ι : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field F'] [NumberField F'] [Fintype ι] [DecidableEq ι]

theorem exists_restrict (j : F →+* F') (τ : F' ≃ₐ[ℚ] F') : ∃ σ : F ≃ₐ[ℚ] F, ∀ x, j (σ x) = τ (j x) :=
  let _ := j.toAlgebra
  ⟨τ.restrictNormal F, τ.restrictNormal_commutes F⟩

theorem conjugates_of_has [Nonempty ι] (K : Hull.TheoremK) {e : F →+* ℂ} (he : ¬ComplexEmbedding.IsReal e) {S : (F ≃ₐ[ℚ] F) → Sys F ι} {q c}
    (h : ∀ τ, Has ((S τ).map e) q (conj e τ c)) (hG : ∀ τ, (S τ).IsG) (hI : ∀ τ, (S τ).Irred) (hT : ∀ τ, (S τ).Tame) (hq : ∀ τ, (S τ).q = (S 1).q)
    (roots : ∀ z, IsAlgebraic ℚ z → q.eval z = 0 → ((S 1).q.map e).eval z = 0) : Conjugates S := by
  refine ⟨hG, hI, hT, hq, fun w hw => ?_, fun F' _ _ _ j α Q hQ fix hα σ τ => ?_⟩
  · have top := Nat.hyperfilter_le_atTop
    choose d pos main using fun σ => (geometric_solutions h hG w).lucas K he top σ (ε := 1 / (2 * Fintype.card (ι × ι))) (by positivity)
    obtain ⟨σ₀, min⟩ := Finite.exists_min d
    refine ⟨d σ₀, pos _, (eventually_all.2 main).mono fun p main hp 𝔭 h𝔭 mem φ hφ σ => Frequently.filter_mono (Eventually.frequently ?_) top⟩
    filter_upwards [main σ hp 𝔭 h𝔭 mem φ hφ 1 one_pos, top (eventually_gt_atTop 0)] with n main (hn : 0 < n)
    rw [one_mul, Nat.floor_natCast] at main
    have : 0 < (p : ℝ) := Nat.cast_pos.2 hp.pos
    obtain ⟨P, H, u, v, h1, h2, h3, h4⟩ := Lucas.exists_congruence _ h𝔭.ne_top main.2 (Lucas.lucas_le hp.ne_zero φ _ n w)
      (by rw [Nat.cast_mul]; field_simp; linarith) (Nat.le_mul_of_pos_left _ hw)
    exact ⟨P, H, u, v, h1, h2, h3, fun i j k => ⟨(h4 i j k).1, (h4 i j k).2.1, Ideal.pow_le_pow_right (by gcongr; exact min σ) (h4 i j k).2.2⟩⟩
  choose r hr using exists_restrict j
  obtain ⟨e', he'⟩ : ∃ e' : F' →+* ℂ, e'.comp j = e :=
    let _ := j.toAlgebra
    ⟨ComplexEmbedding.lift F' e, ComplexEmbedding.lift_comp_algebraMap F' e⟩
  subst he'
  refine ⟨r τ * σ, fun x => hr _ _, fun w κ Λ _ _ f 𝔞 h𝔞 b ε hε => ?_⟩
  have has (τ) : Has (((S (r τ * σ)).map j).map e') q (conj e' τ fun a z => (c a z).map fun x => j (σ x)) := by
    convert h (r τ * σ) using 1
    · simp [Sys.map, Polynomial.map_map, Function.comp_def]
    ext
    simp [conj, hr]
  have := (geometric_pairs has (fun τ => (Sys.isG_map j).2 (hG _)) hQ fix (fun h0 => hα (e'.injective (by
    simpa [← Polynomial.map_map] using roots _ ((Algebra.IsAlgebraic.isAlgebraic α).algHom e'.toRatAlgHom) h0))) κ w).length_le
      K (fun real => he (real.comp j)) τ 1 f h𝔞 b hε
  have one : r 1 = 1 := AlgEquiv.ext fun x => j.injective (hr 1 x)
  simpa only [mul_one, one, one_mul] using this

end PCurvatureTheory.Conjugate
