module
public import AbcConjecture.Foundations.WittJets.ExactJets.TileCurves
public import AbcConjecture.Foundations.WittJets.ExactJets.Level
import AbcConjecture.Foundations.WittJets.ExactJets.BaseCurves.NormBound
import AbcConjecture.Foundations.WittJets.ExactJets.BaseCurves.TileCurves
import AbcConjecture.Foundations.Preliminaries.ConeSums.Regrouping

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime]

theorem ExactModuleModularLaw.nrm_curve_le {M : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {ζ : Sm p m → M.F} (h : ExactModuleModularLaw m κ ζ) (g : FinitaryGLZModPow p m) :
    nrm (hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    nrm (hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (slopeSubmodule g 0)) (ζ (.span _ {JetTheory.fr g 0 + JetTheory.fr g 1})) (ζ (.span _ {JetTheory.fr g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, nrm (ζ (.span _ {JetTheory.fr g 0, JetTheory.fr g 1}) ⊞₂ ζ (slopeSubmodule g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨BaseCurves.nrm_curve_one g h, BaseCurves.nrm_curve_zero g h, BaseCurves.nrm_plane_box g h⟩

variable {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ WindowInterval p)
include hU hI

theorem Sys.le_inner_tile_curve {X Y : NameSampleSpace → ZMod (p ^ (m + 1))} (hE : Unif (pair X Y)) (s : ZMod p) :
    let x := S.G (gam U) (m + 1) (m + 1)
    let y := S.G (gam U) (m + 1) m
    let h := hC p (nodes3 p) (tileLabelsMiddleSum x y X Y)
    let h' := hC p (nodes3 p) (tileLabelsFirstSum x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = Hadamard.mid h h' →
      (8 * m + 5) * profileInnerProduct p (gam U) (gam U) ≤ ip (HarderNarasimhan.CurveFiltration.fib ξ (rat p s)) (fibV x y X Y s) := by
  intro x y h h' ξ hξ
  refine BaseCurves.pip_gam_mul_le_inner_of_passes_tile_tests hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := BaseCurves.norm_sq_le_inner_of_profile_le S hE ((profile_oneA (sub.trans hI)).smul _) (profile_gam hU.measurableSet hI)
    (BaseCurves.tile_le_gam sub)
  rw [← (BaseCurves.tile_sys hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, BaseCurves.le_inner_mid first second]

omit hU hI in
private theorem Sys.zetaModule_span_unimodular {γ : ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : AA p m} (ha : IsUnimodularVector a) :
    S.zM γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (fm ι a) := by
  rw [← line_top, S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _), S.frameZeta_lineModule hγ ha le_rfl]

omit hU hI in
private theorem Sys.zetaModule_diagonal_two {γ : ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.zM γ lam ι (diag g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (fm ι (JetTheory.fr g 0)) ⊞₂ S.G γ (m + 1) j (fm ι (JetTheory.fr g 1)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_diag _ _), S.zF_diag_eq_zD hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), Sys.zD, finsetBoxSum_fin_two]
  rfl

omit hU hI in
private theorem Sys.zetaModule_phi_eq {γ : ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p m)
    (s : ZMod (p ^ (m + 1))) :
    S.zM γ lam ι (slopeSubmodule g s) = S.G γ (m + 1) (m + 1) (fun ω => fm ι (JetTheory.fr g 0) ω + s * fm ι (JetTheory.fr g 1) ω) ⊞₂
      S.G γ (m + 1) m (fm ι (JetTheory.fr g 1)) ∧
    S.zM γ lam ι (.span _ {JetTheory.fr g 0 + s • JetTheory.fr g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => fm ι (JetTheory.fr g 0) ω + s * fm ι (JetTheory.fr g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := exists_slopeSubmodule_eq_diag g s
  have form : fm ι (JetTheory.fr g 0 + s • JetTheory.fr g 1) = fun ω => fm ι (JetTheory.fr g 0) ω + s * fm ι (JetTheory.fr g 1) ω := by
    rw [fm, form_add, form_smul]
  exact ⟨by rw [diag, S.zetaModule_diagonal_two hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.zetaModule_span_unimodular hγ lam ι ⟨g', e₀⟩, form]⟩

theorem Sys.base {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : Ok p (gam U) lam) (g : FinitaryGLZModPow p m) :
    let ζ := S.zM (m := m) (gam U) lam ι
    hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1}))) =
      hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (slopeSubmodule g 0)) (ζ (.span _ {JetTheory.fr g 0 + JetTheory.fr g 1})) (ζ (.span _ {JetTheory.fr g 1}))) ∧
    ∀ s : ZMod p,
      hInf p (nodes3 p) (labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1}))) (rat p s) =
        ζ (.span _ {JetTheory.fr g 0, JetTheory.fr g 1}) ⊞₂ ζ (slopeSubmodule g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.zCore (m := m) (ι := ι) ok).nrm_curve_le g
  have hE : Unif (pair (fm ι (JetTheory.fr g 0)) (fm ι (JetTheory.fr g 1))) :=
    (unif_frame g 2).comp (balanced_equiv (finTwoArrowEquiv _))
  have test := S.le_inner_tile_curve hU hI hE
  have one := S.zetaModule_phi_eq ok.pf lam ι g 1
  have zero := (S.zetaModule_phi_eq ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1})) =
      BaseCurves.zA S (gam U) (fm ι (JetTheory.fr g 0)) (fm ι (JetTheory.fr g 1)) := by
    simp only [ζ, S.zetaModule_span_unimodular ok.pf lam ι (isUnimodularVector_frameVector g _), one.1, BaseCurves.zA, tileLabelsMiddleSum]
  have eB : labelsAtZeroOneInfty (ζ (slopeSubmodule g 0)) (ζ (.span _ {JetTheory.fr g 0 + JetTheory.fr g 1})) (ζ (.span _ {JetTheory.fr g 1})) =
      BaseCurves.zB S (gam U) (fm ι (JetTheory.fr g 0)) (fm ι (JetTheory.fr g 1)) := by
    simp only [ζ, S.zetaModule_span_unimodular ok.pf lam ι (isUnimodularVector_frameVector g _), one.2, zero, BaseCurves.zB, tileLabelsFirstSum]
  have eV : ∀ s : ZMod p, ζ (.span _ {JetTheory.fr g 0, JetTheory.fr g 1}) ⊞₂ ζ (slopeSubmodule g s.val) =
      BaseCurves.vF S (gam U) (fm ι (JetTheory.fr g 0)) (fm ι (JetTheory.fr g 1)) s := fun s => by
    simp only [ζ, span_pair_eq, S.zetaModule_diagonal_two ok.pf lam ι g le_rfl, (S.zetaModule_phi_eq ok.pf lam ι g _).1, BaseCurves.vF, fibV]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : StrongCurve₂ p W.M} (s : ZMod p), nrm ξ ^ 2 ≤ (8 * m + 5) * profileInnerProduct p (gam U) (gam U) →
      (8 * m + 5) * profileInnerProduct p (gam U) (gam U) ≤
        ip (ξ.fib (rat p s)) (BaseCurves.vF S (gam U) (fm ι (JetTheory.fr g 0)) (fm ι (JetTheory.fr g 1)) s) →
      ξ.fib (rat p s) = BaseCurves.vF S (gam U) (fm ι (JetTheory.fr g 0)) (fm ι (JetTheory.fr g 1)) s := fun s short le =>
    BaseCurves.eq_of_norm_sq_le_inner₂ (by rwa [HarderNarasimhan.CurveFiltration.nrm_fib, BaseCurves.norm_sq_baseFiber S hE ok.pf]) (by rwa [BaseCurves.norm_sq_baseFiber S hE ok.pf])
  refine ⟨BaseCurves.eq_of_mid first second ?_, fun s => ?_⟩
  · rw [← HarderNarasimhan.CurveFiltration.nrm_fib _ (rat p (0 : ZMod p)),
      fib 0 (BaseCurves.nrm_mid_sq_le first second) (test 0 _ (.inr (.inr rfl))), BaseCurves.norm_sq_baseFiber S hE ok.pf]
  · rw [eV, ← hC_fib, fib s first (test s _ (.inl rfl))]

end AbcFoundations.WittJets
