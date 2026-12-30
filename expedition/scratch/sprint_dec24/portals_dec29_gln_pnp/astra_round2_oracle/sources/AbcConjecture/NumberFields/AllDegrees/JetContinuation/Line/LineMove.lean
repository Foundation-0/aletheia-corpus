import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace LineMove

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem moveVec_smul (g : FinitaryGLZModPow p m) (c : Witt p) (v : WittVec p) : moveVec g (c • v) = c • moveVec g v := by
  unfold moveVec
  rw [Finsupp.sum_smul_index (h := fun l x => x • liftVec (g.1 (eA l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem move_line_basis_zero (g : FinitaryGLZModPow p m) (hg : g.1 (eA 0) = eA 0) (k : ℕ) : mv g (ln (eA 0) k) = ln (eA 0) k := by
  rw [map_line₂, hg]

theorem move_span_basis_zero (g : FinitaryGLZModPow p m) (hg : g.1 (eA 0) = eA 0) : mv g (sp (eA 0 : AA p m)) = sp (eA 0) := by
  rw [sp, mv_span, Set.image_singleton, hg]

theorem livesOff_move {g : FinitaryGLZModPow p m} (hg : g.1 (eA 0) = eA 0) (hh : mv g (hyp 1 0) = hyp 1 0) {N : Sm p m}
    (h : LivesOffFrameVector 1 0 N) : LivesOffFrameVector 1 0 (mv g N) := by
  have moved := h.mv g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mv_hyp, hh]
  unfold LivesOffFrameVector at moved ⊢
  rw [hyp_eq] at moved
  simp only [JetTheory.fr, mul_one, hg] at moved
  exact moved

variable {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

theorem filtrationMap_move_smul (g : FinitaryGLZModPow p m) {M : FiniteLengthSystem.{0} (Kb p)} {Φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (x : Ω.F) :
    homFiltration h (X.a g • x) = homFiltration ((X.act.keepsLg g).comp h) x :=
  Fil.ext (funext fun _ => rfl)

theorem over_a {g : FinitaryGLZModPow p m} (hg : g.1 (eA 0) = eA 0) (hh : mv g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | LivesOffFrameVector 1 0 N} y) : X.Over {N | LivesOffFrameVector 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [filtrationMap_move_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← filtrationMap_move_smul, X.a_zeta g (LivesOffFrameVector.adms hN)]
  exact hn _ (livesOff_move hg hh hN)

end LineMove

open LineMove in
theorem lineMove : LineMove := by
  intro p _ m Ω κ X O g v j y hv hg hh hy
  obtain ⟨lives, law⟩ := hy
  refine ⟨over_a hg hh lives, ?_⟩
  have off : ((p : Witt p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, hv, _root_.smul_zero]
  have zl := X.a_zeta g (.inl (fg_line (eA 0) (m + 1 - j)))
  have zs := X.a_zeta g (.inl (Submodule.fg_span_singleton (eA 0 : AA p m)))
  rw [move_line_basis_zero g hg] at zl
  rw [move_span_basis_zero g hg] at zs
  rw [← moveVec_smul, ← O.move g _ off hg hh, ← zl, ← zs, ← ValuePreservingAut.smul_box, ← ValuePreservingAut.smul_box, ← ValuePreservingAut.smul_box, law]

end AbcNumberFields.DegreeFree.Continued.Line
