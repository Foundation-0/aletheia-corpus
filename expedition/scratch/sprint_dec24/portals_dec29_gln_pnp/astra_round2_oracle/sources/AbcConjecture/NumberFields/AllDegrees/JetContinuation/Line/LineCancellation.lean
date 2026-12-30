import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace LineCancel

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

theorem homogeneous_of_livesOff {N : Sm p m} (h : LivesOffFrameVector 1 0 N) : Homog (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SplitModules.homog_single (N' := ⊥) le bot_le 1
  · have line : sp (eA 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ sp (eA 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (SplitModules.isCompl_name (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SplitModules.homog_single inf_le_left le_rfl 1

theorem keeps_of_over {x : Ω.F} (hx : X.Over {N | LivesOffFrameVector 1 0 N} x) : (X.nl 0).Keeps x := by
  have keeps := hx Ω (PP.Hom.id Ω.toPP) (FiniteLengthSystem.PreservesLength.id Ω) (X.nl 0) fun N hN =>
    X.weightedLevel_keeps_zeta_of_homog hN.adms (homogeneous_of_livesOff hN)
  have same : homFiltration (FiniteLengthSystem.PreservesLength.id Ω) x = x := Fil.ext rfl
  rwa [same] at keeps

theorem keeps_line (k : ℕ) : (X.nl 0).Keeps (X.ζ (ln (eA 0) k)) := by
  have homog := SplitModules.homog_single (p := p) (m := m) (N := ⊥) bot_le (SplitModules.ln_le_span_singleton₂ (eA 0) k) 1
  rw [bot_sup_eq] at homog
  exact X.weightedLevel_keeps_zeta_of_homog (.inl (fg_line _ _)) homog

end LineCancel

open LineCancel in
theorem lineCancel : LineCancel := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : Fil.Opp (X.ζ (sp (eA 0))) (X.nl 0).dn := X.nl_up_eq_zeta_span_eA 0 ▸ (X.nl 0).opp
  have keepsX := (X.nl 0).opp.keeps_box (keeps_of_over hx) (keeps_line k)
  have keepsY := (X.nl 0).opp.keeps_box (keeps_of_over hy) (keeps_line k)
  rw [X.nl_up_eq_zeta_span_eA 0] at keepsX keepsY
  have near := h.cancel hz keepsX keepsY
  have sup : (⊥ : Sm p m) ⊔ ln (JetTheory.fr 1 0) k = ln (eA 0) k := bot_sup_eq _
  rw [← sup] at near
  have removed := ExactModuleSystem.near_of_near_box_zeta_sup_ln (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy near
  simpa [X.laws.bot, box_zero] using removed

end AbcNumberFields.DegreeFree.Continued.Line
