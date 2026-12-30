import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Lemmas

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

private theorem isFrame_scaleColumn {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (Kb p)ˣ) {w : Matrix σ A (Witt p)} (hw : IsFrame w) : IsFrame (scaleColumn l t w) := by
  let f : (A → Kb p) →ₗ[Kb p] (A → Kb p) :=
    { toFun := fun v k => if k = l then (t : Kb p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have ek := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using ek
    · simpa [f, hk] using ek
  have rows : (fun α k => (scaleColumn l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scaleColumn, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scaleColumn, hk]
  unfold IsFrame
  rw [rows]
  exact hw.map' f ker

private theorem near_move {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResData p) (h : GG) (N : Lvl W.M) (D : ℕ)
    (t : (Kb p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : Near (ofUnit (N.tor p D t) • x) y c) :
    Near (ofUnit ((Lvl.map (W.act_length h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FiniteLengthSystem.PreservesLength (W.act.hom h) := W.act_length h
  change Near (ofUnit ((Lvl.map hk N).tor p D t) • homFiltration hk x) (homFiltration hk y) c
  rw [← Lvl.map_tor N hk, ← homFiltration_unit_smul hk, near_homFiltration hk]
  exact hxy

theorem torusLevelMove : TorusLevelMove := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨keeps, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FiniteLengthSystem.PreservesLength (W.act.hom h) := W.act_length h
    show (Lvl.map hk N).Keeps (ζ (fun α => variableMap₂ h (Z α)) a)
    rw [← hζ a]
    exact FiniteLengthSystem.mapFiltration_keeps _ (hk Unit) N.opp (keeps a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have moved := near_move W h N D (rootUnit D t) hD
    rw [hξ w a hw, hξ (scaleColumn l t w) a (isFrame_scaleColumn l t hw)] at moved
    exact moved

end AbcNumberFields.DegreeFree.Continued
