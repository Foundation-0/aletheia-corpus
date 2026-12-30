import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace MovesMulOf

variable {p : ℕ} [Fact p.Prime] {W : JetTheory.ResData p} {n : ℕ}

theorem isFrame_mul {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (Witt p)} {g : Matrix B B (Witt p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set r : Witt p →+* JetTheory.Kb p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem filtrationMap_id (x : W.M.F) : homFiltration (FiniteLengthSystem.PreservesLength.id W.M) x = x := Fil.ext (funext fun _ => rfl)

theorem filtrationMap_comp_model {φ ψ : W.M.toPP.Hom W.M.toPP} (hφ : FiniteLengthSystem.PreservesLength φ) (hψ : FiniteLengthSystem.PreservesLength ψ) (x : W.M.F) :
    homFiltration (hφ.comp hψ) x = homFiltration hψ (homFiltration hφ x) := Fil.ext (funext fun _ => rfl)

theorem near_self (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : Near x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem near_trans {x y z : W.M.F} {c c' : ℝ} (h : Near x y c) (h' : Near y z c') : Near x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem moves_one (ξ : CombOver W n) {B : Type} [Fintype B] [DecidableEq B] :
    Moves ξ (1 : Matrix B B (Witt p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hZ _ => ⟨Z, hZ, fun ε hε => ?_⟩⟩
  refine ⟨PP.Hom.id _, PP.Hom.id _, FiniteLengthSystem.PreservesLength.id W.M, FiniteLengthSystem.PreservesLength.id W.M, fun y => by rw [filtrationMap_id, filtrationMap_id],
    fun i => ?_⟩
  rw [filtrationMap_id, Matrix.mul_one]
  exact near_self _ hε.le

theorem moves_mul (ξ : CombOver W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (Witt p)}
    (hg : Moves ξ g) (hh : Moves ξ h) : Moves ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hZ hL => ?_⟩
  obtain ⟨Eh, hEh, nh⟩ := hh.2 Z (fun i => L i * g) a hZ (fun i => isFrame_mul (hL i) hg.1)
  obtain ⟨Eg, hEg, ng⟩ := hg.2 Eh L a hEh hL
  refine ⟨Eg, hEg, fun ε hε => ?_⟩
  obtain ⟨Φh, Ψh, hΦh, hΨh, invh, nearh⟩ := nh (ε / 2) (half_pos hε)
  obtain ⟨Φg, Ψg, hΦg, hΨg, invg, nearg⟩ := ng (ε / 2) (half_pos hε)
  refine ⟨Φh.comp Φg, Ψg.comp Ψh, hΦg.comp hΦh, hΨh.comp hΨg, fun y => ?_, fun i => ?_⟩
  · rw [filtrationMap_comp_model hΨh hΨg, filtrationMap_comp_model hΦg hΦh, invg, invh]
  · have step := near_trans ((WittJets.near_homFiltration hΦh).2 (nearg i)) (nearh i)
    rw [add_halves, ← filtrationMap_comp_model hΦg hΦh, Matrix.mul_assoc] at step
    exact step

end MovesMulOf

theorem movesMulOf : MovesMulOf := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨MovesMulOf.moves_one ξ, fun _ _ hg hh => MovesMulOf.moves_mul ξ hg hh⟩

end AbcNumberFields.DegreeFree.Continued.Frames
