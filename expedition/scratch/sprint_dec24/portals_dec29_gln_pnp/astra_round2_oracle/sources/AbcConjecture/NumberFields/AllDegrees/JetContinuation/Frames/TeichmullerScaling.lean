import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace MovesScalingOf

variable {p : ℕ} [Fact p.Prime]

theorem isUnit_det_diagonal {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (JetTheory.Kb p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : JetTheory.Kb p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem mul_diagonal_eq_scaleColumn {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (JetTheory.Kb p)ˣ)
    (w : Matrix σ A (Witt p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : JetTheory.Kb p))) = scaleColumn l t w := by
  ext α k
  rw [Matrix.mul_diagonal, scaleColumn, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem exists_filtrationMap_eq_unit_smul {W : JetTheory.ResData p} (u : (AbcFoundations.WittJets.End W.M)ˣ) :
    ∃ (Φ : W.M.toPP.Hom W.M.toPP) (hΦ : FiniteLengthSystem.PreservesLength Φ), ∀ x, homFiltration hΦ x = AbcFoundations.WittJets.ofUnit u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FiniteLengthSystem.exists_unitHom u
  exact ⟨Φ, hΦ, fun x => Fil.ext (funext fun s => by rw [AbcFoundations.WittJets.homFiltration_step, AbcFoundations.WittJets.ofUnit_step, app])⟩

theorem eventually_div_pow_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end MovesScalingOf

open MovesScalingOf in
theorem movesScalingOf : MovesScalingOf := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnit_det_diagonal l t, fun Z I τ _ _ L a hZ hL => ⟨Z, hZ, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tends⟩ := rule.torus Z l hZ
  choose c hc using fun i => tends (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => eventually_div_pow_le (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, hΦx⟩ := exists_filtrationMap_eq_unit_smul (N.tor p D (rootUnit D t))
  obtain ⟨Ψ, hΨ, hΨx⟩ := exists_filtrationMap_eq_unit_smul (N.tor p D (rootUnit D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hΨx, hΦx, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [hΦx, mul_diagonal_eq_scaleColumn]
    exact (hD.1 i).mono (hD.2 i)

end AbcNumberFields.DegreeFree.Continued.Frames
