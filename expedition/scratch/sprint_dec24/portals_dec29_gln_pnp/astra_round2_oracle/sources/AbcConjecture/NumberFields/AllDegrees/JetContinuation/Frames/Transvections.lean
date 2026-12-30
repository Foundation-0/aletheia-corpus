import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.JetTheory AbcNumberFields.DegreeFree

private theorem map_transvection_intCast {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def transvectionEquiv {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem movesTransvectionOf : MovesTransvectionOf := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hZ hL
  have hE : Unif (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => transvectionEquiv hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← map_transvection_intCast]
      rfl
    rw [key]
    exact FiniteVariables.unif_equiv hZ _
  have hid : ∀ y, WittJets.homFiltration (FiniteLengthSystem.PreservesLength.id W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨PP.Hom.id _, PP.Hom.id _, FiniteLengthSystem.PreservesLength.id _, FiniteLengthSystem.PreservesLength.id _,
    fun y => by rw [hid, hid], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hZ hE (hL i)
  rw [map_transvection_intCast] at hp
  rw [hid]
  convert WittJets.Near.refl (ξ Z (L i * Matrix.transvection a b (c : Witt p)) (x i)) hε.le using 2

end AbcNumberFields.DegreeFree.Continued.Frames
