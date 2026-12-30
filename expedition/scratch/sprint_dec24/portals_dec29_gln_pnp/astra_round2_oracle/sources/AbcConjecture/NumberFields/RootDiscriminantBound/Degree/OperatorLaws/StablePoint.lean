import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.OperatorLaws.RelativeLength

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F}
namespace IsBuiltOnPowers

theorem isStable_nu (h : IsBuiltOnPowers (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.Fin' y) :
    B.IsStable ℓ ((B.pl ℓ).nu y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hlub := v.nuTilde_isLUB y.ctr (Fil.finite_addConst hy.1 _)
  change B.op ℓ t (v.joinMap y.ctr).pt.1 ≤ (v.joinMap y.ctr).pt.1
  set N := (v.joinMap y.ctr).pt.1
  have hS : ∀ S, B.op ℓ t (v.bar S) ≤ v.bar S := fun S => by
    rw [← B.bar_unit ℓ S]
    refine (B.bar_op ℓ t S).trans (B.bar ℓ |>.monotone ?_)
    have ht : toField t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, toField]
    rw [ht]
    exact (PP.Sub.map_smul_le _ _ S).trans_eq (PP.Sub.map_one S)
  have hC : ∀ S, B.op ℓ t (v.bar S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_mem'' _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.pw (-β) (v.bar (y.ctr.step β))) ≤ N := fun β => by
    rw [h.op_commute_pow ℓ t (-β) (v.pure _).1]
    exact ((v.T.uniformizerPow_le_uniformizerPow_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hlub.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hlub
  have h2 := (PP.Sub.gc_map_comap (regular ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end IsBuiltOnPowers

end AbcNumberFields.DegreeFree
