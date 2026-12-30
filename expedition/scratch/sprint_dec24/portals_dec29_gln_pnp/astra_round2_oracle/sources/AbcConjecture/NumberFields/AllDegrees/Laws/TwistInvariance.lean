import AbcConjecture.NumberFields.AllDegrees.Laws.TwistStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

private theorem bSub_app {T : Closed} {Γ : Type} [Group Γ] (a : T.Act Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.bSub (a.app g S) (a.app g n) = T.bSub S n := by
  unfold Closed.bSub
  congr 1
  funext φ
  have hX : n ⊓ T.pw (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.power_mem_aux _ _ hS)
  simp only [PP.Sub.pow_unit]
  rw [← a.pw g _ S hS, ← a.inf g hn (T.power_mem_aux _ _ hS)]
  unfold Closed.idx
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem localBusemann_renaming_invariant (A : Host) (q : Nat.Primes) (g : GG) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.bAt q (A.mvS g T) (g • n) = A.B.bAt q T n := by
  unfold ArithOver.bAt
  rw [← A.B.actT_bar q g Unit T]
  exact bSub_app (A.B.actT q) g (A.B.bar_pure q T).1.1 ((A.pl q).T.L_le _ n.pt.2)

theorem twistInvariant : TwistInvariant := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [Host.Phi, Host.Phi, A.deg_renaming_invariant g hT, localBusemann_renaming_invariant]
  · rw [Host.TwistedHeight, Host.TwistedHeight]
    change A.D (A.toLeveledPartitionPartyModel.mv g y) - Real.log q * (A.pl q).b (A.toLeveledPartitionPartyModel.mv g y) (g • n) = _
    rw [A.D_mv g hy, (A.nu_smul q g y y n).2]

end AbcNumberFields.DegreeFree.Laws
