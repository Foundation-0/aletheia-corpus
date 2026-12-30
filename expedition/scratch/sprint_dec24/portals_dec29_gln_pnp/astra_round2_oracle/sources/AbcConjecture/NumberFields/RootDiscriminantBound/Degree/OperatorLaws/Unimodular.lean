import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.OperatorLaws.RelativeLength
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.OperatorLaws.StableLatticePowers

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F}
namespace IsBuiltOnPowers

private theorem op_one (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.toPP.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.op_int ℓ (1 : Matrix ι ι ℤ) X
  rw [PP.Sub.map_one] at h
  simpa [intCastMatrix₂] using h

private theorem op_op (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (htt : t' * t = 1) (X : (B.pl ℓ).T.toPP.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, htt, op_one]

private theorem op_mono (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toPP.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def opIso (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (htt : t' * t = 1) : (B.pl ℓ).T.toPP.Sub ι ≃o (B.pl ℓ).T.toPP.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := op_op ℓ htt
  right_inv := op_op ℓ (mul_eq_one_comm.1 htt)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, op_mono ℓ t⟩
    simpa only [Equiv.coe_fn_mk, op_op ℓ htt] using op_mono ℓ t' h

private theorem bar_map (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (htt : t' * t = 1) (S : B.M.Sub ι) : B.bar ℓ (S.map (toField t)) = B.op ℓ t (B.bar ℓ S) := by
  refine le_antisymm ?_ (B.bar_op ℓ t S)
  have hS : (S.map (toField t)).map (toField t') = S := by
    rw [PP.Sub.map_map, toField, toField, ← Matrix.map_mul, htt, Matrix.map_one _ (map_zero _) (map_one _),
      PP.Sub.map_one]
  calc B.bar ℓ (S.map (toField t))
      = B.op ℓ t (B.op ℓ t' (B.bar ℓ (S.map (toField t)))) :=
        (op_op ℓ (mul_eq_one_comm.1 htt) _).symm
    _ ≤ B.op ℓ t (B.bar ℓ ((S.map (toField t)).map (toField t'))) := op_mono ℓ t (B.bar_op ℓ t' _)
    _ = B.op ℓ t (B.bar ℓ S) := by rw [hS]

private theorem rel_op (h : IsBuiltOnPowers (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (htt : t' * t = 1) (X Y : (B.pl ℓ).T.toPP.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.rel_op_le ℓ t X Y) ?_
  have := h.rel_op_le ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [op_op ℓ htt, op_op ℓ htt] at this

private theorem op_pow (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (htt : t' * t = 1) (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.op_pow_le ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (op_op ℓ (mul_eq_one_comm.1 htt) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := op_mono ℓ t (B.op_pow_le ℓ t' n hn)

theorem bAt_map (h : IsBuiltOnPowers (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (htt : t' * t = 1) (hn : B.IsStable ℓ n) :
    B.bAt ℓ (S.map (toField t) : B.M.Sub ι) n = B.bAt ℓ S n := by
  have hX := (B.bar_pure ℓ S).1.1
  unfold ArithOver.bAt Closed.bSub
  rw [bar_map ℓ htt]
  congr 1
  funext φ
  unfold Closed.idx
  rw [← h.op_commute_pow ℓ t (-φ) hX]
  conv_lhs => rw [← op_pow ℓ htt n hn]
  have hinf := (opIso ℓ htt).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.pw (-φ) (B.bar ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, rel_op h ℓ htt, rel_op h ℓ htt]

end IsBuiltOnPowers

end AbcNumberFields.DegreeFree
