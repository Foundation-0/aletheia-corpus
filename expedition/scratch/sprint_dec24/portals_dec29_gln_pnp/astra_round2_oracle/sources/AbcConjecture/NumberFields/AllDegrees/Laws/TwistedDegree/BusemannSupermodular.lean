import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistA
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

private theorem bar_inf (A : Host) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.bar q (S ⊓ S') = A.B.bar q S ⊓ A.B.bar q S' := by
  classical
  simpa only [BarExtension.intCastMatrix_one, PP.Sub.comap_one] using A.B.bar_comap q 1 S S'

private theorem tauAtE_add (A : Host) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.tauAtE q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.oplus S') =
      (A.B.pl q).T.rel (A.B.bar q (S ⊔ S')) (A.B.bar q S ⊔ A.B.bar q S') := by
  have cast : intCastMatrix₂ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [ArithOver.tauAtE, cast, A.B.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_one]

private theorem rel_sup_ne_top (A : Host) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.Word S)
    (hS' : A.Word S') : (A.B.pl q).T.rel (A.B.bar q (S ⊔ S')) (A.B.bar q S ⊔ A.B.bar q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.oplus S') (PP.Word.oplus hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← tauAtE_add]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem busemannSupLe : BusemannSupLe := by
  intro A q S S' n hS hS'
  simp only [ArithOver.bAt, ArithOver.supDef, bar_inf]
  exact Closed.bSub_sup_inf (A.B.bar_pure q S).1 (A.B.bar_pure q S').1 (A.B.bar_pure q _).1
    ((A.B.bar q).mono.le_map_sup S S') (rel_sup_ne_top A q hS hS') n.pt.2

end AbcNumberFields.DegreeFree.Laws.TwistA
