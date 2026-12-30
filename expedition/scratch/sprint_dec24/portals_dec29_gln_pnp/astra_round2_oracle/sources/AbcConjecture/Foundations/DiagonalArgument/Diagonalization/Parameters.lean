module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Defs
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Existence
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.InnerLevel
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Boxes
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Conclusion

@[expose] public section

namespace AbcFoundations.Diagonal

private theorem Choice.par {k : Cst} {k4 : CstBox} {P : Num} {g : Logs} (h : Choice k k4 P g) : Par k k4 P :=
  ⟨h.o1, h.o2, h.o3, h.o4, h.o5, h.o6, h.o7, h.o8, h.o9, h.o10, h.o11, h.o12, h.o13, h.o14, h.o15, h.o16, h.o17,
    h.o18, h.o19, h.o20, h.o21, h.y1, h.D0, h.D1, h.hH, h.firstBound_le_secondBound, h.l1, h.l2, h.l3, h.l4, h.l5, h.l6, h.l7, h.T0, h.b1,
    h.b2, h.b3, h.b4, h.b5, h.i1, h.i2, h.i3, h.i4, h.i5, h.i6, h.i7, h.i8, h.i9, h.i10, h.i11, h.i12, h.i13, h.i14,
    h.i15, h.i16, h.i17, h.i18, h.i19, h.i20, h.i21, h.i22, h.i23, h.i24, h.i25, h.i26, h.i27, h.d1, h.d2, h.d3, h.d4,
    h.d5, h.x1, h.x2, h.x3, h.x4, h.x5, h.x6, h.x7, h.x8, h.x9, h.x10, h.x11, h.x12, h.x13, h.x14, h.x15, h.x16,
    h.x17, h.x18, h.x19, h.x20, h.x21, h.x22, h.x23, h.x24, h.x25, h.x26, h.x27, h.x28, h.endP⟩

set_option linter.unusedVariables false in
theorem par_exists (k : Cst) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ k4 : CstBox, k4.e' = e' →
    0 < k4.K → ∃ P, Par k k4 P := by
  obtain ⟨e', e8, H⟩ := exists_choice k h1 h3
  refine ⟨e', e8, fun k4 he _ => ?_⟩
  obtain ⟨P, g, h⟩ := H k4 he
  exact ⟨P, h.par⟩

end AbcFoundations.Diagonal
