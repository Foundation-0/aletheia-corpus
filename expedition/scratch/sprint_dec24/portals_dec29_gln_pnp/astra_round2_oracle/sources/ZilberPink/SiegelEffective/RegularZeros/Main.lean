import ZilberPink.SiegelEffective.RegularZeros.MatrixAlgebra

theorem SiegelEffective.AV.all : SiegelEffective.ChainRegularZeroBound ∧ SiegelEffective.RegularZeroBoundAdjoinAlgebraic ∧ SiegelEffective.RegularZeroBoundLinearSystem ∧ SiegelEffective.RegularZeroBoundForClass ∧ SiegelEffective.ComplexFunctionCalculus :=
  ⟨SiegelEffective.AV.chainRegularZeroBound_holds, SiegelEffective.AV.adj_holds, SiegelEffective.AV.lin_holds, SiegelEffective.AV.cls_holds, SiegelEffective.AV.complexFunctionCalculus_holds⟩
