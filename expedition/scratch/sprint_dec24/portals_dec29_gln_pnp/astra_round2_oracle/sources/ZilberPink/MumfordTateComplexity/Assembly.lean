import ZilberPink.MumfordTateComplexity.DescentStatements

namespace SiegelZilberPink.MumfordTateComplexityBound

structure Leaves : Prop where
  hA1 : MumfordTateComplexity.A1
  hA2 : MumfordTateComplexity.A2
  hA3 : MumfordTateComplexity.A2 → MumfordTateComplexity.A3
  hA4 : MumfordTateComplexity.A4
  hA5 : MumfordTateComplexity.A4 → MumfordTateComplexity.A5
  hB1 : MumfordTateComplexity.B1
  hB2 : MumfordTateComplexity.B2
  hB3 : MumfordTateComplexity.B3
  hB4 : MumfordTateComplexity.B4
  hB5 : MumfordTateComplexity.B1 → MumfordTateComplexity.B2 → MumfordTateComplexity.B3 → MumfordTateComplexity.B4 → MumfordTateComplexity.B5
  hC0 : MumfordTateComplexity.C0
  hC1 : MumfordTateComplexity.C1
  firstComplexityImplication : MumfordTateComplexity.A1 → MumfordTateComplexity.C2a
  secondComplexityImplication : MumfordTateComplexity.C0 → MumfordTateComplexity.C2a → MumfordTateComplexity.C2b
  thirdComplexityCondition : MumfordTateComplexity.C2c
  hC2 : MumfordTateComplexity.A1 → MumfordTateComplexity.A3 → MumfordTateComplexity.B5 → MumfordTateComplexity.C1 → MumfordTateComplexity.C2a → MumfordTateComplexity.C2b → MumfordTateComplexity.C2c → MumfordTateComplexity.C2
  hC3 : MumfordTateComplexity.C3
  hC4 : MumfordTateComplexity.A1 → MumfordTateComplexity.A5 → MumfordTateComplexity.C4
  hC5 : MumfordTateComplexity.A1 → MumfordTateComplexity.C5
  hThmP : MumfordTateComplexity.A1 → MumfordTateComplexity.C2 → MumfordTateComplexity.C3 → MumfordTateComplexity.C4 → MumfordTateComplexity.C5 → MumfordTateComplexity.PeriodTheoremStatement
  hD0 : MumfordTateComplexity.A1 → MumfordTateComplexity.D0
  hD3 : MumfordTateComplexity.D3
  hD5 : MumfordTateComplexity.D5
  hR1 : MumfordTateComplexity.R1
  hZ1 : MumfordTateComplexity.Z1
  hZ2 : MumfordTateComplexity.R1 → MumfordTateComplexity.Z1 → MumfordTateComplexity.Z2
  hK0 : MumfordTateComplexity.R1 → MumfordTateComplexity.K0
  hLemN : MumfordTateComplexity.TraceDivisibilityBound
  hE1 : MumfordTateComplexity.E1
  hE2 : MumfordTateComplexity.D5 → MumfordTateComplexity.R1 → MumfordTateComplexity.E2
  hE3 : MumfordTateComplexity.PeriodTheoremStatement → MumfordTateComplexity.D5 → MumfordTateComplexity.E3
  hE4 : MumfordTateComplexity.D5 → MumfordTateComplexity.R1 → MumfordTateComplexity.E1 → MumfordTateComplexity.E4
  hE5 : MumfordTateComplexity.C0 → MumfordTateComplexity.Z1 → MumfordTateComplexity.Z2 → MumfordTateComplexity.TraceDivisibilityBound → MumfordTateComplexity.E2 → MumfordTateComplexity.E3 → MumfordTateComplexity.E4 → MumfordTateComplexity.E5
  hF0 : MumfordTateComplexity.F0
  hF1 : MumfordTateComplexity.C1 → MumfordTateComplexity.F1
  hF2 : MumfordTateComplexity.C1 → MumfordTateComplexity.F2
  hD1 : L1 → D1
  complexityFourthStepOfParts : L1 → ThetaBaseExists → D1 → D1b
  hD2 : D2
  hG1 : ThetaBaseExists → GaloisMarkingExists → GaloisMarkingComposition → D1b → MumfordTateComplexity.C2a → G1
  hG2 : L1 → GaloisMarkingInverse → MumfordTateComplexity.F0 → G2
  hG3 : TightHullExists → WeaklySpecialConjugate → D1b → G3
  hG4 : L2 → LieTransportOfStructure → G4
  hG5 : S4 → MumfordTateComplexity.F2 → G5
  hG6 : L5 → ReducedIntegralTensorBound → MumfordTateComplexity.Z1 → G6
  hG7 : L1 → L3 → L4 → L5 → L9 → TightHullExists → SpecialDomainsAdmissible → G7
  hG8 : L4 → SpecialDomainsAdmissible → D1b → MumfordTateComplexity.Z2 → G6 → G7 → G8
  hT1 : L1 → L3 → L5 → L6 → L7 → L8 → L9 → T1
  hK1 : K1
  hT2 : L2 → L3 → L5 → TightHullExists → LieTransportOfStructure → GaloisMarkingInverse → WeaklySpecialConjugate → MumfordTateComplexity.K0 → K1 → T2
  firstDescentImplication : L1 → L2 → L3 → L5 → S1 → S3 → S4 → S5 → S8 → T3a
  secondDescentImplication : L1 → L3 → L4 → L9 → SpecialDomainsAdmissible → T3b
  hT3 : L1 → L2 → L3 → L4 → L5 → L9 → TightHullExists → LieTransportOfStructure → S4 → S5 → ReducedIntegralTensorBound → D1b → MumfordTateComplexity.Z2 → G6 → T3a → T3b → T3
  hT4 : L2 → D1b → MumfordTateComplexity.F1 → T4
  hT5 : L1 → L4 → TightHullExists → T5
  hT6 : SiegelReductionExists → L2 → L4 → L9 → SpecialDomainsAdmissible → LieTransportOfStructure → MumfordTateComplexity.Z2 → G4 → G6 → T6
  hG9 : G9
  estimateOfInputs₂ : EstimateOfInputs
  hLemT : DescentAlongIdealOfInputs
  hCX : ComplexityBoundOfInputs

structure Frame : Prop where
  hL1 : L1
  hL2 : L2
  hL3 : L3
  hL4 : L4
  hL5 : L5
  hL6 : L6
  hL7 : L7
  hL8 : L8
  hL9 : L9
  tightHullExists₂ : TightHullExists
  specialDomainsAdmissible₃ : SpecialDomainsAdmissible
  lieTransportOfStructure₃ : LieTransportOfStructure
  hS1 : S1
  hS3 : S3
  hS4 : S4
  hS5 : S5
  hS8 : S8
  hLemS : ReducedIntegralTensorBound
  thetaBaseExists₂ : ThetaBaseExists
  siegelReductionExists₂ : SiegelReductionExists
  galoisMarkingExistsHyp : GaloisMarkingExists
  galoisMarkingInverseHyp : GaloisMarkingInverse
  galoisMarkingCompositionHyp : GaloisMarkingComposition
  weaklySpecialConjugate₂ : WeaklySpecialConjugate

theorem join (h : Leaves) (f : Frame) : EST ∧ DescentAlongIdeal ∧ (ThetaHouseBound → SiegelComplexityBound) := by
  obtain ⟨xL1, xL2, xL3, xL4, xL5, xL6, xL7, xL8, xL9, xL10, xL11, xL12, xS1, xS3, xS4, xS5, xS8, xLemS, obj616, xRED, obj618, obj619, obj620, obj617⟩ := f
  have xA1 := h.hA1
  have xA2 := h.hA2
  have xA3 := h.hA3 xA2
  have xA4 := h.hA4
  have xA5 := h.hA5 xA4
  have xB1 := h.hB1
  have xB2 := h.hB2
  have xB3 := h.hB3
  have xB4 := h.hB4
  have xB5 := h.hB5 xB1 xB2 xB3 xB4
  have xC0 := h.hC0
  have xC1 := h.hC1
  have xC2a := h.firstComplexityImplication xA1
  have xC2b := h.secondComplexityImplication xC0 xC2a
  have xC2c := h.thirdComplexityCondition
  have xC2 := h.hC2 xA1 xA3 xB5 xC1 xC2a xC2b xC2c
  have xC3 := h.hC3
  have xC4 := h.hC4 xA1 xA5
  have xC5 := h.hC5 xA1
  have xThmP := h.hThmP xA1 xC2 xC3 xC4 xC5
  have xD0 := h.hD0 xA1
  have xD3 := h.hD3
  have xD5 := h.hD5
  have xR1 := h.hR1
  have xZ1 := h.hZ1
  have xZ2 := h.hZ2 xR1 xZ1
  have xK0 := h.hK0 xR1
  have xLemN := h.hLemN
  have xE1 := h.hE1
  have xE2 := h.hE2 xD5 xR1
  have xE3 := h.hE3 xThmP xD5
  have xE4 := h.hE4 xD5 xR1 xE1
  have xE5 := h.hE5 xC0 xZ1 xZ2 xLemN xE2 xE3 xE4
  have xF0 := h.hF0
  have xF1 := h.hF1 xC1
  have xF2 := h.hF2 xC1
  have xD1 := h.hD1 xL1
  have xD1b := h.complexityFourthStepOfParts xL1 obj616 xD1
  have xD2 := h.hD2
  have xG1 := h.hG1 obj616 obj618 obj620 xD1b xC2a
  have xG2 := h.hG2 xL1 obj619 xF0
  have xG3 := h.hG3 xL10 obj617 xD1b
  have xG4 := h.hG4 xL2 xL12
  have xG5 := h.hG5 xS4 xF2
  have xG6 := h.hG6 xL5 xLemS xZ1
  have xG7 := h.hG7 xL1 xL3 xL4 xL5 xL9 xL10 xL11
  have xG8 := h.hG8 xL4 xL11 xD1b xZ2 xG6 xG7
  have xT1 := h.hT1 xL1 xL3 xL5 xL6 xL7 xL8 xL9
  have xK1 := h.hK1
  have xT2 := h.hT2 xL2 xL3 xL5 xL10 xL12 obj619 obj617 xK0 xK1
  have xT3a := h.firstDescentImplication xL1 xL2 xL3 xL5 xS1 xS3 xS4 xS5 xS8
  have xT3b := h.secondDescentImplication xL1 xL3 xL4 xL9 xL11
  have xT3 := h.hT3 xL1 xL2 xL3 xL4 xL5 xL9 xL10 xL12 xS4 xS5 xLemS xD1b xZ2 xG6 xT3a xT3b
  have xT4 := h.hT4 xL2 xD1b xF1
  have xT5 := h.hT5 xL1 xL4 xL10
  have xT6 := h.hT6 xRED xL2 xL4 xL9 xL11 xL12 xZ2 xG4 xG6
  have xG9 := h.hG9
  have e := h.estimateOfInputs₂ obj616 xRED xL2 xL5 xL10 xD1b xD2 xD0 xD3 xE5 xG1 xG2 xG3 xG4 xG5 xG7 xG8
  have t := h.hLemT obj616 xRED xL2 xL12 xLemS xG1 xG4 xT1 xT2 xT3 xT4 xT5 xT6
  exact ⟨e, t, h.hCX xG7 xG9 e t⟩

end SiegelZilberPink.MumfordTateComplexityBound
