import LibPart
import LPPart
import CertData
import TrackAData
import TrackA

/-! # Axiom audit

Every certificate theorem in this package must rest only on the standard
Lean axioms.  The `#print axioms` output is recorded in the ship receipt. -/

#print axioms TrackA.css_orthogonal
#print axioms TrackA.rankHX_ge_90
#print axioms TrackA.rankHZ_ge_90
#print axioms TrackA.logX12_independent
#print axioms TrackA.logZ12_independent
#print axioms TrackA.witX14_notIn_rowspaceHX
#print axioms TrackA.witZ14_notIn_rowspaceHZ
#print axioms cell_98_16_d61
#print axioms noCode_98_16_d61
#print axioms noCode_143_13_d97
#print axioms noCode_191_10_d136
#print axioms noCode_195_10_d139
#print axioms noCode_197_7_d144
