import LibPart
import TrackAData
import TrackA

/-! # Axiom audit

Every certificate theorem in this package must rest only on the standard
Lean axioms.  The `#print axioms` output is recorded in the study README. -/

#print axioms TrackA.css_orthogonal
#print axioms TrackA.rankHX_ge_90
#print axioms TrackA.rankHZ_ge_90
#print axioms TrackA.logX12_independent
#print axioms TrackA.logZ12_independent
#print axioms TrackA.witX14_notIn_rowspaceHX
#print axioms TrackA.witZ14_notIn_rowspaceHZ
