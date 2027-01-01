{ echo 'module
public import Physics.Scalar.Spectrum
@[expose] public section
namespace Physics.BeforeProjection
noncomputable section
open Matrix
open Complex (I)
set_option maxHeartbeats 3000000
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ'
grep '^abbrev Three' Physics/Cascade/EightModes.lean
sed -n '/^def low /,/^$/p' Physics/Cascade/EightModes.lean
cat ../.emad_verify/Algebra; } > ../.emad_verify/Alg.lean
