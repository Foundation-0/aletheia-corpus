{ echo 'module
public import Base
@[expose] public section
namespace Physics.Higgs
noncomputable section
open Gauge'
sed -n '20p;81,82p' Derivations/Higgs.lean
echo 'end
end Physics.Higgs
namespace Physics.BeforeProjection
noncomputable section
open Gauge EightCurrent Higgs Matrix
open Complex (I)
set_option maxHeartbeats 3000000'
sed -n '/^def axis /,/^def hidden /p; /^theorem compression /,/^\/-- Any single/{ /^\/-- Any single/!p; }; /^def response /,/^\/-- An energy/{ /^\/-- An energy/!p; }; /^theorem stiffness /,/^theorem radial /{ /^theorem radial /!p; }' Derivations/BeforeProjection.lean
sed -e 's/theorem ambient_kernel :/theorem ambient_kernel (d : EightCurrent.Data) :/' -e 's/theorem ambient_rank :/theorem ambient_rank (d : EightCurrent.Data) :/' -e 's/determination.{0,0}.eightCurrent/d/g' -e 's/rw \[ambient_kernel,/rw [ambient_kernel d,/' ../.emad_verify/Algebra
cat ../.emad_verify/{Fields,Gradient,Skew}
} > ../.emad_verify/Full.lean
