{ echo 'module
public import Physics.Cascade.Gauge
@[expose] public section
namespace Physics.Higgs
noncomputable section
open Gauge'
sed -n '20p;81,82p' Derivations/Higgs.lean
echo 'end
end Physics.Higgs
namespace Physics.BeforeProjection
noncomputable section
open Gauge Higgs Matrix
open Complex (I)
set_option maxHeartbeats 1200000'
cat ../.emad_verify/Gradient; } >../.emad_verify/Grad.lean
