{ echo 'module
public import Base
@[expose] public section
namespace Physics.BeforeProjection
noncomputable section
open Gauge EightCurrent Matrix
open Complex (I)
set_option maxHeartbeats 3000000'
sed -e 's/theorem ambient_kernel :/theorem ambient_kernel (d : EightCurrent.Data) :/' -e 's/theorem ambient_rank :/theorem ambient_rank (d : EightCurrent.Data) :/' -e 's/determination.{0,0}.eightCurrent/d/g' -e 's/rw \[ambient_kernel,/rw [ambient_kernel d,/' ../.emad_verify/Algebra
} > ../.emad_verify/Amb.lean
