import RigidityCollapse.Suite.Counting
import RigidityCollapse.Suite.CountingSpace
import RigidityCollapse.Suite.Prestress
import RigidityCollapse.Suite.Buckling
import RigidityCollapse.Suite.Falling
/-
Rendered from certificates.json by verify_rigidity_collapse.py --render. Do not edit by hand.

For every certificate `c` the kernel evaluates the checker. The theorem `c_faults` states the verdict. A genuine
certificate has no fault, and the theorem `c_claim` states what it proves. A tampered certificate has exactly the
listed faults.
-/
