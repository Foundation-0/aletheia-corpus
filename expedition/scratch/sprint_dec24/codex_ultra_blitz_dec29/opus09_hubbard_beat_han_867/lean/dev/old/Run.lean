import Hubbard.Data

/-! The kernel evaluates the checker on the full certificate. -/

namespace Hubbard
set_option maxRecDepth 1000000

theorem cert_run : Data.cert.run 86401 100000 = true := by decide +kernel

end Hubbard
