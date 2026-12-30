import TpM14.Data.Base
import TpM14.Data.States
import TpM14.Data.Pairs3

/-! The kernel evaluates one segment of the certificate. -/

namespace Hubbard.TpM14.Run
set_option maxRecDepth 1000000

theorem pairs3 : Data.cert.xsh false 20 Data.hs3 Data.P3 Data.N3 Data.S3 Data.P4 Data.N4 Data.S4 = true := by decide +kernel

end Hubbard.TpM14.Run
