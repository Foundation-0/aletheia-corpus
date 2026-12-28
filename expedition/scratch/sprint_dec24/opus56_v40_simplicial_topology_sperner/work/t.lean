import SimplicialTopology.StoredData
open SimplicialTopology
set_option profiler true
set_option profiler.threshold 50
theorem a0 : verdict cert2 = 0 := by decide +kernel
theorem a1 : verdict cert4 = 0 := by decide +kernel
theorem a2 : verdict cert8 = 0 := by decide +kernel
theorem a3 : verdict cert25 = 0 := by decide +kernel
theorem a4 : verdict cert50 = 0 := by decide +kernel
theorem a5 : verdict cert61 = 0 := by decide +kernel
theorem a6 : verdict cert62 = 0 := by decide +kernel
theorem a7 : verdict cert72 = 0 := by decide +kernel
theorem a8 : verdict cert86 = 0 := by decide +kernel
theorem a9 : verdict cert71 = 0 := by decide +kernel
