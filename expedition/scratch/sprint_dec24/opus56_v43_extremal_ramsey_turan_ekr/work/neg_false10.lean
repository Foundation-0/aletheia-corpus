import ExtremalRamsey
open ExtremalRamsey
theorem false10 : Valid ⟨6, [[5, 3, 2], [18, 5, 10, 20, 9]]⟩ := check_sound _ (by decide +kernel)
