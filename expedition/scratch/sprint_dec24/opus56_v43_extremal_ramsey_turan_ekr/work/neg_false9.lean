import ExtremalRamsey
open ExtremalRamsey
theorem false9 : ramsey 1 1 ≤ ramsey 0 1 + ramsey 1 0 := ramsey_step (by decide) (by decide) (by decide)
