import ExtremalRamsey
open ExtremalRamsey
theorem false8 {F : (Fin 5 → Prop) → Prop} (hF : Intersecting 3 F) : card F ≤ choose 4 2 :=
  erdos_ko_rado (by decide) (by decide) hF
