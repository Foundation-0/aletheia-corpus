Task: Pure Lean 4 formal verification using Init ONLY (no Mathlib imports, answer inline).
Write a standalone Lean 4 snippet (no imports, no sorry) proving that for every integer x:
  theorem fermat_cube_mod3 (x : Int) : (x * x * x - x) % 3 = 0
and also proving the Schur-like 2x2 determinant identity over Int:
  theorem schur_id (a b c d : Int) : a * (a * d - b * c) = (a * d - b * c) * a
Wait, make the second theorem non-trivial:
  theorem brahmagupta (a b c d : Int) : (a*a + b*b)*(c*c + d*d) = (a*c - b*d)*(a*c - b*d) + (a*d + b*c)*(a*d + b*c)
Use pure Init Lean 4 only, inside one ```lean code block. No em or en dashes.