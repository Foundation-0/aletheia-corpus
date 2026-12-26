Task: Pure-Init Lean 4 formal verification with live tool verification.
Write a standalone pure-Init Lean 4 file (ZERO imports, ZERO sorry, ZERO axioms) at:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/logs_s2/sonnet56_M6_rw_verified.lean
defining an exact 2x2 integer matrix multiplication `matMul` and trace/det (`tr2`, `det2`), and proving BOTH:
  1) Cayley-Hamilton for 2x2 integer matrices: M^2 - tr(M)*M + det(M)*I = 0 (entrywise)
  2) Multiplicativity of det2 on matMul
Run `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/logs_s2/sonnet56_M6_rw_verified.lean` to confirm exit code 0 with zero warnings/errors, then reply with a 3-line summary. No em or en dashes.