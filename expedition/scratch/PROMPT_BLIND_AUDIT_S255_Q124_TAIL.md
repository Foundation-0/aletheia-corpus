# Targeted Tail-Slice Blinded Audit — Track S255 / EXP-Q124 (Read-Only)

Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
Use ONLY parallel `read_file` calls with explicit line offsets (NO shell commands) to inspect the TWO previously truncated tail regions:
1. `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c` (lines `1580` to `2250`)
2. `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance_bench.py` (lines `1520` to `1900`)

Check specifically:
- `silicon_impedance.c:1580..end`: P4 sparse `ReLU^2` MoE vs dense wrappers + full P5 `SOLG` RK4 & *Physarum* conductance step for any UB, anti-DCE leaks, or unfair dense/sparse asymmetry.
- `silicon_impedance_bench.py:1520..end`: R5-A/B/C control execution, verdict JSON emission, and `SHA256SUMS` generation for any tautology, skipped check, or hardcoded pass.

Emit concise output:
- `TAIL_AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- 1-line check on each of the two tail regions
- `DEFECTS:` numbered list with `file:line` & `P0/P1/P2`, or `DEFECTS: NONE`.
