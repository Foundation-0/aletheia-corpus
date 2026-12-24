# Exact stack and modular shift certificates

[Open PR 16](https://github.com/Foundation-0/verge/pull/16) · `feat/exact-stack-reduction-cryptid-certs` → `main`
Signed-off commit `dcef4f83f860853b0b3a4fc47fd71fc4cc9ef755`. Seven new files under `cryptid_stack_certs/`, +1,608 / −0. No overlap with open PRs inspected.
Reproduce with `bash cryptid_stack_certs/check.sh`.

- For initial length h the countdown halts iff t = h + 1. Three runs agree through 4,096 sweeps and then halt, return or enter an unbounded odd loop at 4,097. Also tested h = 65,536.
- Binary64 rounds 2 × 2^52 + 1 to 2^53. The exact odd counter grows by two forever. The rounded counter halts on the next move.
- Unsigned wrap maps 4 × 2^62 + 1 to 1, changing residue 2 modulo 3 to 1. The exact counter grows by three forever. The wrapped counter halts.
- The compiler splits affine rays by guard, checks zero separately and emits closed covers, lexicographic ranks or exact halting traces.
- 138/138 valid cases accepted, 203/203 invalid rejected, including 192 distinct paired corruptions across eight fault types. Zero false accepts or rejects. Five malformed streams also refused by each C build.
- Three isolated Python modes and strict C11 at -O3 and -O1 with ASan/UBSan gave identical JSON. No sanitizer findings or unchecked overflow observed.
- Verdict SHA-256 `a3b1292c29b30da2d4686ca008fb53464bf40987367a5b80f7309b6be7ddf1f6`.
- GCC 16.2 final local run, excluding parsing, measured 53,399,455 closed and 37,445,086 ranked obligations/s, plus 99,167,183 replay transitions/s. At least 30M checks per mode.
- Lean 4.36.0, pure Init, 33/33 source theorems with [] axioms. Invariant soundness, macro expansion and non-halting transfer, sweep lowering, affine slice coverage, lexicographic descent and concrete witnesses.
- Final peak RSS was 198,612 KiB for Lean and 148,820 KiB for `leanchecker --fresh StackCert`. Both exited 0. Other measured tools peaked at 58,792 KiB.
- [Single CI check](https://github.com/Foundation-0/verge/actions/runs/49059576451/job/150907712965) returned pending for `lean-and-exact-q` (exit 8). No polling.
- Scope is limited to self-contained benchmark families. Python integers are unbounded. C rejects out-of-range signed 128-bit intermediates. The executable checkers are tested separately from the mathematical proofs. No claim on BB6 or Antihydra.
