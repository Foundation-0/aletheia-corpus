# Strike 3 verification receipt

Lean 4.36.0. `IncentreCWCBridge.lean` contains the order and shell proofs and
the full cyclic proof. The 59-extension and 82-total bounds apply to the
specified cyclic link; the 23-block link bound applies to any `IsFiveLink`.

| Check | Result |
| --- | --- |
| `lake build` | Exit 0; no errors or warnings |
| `lake env lean VerifyAxioms.lean > axioms.log` | 243/243 declared theorems report `does not depend on any axioms` |
| `lake env "$HOME/.local/bin/leanchecker" --fresh IncentreCWCBridge` | Exit 0 |
| `lake env "$HOME/.local/bin/leanchecker" --fresh VerifyAxioms` | Exit 0 |

The theorem names in the source, audit commands and log match one-for-one:
59 in `BridgeArithmetic`, 64 in `ZSqrt2`, 89 in `CyclicLink`, and 31 at the
root. No private theorems or forbidden tactics/options remain.

In each of `-I -B`, `-I -O -B` and `-I -B -W error`, the Python verifier
(`verify_incentre_cwc_bridge.py --check`) and the isolated discovery runner
(`test_incentre_cwc_bridge.py`) both exited 0 with 0 bytes on stderr.
All seven tests passed in each mode. The three JSON outputs were byte-identical:
762 bytes including the newline, SHA-256 `6a6d53ccacc9582a991b998977fbf3ac7ff9d5c7a78891bbdebba1af87401133`.
