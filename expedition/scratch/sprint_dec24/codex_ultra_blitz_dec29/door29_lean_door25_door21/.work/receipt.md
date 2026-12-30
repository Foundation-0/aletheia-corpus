# Door 29 · Lean formalization receipt

29 December 2026 · Lean 4.37.1 · `leanprover/lean4:v4.37.1` · [Toolchain](receipts/toolchain.txt)

**All verification gates passed.** The standalone [Lake project](lean_project/lakefile.toml) imports only Init and local modules. Its package manifest has no dependencies. The build and proof checks ran with `CUDA_VISIBLE_DEVICES=""`. No repository was cloned.

| Check | Result | Evidence |
|---|---|---|
| `lake build` and separate clean build | Exit 0, no warnings | [Build](receipts/build.log) · [Clean build](receipts/clean-build.log) |
| `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v` | All 7 compiled modules exited 0 | [Commands and individual logs](receipts/replay/) · [Checked object hashes](receipts/verification.txt) |
| `lake env lean Audit.lean` | Exit 0, all 651 named theorems audited | [Audit source](lean_project/Audit.lean) · [Full output](receipts/axioms.log) |
| Source integrity | 8 Lean files matched SHA-256, generated input data matched | [Manifest](receipts/lean.sha256) · [Regeneration](receipts/inputs.txt) · [Upstream hashes](receipts/sources.sha256) |

Of the 651 named theorems, 46 depend on no axioms. All others use a subset of `propext`, `Classical.choice` and `Quot.sound`. The scan and audit found no proof holes, custom axioms, `native_decide`, `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The audit runs directly as a Lean file without emitting an eighth object.

