# Surgical Closure of Final 1+1 P1s in `EXP-PC-WSC-V1.1` (R3) & `EXP-PC-WSC-SEQ` (R4)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_FINAL_DEC06.md` (`sha256:42525c58d3b077dec3a8a6b016fa1894db5f5a57c0ac2ea9a23f4552a164f351`) and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_FINAL_CRITIQUES.md` (`sha256:80731f16408e29af8564340452ac6397a6ea0b1ce933697bae76753b5c3f73a8`).
- **HOST GUARD (`K-06`):** Wrap ANY `SmolLM2-360M` PyTorch run (`pcwsc_real_model.py`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300 -- env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...` (`heavy_model_loader.lock`).
- **PRESERVE LEAN & C11 INTEGRITY:** Do NOT break any of the `541/541 []` Pure-`Init` Lean `4.36.0` theorems (`275` V1 + `266` SEQ) or C11 `-O2`/ASan/UBSan tests.

## Surgical Fixes Required (ZERO Regressions)

### 1. `EXP-PC-WSC-V1.1` (`$HOME/Projects/expedition/studies/pc-wsc-v1/`) — Close `P1-1`
- In `pcwsc_real_model.py` (around `:764`): emit explicit `executed_dense_mode` field accurately in `tier2a_smollm2_results.json` (and regenerate `tier2a_smollm2_results.json` via `host_resource_guard.py` + `pcwsc_verify.py` so every digest, report, and `STAGE1_VERDICT.json` is 100% live-derived and synchronized!).
- In `pcwsc_verify.py` (around `:699, :715`): REMOVE silent `.get()` fallback on `executed_dense_mode` (require explicit strict presence + exact value check; fail closed if missing or mismatched!).
- Add explicit R5 negative-control unit test in `test_pcwsc_v1.py` proving that omitting or tampering `executed_dense_mode` in `tier2a_smollm2_results.json` causes `pcwsc_verify.py` to FAIL CLOSED.
- Re-run `3x -I` bit-exactness, `test_pcwsc_v1.py`, `pcwsc_verify.py`, C11 `-O2` + ASan/UBSan (`RC=0`), `leanchecker --fresh` (`4/4 RC=0`), regenerate `SHA256SUMS` (`sha256sum -c`), and run `$HOME/.local/bin/aletheia audit-check` (`PASS`).

### 2. `EXP-PC-WSC-SEQ` (`$HOME/Projects/expedition/studies/pc-wsc-seq/`) — Close `P1-1`
- In `audit_pure_q_ast`: tighten `ast.Call` on `ast.Attribute` to a strict exact-Q allowlist (`q_allowed_attr_calls` — e.g., ONLY `math.{gcd,isqrt,lcm,comb,factorial}` and safe pure exact-Q/Fraction/list/dict/int methods explicitly needed by the pure-Q oracle, strictly BANNING `.format`, `.format_map`, `string.Formatter`, and any dunder/string-formatting attribute traversal like `"{0.__globals__...}".format(...)`!).
- Also audit `pcwsc_v1`'s AST auditor (if present) for the exact same `str.format`/`format_map` bypass so BOTH repos are immune!
- Add explicit R5 negative-control mutants in `test_pcwsc_seq.py` for:
  - `"{0.__globals__[__builtins__]}".format(fn)`
  - `"{x.__class__.__mro__}".format_map({"x": 1})`
  - `str.format("{0.__globals__}", fn)` and `getattr`-free attribute format bypasses.
- Re-run `3x -I` bit-exactness, `test_pcwsc_seq.py`, verifier (`--study-dir` parity), `leanchecker --fresh` (`3/3 RC=0`), regenerate `SHA256SUMS` (`sha256sum -c`), and run `$HOME/.local/bin/aletheia audit-check` (`PASS`).

## Final Deliverables
- Clean `PYCACHE=0`, `0` `.lake/`, `ELF=0`, `0` `/home/<user>` literals.
- Write concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_SURGICAL_P1_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, receipts + SHA-256s + parity/test counts) AND `swarm_wait` in the same response.
