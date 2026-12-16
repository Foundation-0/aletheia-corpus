Perform a **ZERO-CLAUDE (`H4_ML_NON_CLAUDE`) Exact-$\mathbb{Z}/\mathbb{Q}$ Oracle & Conformance Audit** on `dcherrera/Foundry` (Ingot v7 lossless quant-grid codec) AND `dcherrera/tensorswarm` (BEP52 Merkle tree + canonical bencode parser), plus summarize exact `CLA.md` / `CONTRIBUTING.md` requirements so we know whether PI signature is required before opening upstream PRs!

CWD: `$HOME/Projects/expedition/scratch/dcherrera_ingot_bep52_audit`
Already cloned READ-ONLY repos (DO NOT edit or push inside them!):
- `$HOME/.cache/aletheia-work/dcherrera_Foundry`
- `$HOME/.cache/aletheia-work/dcherrera_tensorswarm`
Dossier reference: `$HOME/Projects/expedition/scratch/portal_dcherrera/DCHERRERA_DOSSIER.md`

Tasks (ALL exact integer/rational `fractions.Fraction`/`int` — ZERO floats where exact math applies, ZERO bare `assert`s!):
1. **Legal / Contribution Gate Audit:**
   - Read `CLA.md`, `CONTRIBUTING.md`, and `LICENSE` in BOTH `dcherrera_Foundry` and `dcherrera_tensorswarm`. Report exact license (`AGPL` vs `Apache`/`MIT`?), whether CLA signature is mandatory for PRs, and DCO (`Signed-off-by`) requirements.
2. **`dcherrera/Foundry` Ingot v7 Quant-Grid Lossless Codec Audit:**
   - Inspect the exact C implementation of Ingot v7 grid recognition / quantization / integer residual delta encoding in `$HOME/.cache/aletheia-work/dcherrera_Foundry`.
   - Build a zero-shared-code exact-`Fraction` / bit-exact IEEE-754 integer-bit oracle in Python (`verify_dcherrera_oracles.py`) testing:
     - Exact round-trip lossless bijection on grid values, subnormals, `-0.0` vs `+0.0`, NaN/Inf edge cases, and **off-grid negative controls**!
     - Hunt for ANY real edge-case bug, scale-search boundary flaw, integer overflow, or silent precision mismatch in the C code (citing exact `file:line`!).
3. **`dcherrera/tensorswarm` BEP52 Merkle + Canonical Bencode Conformance Audit:**
   - Inspect the C implementation of BEP52 Merkle root / uncle-proof verification and bencode canonical parsing in `$HOME/.cache/aletheia-work/dcherrera_tensorswarm/src/`.
   - Build a zero-shared-code exact Python oracle testing:
     - BEP52 dyadic power-of-two leaf padding (including `0`, `1`, `2`, `3`, `4`, `5`, `2^k - 1`, `2^k`, `2^k + 1` leaves!), exact uncle-proof depth/count invariants, and SHA-256 empty-leaf padding rules,
     - Canonical bencode rejection of non-canonical inputs (`i-0e`, `i01e`, unsorted dict keys, duplicate dict keys, leading zeros in lengths, trailing garbage bytes, integer overflow)!
     - Hunt for ANY real edge-case bug or missing rejection check in the C code (citing exact `file:line`!).
4. **Deliverables:**
   - Standalone verifier `verify_dcherrera_oracles.py` (ZERO bare `assert`s) -> `DCHERRERA_ORACLES_CERT.json`, `3× -I` parity PASS, `$HOME/.local/bin/aletheia audit-check .` PASS (clean any hidden dotfiles first!).
   - Write concise `<= 18` line receipt to `./dcherrera_ingot_bep52_receipt.txt` AND `$HOME/Projects/expedition/scratch/dcherrera_ingot_bep52_receipt.txt`:
     - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
     - `FOUNDRY_LICENSE_CLA=...`, `TENSORSWARM_LICENSE_CLA=...`,
     - `FOUNDRY_INGOT_FINDINGS=...` (concrete bugs / edge cases with `file:line` OR verified clean!),
     - `TENSORSWARM_BEP52_BENCODE_FINDINGS=...` (concrete bugs / edge cases with `file:line` OR verified clean!),
     - `FIRST_PR_OR_ISSUE_REC=...` (exact highest-value upstream contribution to propose to `dcherrera`!),
     - `INBOUND_TRANSFER_REC=...` (exact verified operator to port into `siliquant` / `aletheia`!).
