# Assignment: SiliGoedel-V3 R2 Hotfix — Close 1 P0 + 5 P1 + 8 P2 & Push Live HF Update (`$0.00`)

## Inputs (Read in <=120L slices)
- Full R1 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R1_DEC05.md` (`sha256: ef1f4633...`)
- Raw R1 Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R1_CRITIQUES.md` (`sha256: 5ef68901...`)
- Staging Dir: `$HOME/hf-releases/SiliGoedel-V3` (weights `siligoedel_v3.slqw` & `lora_k1_recovery.safetensors` are 100% UNTAINTED — DO NOT re-quantize or touch weights!).
- Mandatory External Writing Gate (`SOP-24`): Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`<=120L` slices) before touching `README.md`!

## Mandatory Closures (`1/1 P0 + 5/5 P1 + 8/8 P2`, `$0.00` CPU-only!)
1. **`P0-1` (`verify_siligoedel_v3.py:518-520` — Lean Header-Spoof Bypass):**
   - Strip Lean block/line comments (`/- ... -/` nested-aware, `-- ...`) and strings/chars with a proper lexer (NEVER naive `re.sub` `/-.*?-/`!), normalize Prop expressions properly, verify exact theorem name + statement match against the benchmark problem (reject `/- hdr -/\ntheorem ... : True := trivial`, `axiom`, `sorry`, `opaque`, `set_option`, `open ... in`, `import Lean*`, etc.), and verify `#print axioms` strictly `[]`!
   - Add explicit `R5` negative test replicating `/- hdr -/\ntheorem ... : True := trivial` and asserting `compiled=False` / rejected!
2. **`P1-1` (`verify_siligoedel_v3.py:237` — Missing `SHA256SUMS` Fails Open):**
   - Fail closed (non-zero exit / explicit error) if `SHA256SUMS` is missing, empty, unreadable, or missing expected release files! Add explicit `R5` test.
3. **`P1-2` (`verify_siligoedel_v3.py:244-248` — `../` Path Traversal + Symlink + Hash Oracle):**
   - Reject any relative path traversal (`..`), absolute paths, symlinks (`O_NOFOLLOW` / `is_symlink()`), and verify canonical containment inside `release_dir` before opening/hashing (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `fstat` regular-file check). Add explicit `R5` tests for `../`, symlink, and bad hash!
4. **`P1-3` (`verify_siligoedel_v3.py:1336` — `bench-3pass` Exits `0` on Gate Fail):**
   - Propagate gate failure cleanly to non-zero exit code (`rc != 0`)! Add explicit `R5` test.
5. **`P1-4` (`verify_siligoedel_v3.py:198,717` — Unvalidated Manifest Tensor Bounds/JSON):**
   - Strict JSON parsing (`object_pairs_hook` dup-key reject, `allow_nan=False`, `type(x) is int` never `bool`, strict non-negative bounds + overflow-safe `offset + nbytes <= file_size` checks!). Add explicit `R5` tests (`bool` coercion, overflow, out-of-bounds offset, NaN, duplicate keys).
6. **`P1-5` (`README.md:93` — `<=48` regs / `LDL=0/STL=0` Attribution Mismatch):**
   - Fix `README.md:93` so it NEVER claims `<=48` regs/`LDL=0/STL=0` appear verbatim in `rtx3080_8gb_3pass_nvml.json` unless verified — either attribute those SASS register checks accurately to the verified `sili-vertical` `sm_86` kernel audit (or include real measured `sass_audit` JSON if actually run on the shipped kernels) while preserving `apros` (`SOP-24`) voice & **ZERO** internal IDs/host paths/secrets!
7. **`P2-1..8`:** Read ALL 8 `P2` findings in `BLIND_AUDIT_SILIGOEDEL_V3_R1_CRITIQUES.md` and close every single one cleanly!

## Verification, Live HF Update & Clean Handoff
- Keep status banner `[PRE-AUDIT / LIVE-PREVIEW]` (R2 delta audit will flip it to `[BLINDED PASS]`).
- Resync `SHA256SUMS` cleanly across all 17 files (without modifying the 3 LFS weight files!).
- Verify `publish_hf_artifact.sh` `9/9 PASS`, `3x -I` bit-exact determinism on `verify_siligoedel_v3.py` (including ALL new `P0`/`P1` `R5` tests!), `audit-check --safety-scan --include-host-hygiene` PASS (on `README.md`, scripts, JSONs — skip raw `tokenizer.json`/`vocab.json` per Rule 11), `WEIGHTS=0` in `expedition/`, `PYCACHE=0`.
- Upload ONLY the updated non-weight files + `SHA256SUMS` to `ahrazzle/SiliGoedel-V3` via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` and verify `17/17` live HF file + SHA parity!
- Write receipt to `$HOME/Projects/expedition/scratch/SILIGOEDEL_HOTFIX_R2_RECEIPT.md` (`sha256sum`, live HF commit SHA, `1/1 P0 + 5/5 P1 + 8/8 P2` closure table).
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new live HF commit SHA, `1/1 P0 + 5/5 P1 + 8/8 P2` closure proof, `3x -I` + `R5` + `publish_hf_artifact.sh` verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
