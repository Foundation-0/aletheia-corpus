# Assignment: SiliGoedel-V3 R3 Surgical Hotfix — Close Final 1 P0 + 1 P1 + 5 P2 (`$0.00`)

## Inputs (Read in <=120L slices)
- R2 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R2_DEC05.md` (`sha256: a39f8476...`)
- R2 Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R2_CRITIQUES.md`
- Staging Dir: `$HOME/hf-releases/SiliGoedel-V3` (weights untouched — `$0` CPU only!).
- Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`<=120L` slices) before editing `README.md` (`SOP-24`).

## Mandatory Closures (`1/1 P0 + 1/1 P1 + 5/5 P2`, `$0.00`)
1. **`P0-1` (`verify_siligoedel_v3.py:91-140,1047-1065,1375-1388`):**
   - Completely close the Lean `4.36.0` `#print axioms` spoof (`trace "'_...'"` + `decide +native +revert` + `f!"..."`):
     - Ban `decide +native`, `native_decide`, `bv_decide`, `trace`, `dbg_trace`, `f!`, `IO.`, `unsafe`, `implemented_by`, `extern`, `meta`, etc. in the Lean lexer/checker AND parse `#print axioms` strictly (reject ANY unexpected output lines before/during `#print axioms`, require the LAST non-empty line to match `'... does not depend on any axioms'` with zero spoofed trace lines, or verify axiom-clean directly via Lean environment check / `leanchecker`!).
     - Add explicit `R5` negative test replicating `trace "'_...'"` + `decide +native +revert` on `p5_bool_demorgan` AND `f!"..."` and asserting `compiled=False` / rejected!
2. **`P1-1` (`verify_siligoedel_v3.py:317-332,1595-1775`):**
   - Enforce exact `shape` vs `nbytes` validation in `validate_slqw4_manifest` for `D4` (`17/64`), `E8` (`33/64`), `MXFP8` (`33/32`), and all supported quantization formats (verify `851/851` real tensors in `siligoedel_v3.slqw` pass exact formula!).
   - Add explicit `R5` negative test replicating the crafted `528 B` archive (`[248320, 5120]`, `16 B`) and asserting `verified=False`!
3. **`P2-1..5`:** Close ALL 5 P2 items cleanly: dot/`onerror` (`:550`), C0/DEL (`:370`), receipt wording (`README:36,81,93` preserving `apros` voice & 0 internal IDs), silent LoRA drop (`:2021`), `7.5`/`7.25 GiB` (`:15`)!
4. **Verify & Push Live Update:**
   - Keep `[PRE-AUDIT / LIVE-PREVIEW]` banner (R3 delta audit flips to `[BLINDED PASS]`).
   - Resync `SHA256SUMS` (3 LFS weight files untouched!), verify `3x -I` (`verify`, `selftest`, `audit-lean` `4/6->2/6->3/6`), `R5` (including both new P0-1/P1-1 exploits!), `publish_hf_artifact.sh 9/9 PASS`, `audit-check --safety-scan --include-host-hygiene PASS`.
   - Upload updated non-weight files + `SHA256SUMS` to `ahrazzle/SiliGoedel-V3` (`17/17` parity!).
   - Write receipt to `$HOME/Projects/expedition/scratch/SILIGOEDEL_HOTFIX_R3_RECEIPT.md` (`sha256sum`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new live HF commit SHA, `1/1 P0 + 1/1 P1 + 5/5 P2` closure proof, `3x -I` + `R5` + `publish` verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
