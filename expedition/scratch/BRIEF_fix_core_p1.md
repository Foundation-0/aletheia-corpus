# Brief: Fix 2 Tiny P1 Findings in Wave B Core (`siliquant` & `math0`) — Upgrade `CONDITIONAL_PASS -> PASS` (ZERO PUSH!)

## Mission
Fix the exact 2 `P1` findings from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_CORE_DEC04.md` so ALL 4 Wave B P0 public core repos are `0 P0 | 0 P1`:
1. **`siliquant` (`feat/beehive-e8-bw16-posttrain-kn @ 4236e002`):** Fix `_scalar_z1_quantize_row` so scalar `ℤ¹` baseline uses exact `4/16` (not `3/15`) levels matching docs/claims, update reported `E₈+H64` gain vs true `4/16` `ℤ¹` (verified `-14.9%/-11.7%`), and add an explicit unit check verifying exact cardinality `4` (2-bit) and `16` (4-bit) unique quantizer levels!
2. **`math0` (`feat/quasimetric-holonomy-universal-jerk @ 3b3490f9`):** Update `VerifyAxioms.lean` (and its verifier check) so ALL **`127/127`** declarations (including all `76` `ZeroAxiomInt.*` decls, NOT just `>=45` lines!) are explicitly checked with `#print axioms` (`literal []`) and verified via live `lake build` + `leanchecker --fresh RC=0` + `--lean-audit PASS`!
3. **(Do NOT touch `silitrain` — already `3/3` unanimous PASS! Check `AUDIT_WAVE_B_CORE_DEC04.md` for `silikernels`'s optional `>2^122` clamp dissent and ONLY patch `silikernels` if trivial & clean; otherwise leave `silikernels` untouched at `PASS`!)**

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake` cleaned from git tree!**
- Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exact + `leanchecker --fresh RC=0` + `audit-check --safety-scan --include-host-hygiene PASS` on every touched file!
- Commit cleanly on the existing staged branches (`feat/beehive-e8-bw16-posttrain-kn`, `feat/quasimetric-holonomy-universal-jerk`) and write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_CORE_P1_FIX_RECEIPT.md`.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, and new commit SHAs, then call `swarm_wait`.
