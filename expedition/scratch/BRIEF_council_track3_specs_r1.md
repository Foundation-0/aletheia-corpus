# Worker Brief: `council-track3-specs-r1` — Blinded 2-Arch Non-Claude Audit of `Foundation-0/aletheia-frontier-specs` (`SOP-11b`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-14`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, `SNAP_GONE=1`).

## Target
- Private repo **`Foundation-0/aletheia-frontier-specs`** (`main @ 812ab85c3b11517555225f6391f697217a2f4493`, local checkout `$HOME/Projects/expedition/repos/aletheia-frontier-specs/`, receipt `scratch/TRACK3_FRONTIER_SPECS_RECEIPT.md` `sha256:033256e1`).

## 1. Snapshot & Mechanical Verification
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/track3_specs_r1_audit/` (`PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Independently verify:
  - `lean/`: `lake build` (`0` warnings), `leanchecker --fresh RC=0`, `38/38` literal `[]` axioms, `aletheia audit-check --lean-audit`.
  - `scripts/verify_specs_exact_q.py`: `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`), `13/13` `R5`, `0` floats/`ast.Div`/asserts.
  - `specs/` & `README.md`: `0` internal IDs (`Track S*`/`KG-*`/`SOP-*`/`AUDIT-*`/`#64xx`), `0` host paths, `0` secrets, `0` `Bend2` code, exact numerical parity with verified expedition receipts (`h>=4` `99.95%/98.87%` analytically verified, `14.6->1.0`, `+65.67 pp`, `58->59` cards, honest kills clearly stated!).

## 2. Blinded 2-Architecture Non-Claude Panel (`H4`: ZERO Claude!)
- Run BOTH external CLIs via `scripts/ext_worker_run.py` (clean prompts — **0 model/vendor/tier/CLI names!**):
  1. **`qwen` CLI (`qwen4-max`)** (`--max-session-turns 36 --max-wall-time 900`, `<=500L` slices)
  2. **`vibe` CLI (`mistral-large-4-0`)** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)

## 3. Report & Conditional `[BLINDED PASS]` Comment
- Write report `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK3_SPECS_R1_DEC05.md` + critiques `scratch/BLIND_AUDIT_TRACK3_SPECS_R1_CRITIQUES.md` (`aletheia audit-check PASS`).
- **IF `0 P0 | 0 P1` (`PASS`):** Post `[BLINDED PASS]` comment on `Foundation-0/aletheia-frontier-specs#1` (keep repo **private** until PI approves opening public!).
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `P0|P1|P2`, key findings or `#1` comment URL, report SHA) + `swarm_wait`.
