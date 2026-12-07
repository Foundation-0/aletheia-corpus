# Assignment: HALO OrthTriad + Meta Dec-9 R4 Hotfix — Close ALL 5 P1s & 6 P2s for Pre-Spend Clearance

## Inputs (Read in <=120L slices)
- Full R3 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R3_DEC05.md` (`sha256: 1ac89b44...`)
- Raw R3 Auditor Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R3_CRITIQUES.md` (`sha256: 57b3dabe...`)
- Target Repos:
  - `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ d18c3e7193ff...`)
  - `$HOME/Projects/expedition/repos/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 1cc83218478b...`)

## Mandatory Closures (`5/5` P1s + `6/6` P2s — ZERO regressions, `$0.00` spent!)
1. **`P1-1` (`launch_meta_ft_orthtriad.py:217` vs `halo/cli.py:307` `os.chdir(root)`):**
   - Inspect `halo/cli.py` around line 307 to see exact working-directory & dataset-path semantics!
   - Resolve ALL config/dataset/output paths to canonical absolute paths (or paths verified relative to `halo`'s `root`) BEFORE invoking `halo launch`, and add an explicit unit test simulating `os.chdir(root)` so relative-path breakage is impossible!
2. **`P1-2` (`modal_halo_orthtriad_h200.py:754,766` read-only `/wc_cache` + corpus/Gemma-4 keys):**
   - Never point writable `TRITON_CACHE_DIR` / `UV_CACHE_DIR` / `HF_HOME` / `HF_HUB_CACHE` onto a `.read_only()` Modal volume mount! Put writable caches on a writable volume or `/tmp/...` (separate from any read-only mount), and wire/verify ALL required corpus & Gemma-4 keys/configs cleanly. Add explicit unit test asserting zero writable env vars point at any `.read_only()` mount!
3. **`P1-3` (`modal_halo_orthtriad_h200.py:536-603` ungated `halo launch` + post-hoc synthetic arrays + unread `HALO_MAX_BUDGET_USD`):**
   - Enforce `OrthTriad` / `DyadicTwoWayStoppingGate` / `ZoneAirlockGate` AND hard `HALO_MAX_BUDGET_USD` budget-cap gating **BEFORE** invoking `halo launch` (and on REAL data/configs, NEVER post-hoc synthetic arrays!). Verify in tests that exceeding `HALO_MAX_BUDGET_USD` or failing pre-launch gate aborts BEFORE `halo launch` is ever called!
4. **`P1-4` (UNANIMOUS Airlock DoS — `orthtriad_qsi_gate.py:760-856`):**
   - Enforce BOTH per-stream limit AND cumulative **total decompressed byte budget** + **total stream count cap** across ALL recursive depths (e.g., total <= 2 MiB across all streams/depths, max_streams <= 16, fail-closed `cleared=False` with explicit reason if exceeded!). Add exact `R5` negative test replicating the `121 B -> 5 MiB` depth-4 bomb and asserting fast (`<50 ms`) fail-closed `cleared=False`!
5. **`P1-5` (Airlock Encoding Bypass — `orthtriad_qsi_gate.py:115,720-758,830`):**
   - Block/normalize spaced hex UTF-16 (`<F E F F ...>`), octal escape sequences (`(\376\377...)` in PDF literal strings), and scan `unused_tail` / trailing bytes after `%%EOF` or compressed streams for bidi controls (`U+202E`, `Cf`) and ANSI/ESC (`\x1b`, `Cc`). Add explicit `R5` negative tests for EVERY ONE of these bypasses!
6. **`P2-1..6`:** Read ALL 6 `P2` items in `BLIND_AUDIT_HALO_ORTHTRIAD_R3_CRITIQUES.md` and close every single one cleanly!

## Verification & Hard Guardrails
- **ZERO LIVE SPEND (`$0.00`)**, **ZERO `chabi/*` reads/prints/commits**, **NEVER touch `wc-showcase#1`**, **`H4` 0-Claude**.
- Run FULL verification on bare Python (`3x -I` bit-exact determinism, `unittest`, `pytest`, `R5` controls including all new P1-1..5 tests, `torch=False` lazy check, `38/38 []` Lean `4.36.0` + `4/4` `leanchecker --fresh` if `wc-spec` touched, `audit-check --safety-scan PASS`).
- Commit & push cleanly on `feat/orthtriad-qsi-gate-p441` (and `wc-spec` branch if touched), verify `git status` clean!
- Write receipt to `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R4_RECEIPT.md` (`sha256sum`, exact `P1-1..5` + `P2-1..6` closure table + test proof).
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA(s), `5/5 P1 + 6/6 P2` closure summary, test/3x-I/audit-check verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
