# Assignment: HALO OrthTriad + Meta Dec-9 R5 Surgical Hotfix — Close Final 5 P1s + 6 P2s (`$0.00`)

## Inputs (Read in <=120L slices)
- Full R4 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R4_DEC05.md` (`sha256: 350d3fc1...`)
- Raw R4 Auditor Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R4_CRITIQUES.md` (`sha256: 32321ffd...`)
- Target Repo: `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 34d6fc576c54...`) — verify whether `wc-spec` needs any edit (probably 0, keep `wc-spec` `38/38 []` Lean untouched unless a P2 mentions it!).

## Mandatory Surgical Closures (`5/5 P1 + 6/6 P2` — ZERO regressions, `$0.00` spent!)
1. **`P1-1` (`modal_halo_orthtriad_h200.py:207-217,383,1093`):**
   - Fix dead `HALO_READONLY_WEIGHT_CACHE` + empty RW `/opti_vol/hf_home` under `HF_HUB_OFFLINE=1`!
   - Wire concrete, tested weight resolution: if pre-cached weights exist under RO `/wc_cache`, pass the verified local snapshot path directly (or mirror symlinks/index cleanly while keeping writable `TRITON_CACHE_DIR`/`UV_CACHE_DIR`/scratch strictly on RW `/opti_vol`), AND if no local weight snapshot exists under `/wc_cache`, DO NOT force `HF_HUB_OFFLINE=1` on an empty RW `/opti_vol/hf_home` (allow controlled online Hub download into RW `/opti_vol/hf_home` with explicit preflight check!). Add explicit unit test verifying BOTH local-cache-hit AND cold-cache-download modes without crashing `from_pretrained`!
2. **`P1-2` (`orthtriad_qsi_gate.py:1147-1172`):**
   - Run `_scan_pdf_utf16_boms` (and full active-token/control-char scan!) on **uncompressed** PDF `stream...endstream` bodies as well as decompressed streams! Add explicit `R5` tests covering all 8 uncompressed stream UTF-16 BOM payloads asserting `cleared=False`.
3. **`P1-3` (`orthtriad_qsi_gate.py:929-940`):**
   - Make PDF hex-string decoding strictly **fail-closed** (`cleared=False` with explicit reason) on invalid/non-UTF-8 hex payloads (including `<AD>` and all 7 auditor repro cases)! Add explicit `R5` tests for all 7 non-UTF-8 hex cases!
4. **`P1-4` (`orthtriad_qsi_gate.py:113-116,1056-1061`):**
   - Eliminate regex backtracking ReDoS on unmatched `stream\n` completely! Replace the regex with a strict **linear $O(N)$ `bytes.find` / pointer loop** scanning `stream` / `endstream` tokens. Add an explicit `R5` timing test running the `112 KB` unmatched `stream\n` payload and asserting wall time **`< 50 ms`** (vs `33.26 s` before!) AND fail-closed `cleared=False`!
5. **`P1-5` (`launch_meta_ft_orthtriad.py:389-439`):**
   - Wrap the ENTIRE paid `Popen` child lifecycle (including `budget_spend_probe_fn()`, logging, polling, and every branch) in an airtight `try: ... finally:` that ALWAYS calls `terminate()`, waits briefly, `kill()`s if still alive, and `wait()`s so a paid child process can NEVER be orphaned on any exception! Add an explicit `R5` test where `budget_spend_probe_fn()` raises `RuntimeError` and assert the child process is terminated/reaped (`poll() is not None`)!
6. **`P2-1..6`:** Read ALL 6 `P2` findings in `BLIND_AUDIT_HALO_ORTHTRIAD_R4_CRITIQUES.md` and close every single one cleanly!

## Verification & Hard Guardrails
- **ZERO LIVE SPEND (`$0.00`)**, **ZERO `chabi/*` reads/prints/commits**, **NEVER touch `wc-showcase#1`**, **`H4` 0-Claude**.
- Run FULL verification on bare Python (`3x -I` bit-exact determinism, `unittest`, `pytest`, all new `P1-1..5` R5 controls including `<50 ms` `112 KB` ReDoS check & child-reap test, `6/6` `halo.cli --dry_run RC=0`, `torch=False`, Modal `1.7.0` import, `audit-check --safety-scan --include-host-hygiene PASS`, `SHA256SUMS` resynced).
- Commit & push cleanly on `feat/orthtriad-qsi-gate-p441` (verify clean `git status`!).
- Write receipt to `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R5_RECEIPT.md` (`sha256sum`, closure table for `5/5 P1 + 6/6 P2`).
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, `5/5 P1 + 6/6 P2` closure proof incl. ReDoS ms + test counts + `3x -I` + `audit-check`, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
