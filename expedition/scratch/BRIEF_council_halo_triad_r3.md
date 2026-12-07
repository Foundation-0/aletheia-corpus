# Assignment: R3 Delta Blinded Pre-Spend Audit — HALO OrthTriad + Meta Dec-9 Launch (`wc-opti` + `wc-spec`)

## Scope & Target Commits
- **Repo 1 (`wc-opti`):** `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ d18c3e7193ff130e21d2d0cc279f700c7f75b543`)
- **Repo 2 (`wc-spec`):** `$HOME/Projects/expedition/repos/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 1cc83218478bf1d1881efdcb612b6b1977aeefa0`)
- **Hotfix Receipt to Verify:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R3_RECEIPT.md` (`sha256: 52e742be...`)
- **Prior R2 Audit Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R2_CRITIQUES.md` (verify `2/2` R2 P1s and `7/7` R2 P2s are truly CLOSED with ZERO regressions!)

## Hard Rules (`SOP-11`, `H4`, `profiles/council-router.md`)
1. **ZERO LIVE SPEND (`$0.00`)** — do NOT run `--live`, do NOT hit Modal/Meta/HALO paid APIs, do NOT touch `chabi/*` secret values, and do NOT touch `wc-showcase#1`.
2. **HARD `H4` ZERO CLAUDE:** Use strictly non-Claude native external CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
   - Auditor 1: `qwen` CLI -> `qwen4-max` (`--max-session-turns 36 --max-wall-time 900`, instruct `<=500L` slices)
   - Auditor 2: `$HOME/.local/bin/vibe` CLI -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash)
   - Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (`<=120L` slices) before invoking CLIs.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts! Neutral file-based blinded delta audit prompts only.
3. **Single Ephemeral Snapshot:**
   - Stage clean read-only snapshot of changed/relevant `wc-opti` + `wc-spec` files into `$HOME/.cache/aletheia-snaps/halo_triad_r3_audit/` (strip `.git` and any secrets/caches; NEVER copy `chabi/*`).
   - Run both external auditors independently against the snapshot focusing on:
     - `P1-1`: Real Modal `Image` (`hopper-1.3.0`) + mounts + volumes + `Secret` + timeouts + `HaloClient(live_network=True)` + `halo launch grpo/offline`, and `launch_meta_ft_orthtriad.py --live` invoking real `halo launch <method> <cfg>` with hard `$28` cap (no stub/no-op/broken CLI args/wrong env var names/missing teardown!).
     - `P1-2`: `ZoneAirlockGate` PDF/stream defense (`/EmbeddedFiles`, `/EF`, `/Filespec`, `/AcroForm`, `/ObjStm`, NUL/`#00` pre/post `#XX`, `/F`/`/Fl`/`/FlateDecode`, `1 MiB` zip-bomb bounded zlib recursive re-scan) — hunt aggressively for ANY remaining bypass or DoS vector!
     - `P2-1..7` closures + Lean `38/38 []` + `leanchecker --fresh` + exact-`Q` Student-`t^2` + `H4` enforcement + `audit-check` hygiene.
   - Post-verdict: `chmod -R u+w` snapshot, delete completely, `rmdir` parent if empty, verify `SNAP_GONE=1`.
4. **Host CPU/Lean Independent Verification (`$0`):**
   - Independently confirm `3x -I` bit-exact determinism on bare Python for runtime/staging/check scripts, `pytest` suites, `38/38 []` Lean `4.36.0` + `4/4` `leanchecker --fresh`, `audit-check --safety-scan PASS` (`0` secrets, `0` host-path leaks), and `git status` clean.
5. **Verdict, Reports & Clean Handoff:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R3_DEC05.md` and raw auditor critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R3_CRITIQUES.md` (verify both pass `audit-check --safety-scan`).
   - Append concise verdict entry cleanly to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Verdict must be explicitly **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH blinded auditors + host verification; otherwise **`BLOCK_SPEND`** with exact `P0`/`P1` file:line findings.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` counts per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
