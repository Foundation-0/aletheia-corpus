# Assignment: HALO OrthTriad + Meta Dec-9 R6 Final 2-P1 Surgical Hotfix (`$0.00`)

## Inputs (Read in <=120L slices)
- R5 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R5_DEC05.md` (`sha256: bb290309...`)
- Repo: `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 1b47eb9f350eb9c1...`; keep `wc-spec @ 933cfab0` untouched!).

## Mandatory Final Closures (`2/2 P1 + 4/4 P2` — ZERO regressions, `$0.00` spent!)
1. **`P1-1` (`orthtriad_qsi_gate.py:818-830,1170-1283`):**
   - Fix `b"".join(outer_chunks)` -> `b"\n".join(outer_chunks)` AND handle PDF `% ...` comments cleanly so `% stream\n` cannot splice onto post-`endstream` objects!
   - Add explicit `R5` tests for ALL 7 repro payloads (`(\057JavaScript)`, `(\342\200\256EVIL)`, `(\033[31m)`, `(SAFE\000)`, etc. spliced via `% stream\n`) asserting `cleared=False`!
2. **`P1-2` (`launch_meta_ft_orthtriad.py:87,461-482,553-732`):**
   - Fix live spend probe so it:
     - Polls `credit_summary` at a sane **`30s` throttle** (NEVER `4 Hz` / `241` req/min!)
     - Uses **3-strike transient-error tolerance** (not 1-strike kill on a single network hiccup!)
     - Tracks **run delta spend** against the `$28` cap (`delta_spend <= max_budget_usd`) separately from the overall pool balance (never conflating `$500` pool with `$28` cap!)
     - Reads the correct Meta key (`chabi/meta.txt` / Meta env) cleanly rather than reading `chabi/halo.txt` first!
   - Add explicit `R5` unit tests verifying 30s throttle, 3-strike tolerance (2 errors survive, 3rd kills cleanly via `killpg`), delta-vs-pool math, and key resolution!
3. **`P2-1..4`:** Close all 4 P2s cleanly (`local model_revision` in `modal:608`, `pytorch_model.bin.index`/`refs/main` `..` validation in `:288,307,338`, cold `HF_TOKEN` propagation, `halo_client.py:536`).
4. **Verify & Push:**
   - **ZERO LIVE SPEND (`$0.00`)**, **0 `chabi/*` reads/prints/commits**, **`wc-showcase#1` untouched**, **`H4` 0-Claude**.
   - Full bare Python `3x -I` bit-exact determinism, `unittest`, `pytest`, all new `R5` controls, `6/6` `halo.cli --dry_run RC=0`, `38/38 []` Lean `--check`, `torch=False`, Modal `1.7.0`, `SHA256SUMS`, `audit-check --safety-scan --include-host-hygiene PASS`.
   - Commit & push cleanly on `feat/orthtriad-qsi-gate-p441`, verify `git status` clean.
   - Write receipt to `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R6_RECEIPT.md` (`sha256sum`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, `2/2 P1 + 4/4 P2` closure proof, test/3x-I/audit verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
