# Assignment: HALO OrthTriad + Meta Dec-9 R7 Final ~10-Line Hotfix (`$0.00`, Secret-Domain Isolation + `paren_depth`)

## Inputs (`<=120L` slices)
- R6 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R6_DEC05.md` (`sha256: cf1a0b19...`)
- Repo: `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 8d25020bc645...`; keep `wc-spec @ d3b9e217` untouched!).

## Mandatory Final Closures (`2/2 P1 + 5/5 P2` — ZERO regressions, `$0.00` spent!)
1. **`P1-1` (`orthtriad_qsi_gate.py:1029-1035`):**
   - Track `paren_depth` properly (handling `\\(` and `\\)` escapes!) in the linear `stream`/`endstream` scanner and skip any `stream`/`endstream` keywords while `paren_depth > 0` inside PDF literal strings `(...)`!
   - Add explicit `R5` tests for ALL `8/8` repro payloads (`stream\n<PAYLOAD> endstream` inside PDF `(...)` with RLO/ESC/NUL/UTF-16/`/JavaScript`) asserting `cleared=False`!
2. **`P1-2` (`launch_meta_ft_orthtriad.py:463-547,824-841` — CRITICAL SECRET-DOMAIN ISOLATION!):**
   - **NEVER pass `META_API_KEY` or `chabi/meta.txt` (`LLM|...`) into `HaloClient` or send it to `us.whitecircle.com`!**
   - Enforce strict domain isolation:
     - `HaloClient` (`us.whitecircle.com`) ONLY accepts `WHITECIRCLE_API_KEY` / `HALO_API_KEY` (`chabi/halo.txt`) and explicitly REJECTS any key starting with `LLM|` (fail-closed `ValueError("META_KEY_REJECTED_FOR_HALO_CLIENT")`)!
     - In `launch_meta_ft_orthtriad.py`: Meta FT billing runs on Meta (`META_API_KEY` -> Meta FT API, NEVER `us.whitecircle.com`), while White Circle HALO judge/pool queries ONLY run if `WHITECIRCLE_API_KEY` (`chabi/halo.txt`) is explicitly configured for HALO! Enforce the `$28` Meta run cap via local step/token/wall-clock cost ceiling + optional Meta-only billing check (NEVER sending `META_API_KEY` to `HaloClient`!).
   - Add explicit `R5` negative tests asserting: (a) passing a fake `LLM|test` key to `HaloClient` raises fail-closed immediately without making any HTTP call, (b) `launch_meta_ft_orthtriad.py` NEVER passes `META_API_KEY` to `HaloClient` even when `WHITECIRCLE_API_KEY` is unset or set!
3. **`P2-1..5`:** Read ALL 5 `P2` items in `AUDIT_HALO_ORTHTRIAD_R6_DEC05.md` and close every single one cleanly!
4. **Verify & Push:**
   - **ZERO LIVE SPEND (`$0.00`)**, **0 `chabi/*` reads/prints/commits**, **`wc-showcase#1` untouched**, **`H4` 0-Claude**.
   - Full bare Python `3x -I`, `unittest`, `pytest`, all new `R5` controls (`8/8` `paren_depth` + `LLM|` domain isolation), `6/6` `halo.cli --dry_run RC=0`, `38/38 []` Lean `--check`, `torch=False`, Modal `1.7.0`, `SHA256SUMS`, `audit-check --safety-scan --include-host-hygiene PASS`.
   - Commit & push cleanly on `feat/orthtriad-qsi-gate-p441`, verify clean `git status`.
   - Write receipt `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R7_RECEIPT.md` (`sha256sum`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, `2/2 P1 + 5/5 P2` closure proof, test/3x-I/audit verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
