# Worker Brief: `halo-triad-hotfix-r3` — Close Final `2/2` R2 `P1`s & `7/7` `P2`s on `wc-opti` (`CLEAR_FOR_LIVE_SPEND`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only — **DO NOT execute paid live runs**, verify `--dry-run` cleanly, `0` `chabi/*` reads, `wc-showcase#1` untouched!).

## 1. Read R2 Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R2_DEC05.md` (`sha256:b81ca72b`) via `<=120L` slices.

## 2. Close BOTH Blocking `P1`s + All `7/7` `P2`s in `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441`)
1. **Close `P1-1` (Real Live Wiring — Zero No-Op Stubs!):**
   - Inspect existing working Modal runner (`modal_round5_h200.py` or equivalent in `wc-opti`) and `halo` CLI (`halo train` / Meta launcher) READ-ONLY (`<=120L` slices).
   - Wire `modal_halo_orthtriad_h200.py` (`:261-297`) with a REAL Modal `Image` + repo mounts + `Secret` + `OrthTriad` / `PacedWhiteCircleGate` / `DyadicTwoWayStoppingGate` + actual RLVR / `HaloClient` invocation (`live_network=True` under `--live`, exact timeout & hard spend cap; `dry-run` verifies full call graph + args without hitting network!).
   - Wire `launch_meta_ft_orthtriad.py --live` to invoke the REAL `halo train` (or actual Meta FT CLI command verified via `--help` / existing working script!) with exact `--max-budget-usd 28.0` cap, verified in `--dry-run` with explicit subprocess-argv assertion test (mocking `subprocess.run` in `R5`/pytest so we prove `--live` builds the real command without executing paid spend!).
2. **Close `P1-2` (Zone-B PDF Airlock `/EmbeddedFiles`, `/EF`, NUL Bytes, `/F /Fl` Zlib Streams):**
   - Strip/reject embedded NUL bytes (`\x00`, `#00`) BEFORE & AFTER `#XX` hex-name decoding, hard-block `/EmbeddedFiles`, `/EmbeddedFile`, `/EF`, `/Filespec`, `/RichMedia`, `/XFA`, `/AcroForm`, `/ObjStm`, `/F` stream filters, AND safely bounded-inflate EVERY `stream...endstream` (zlib `max_length` cap to stop zip bombs!) + recursively re-scan inflated bytes through the full airlock (failing closed if compressed stream fails decode or exceeds bomb cap!).
   - Add explicit `R5` exploit tests reproducing ALL R2 bypass payloads (`/EmbeddedFiles`+`/EF`, `/Filter /Flate\x00Decode`, `/Flate#00Decode`, `/F /Fl` zlib-compressed `/OpenAction /JavaScript`, and zip-bomb stream) proving `100%` HARD-BLOCKED!
3. **Close all `7/7` R2 `P2`s** listed in `AUDIT_HALO_ORTHTRIAD_R2_DEC05.md`.

## 3. Re-Verify & Push (`SOP-11b`)
- Run bare `/usr/bin/python3` `3x -I` bit-exact (`>=50` `R5` controls), `pytest`, all `--dry-run` launchers `RC=0`, `aletheia audit-check --safety-scan --include-host-hygiene` (`0` leaks/host paths/asserts).
- Commit & push `wc-opti` branch `feat/orthtriad-qsi-gate-p441` via standalone `git -C ... push` command, refresh `HALO_ORTHTRIAD_LAUNCH_PLAN.md` SHA.
- Write receipt `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R3_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `wc-opti` commit SHA, P1/P2 closures, `3x -I`/`R5`/pytest/dry-run verdicts, receipt SHA) + `swarm_wait`.
