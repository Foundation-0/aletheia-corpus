# Brief: Cross-Portal Synthesis, Ledger Capture & Corpus Pass #112

**Role:** Portal Synthesizer & Corpus Archivist (`portal-synthesizer`)
**Inputs (read with `<=120L` slices):**
- `$HOME/Projects/expedition/scratch/PORTAL_GRAPHIC_EXCAVATION.md` (sha256 `4b6efd266cb0`)
- `$HOME/Projects/expedition/scratch/INTERPOSE_GRAPHIC.json`
- `$HOME/Projects/expedition/scratch/PORTAL_2612_03144_EXCAVATION.md` (sha256 `fac21e6fd13a`)
- `$HOME/Projects/expedition/scratch/INTERPOSE_2612_03144.json`
- `$HOME/Projects/expedition/scratch/PORTAL_ERDOS561_EXCAVATION.md` (sha256 `636422de1092`)
- `$HOME/Projects/expedition/scratch/INTERPOSE_ERDOS561.json`
- Reference for corpus sync recipe (slice `<=60L`): `$HOME/Projects/expedition/scratch/WAVE2_SHIP_CORPUS_PASS111_RECEIPT.md`

## Objectives (SOP-7, SOP-8, SOP-12, SOP-16, SOP-19, SOP-22, SOP-23)
1. **Cross-Portal Exact-Operator Convergence Matrix (`scratch/PORTALS_DEC04_SYNTHESIS.md`):**
   - Synthesize all 3 portals (`P415` `terrorproforma/GraPHIC`, `P416` `arXiv:2612.03144v1`, `P417` `rleshner/erdos-561`) side by side.
   - Check pairwise cross-portal resonances AND resonances against our active tracks (`HALO Dec-13` incl. benign `L20` `signed_cone_cos` anomaly in `EXP-HALO-LOOM-CREATIVE-PRIME`, `Blackwell sm_120` / `holoemit#3`, `Meta Dec-9` `ft-meta`, `Pure-Init Lean 4.36.0` `math0`/`incentre`/`bayt-al-hikma`, `Aletheia` verifier/audit tooling, `OptiFab`, `gfq-codes`).
   - Strictly enforce Law 5 (`OWN_TERMS_FIRST`, zero vocabulary smuggling): clearly separate **verified exact-operator transfers** from **Law-5 false-bridge rejects**.
   - Rank top actionable next strikes by `EV / cost` across:
     - **Tier 0 (`$0` local CPU / Pure-`Init` Lean `4.36.0`):** `EXP-G1` (ECsim+`B_theta` Pure-`Init` Lean `4.36.0` + HALO `XT-10`), `EXP-P386-A/B` (Prop 5.1 + Lem 4.1 Pure-`Init` Lean `4.36.0` + `k=1..5` quadrature sharpness), `EXP-ERDOS561-PUREINIT` (Tier-1 Pure-`Init` `4.36.0` upper bound + Ferrers + derandomized domination + `Gap2OverflowArithmetic` `1227<1239`), `EXP-GAUGESHADOW-WM-DNU` (test whether Crouzeix-Palencia `W(M)` / local `GL(n)` single-place ratio `d_nu` fixes benign `L20` `signed_cone_cos`!).
     - **Tier 2 Cloud (`Brev $89.72`, `Meta $93.37` expiring Dec 9):** `EXP-G2` (`sm_120` NVRTC JIT + `O(log|G|)` `int64` warp-agg fused with `bent_4`/`holoemit`).
     - **`SOP-23` Upstream Contributions:** `GraPHIC` (MIT, 5 clean PRs: Darwin `B_theta` warning/fix, Crouzeix-Palencia `1+sqrt(2)` fix, etc.), `rleshner/erdos-561` (MIT, green CI verification of refactored HEAD `db0a8793c1` + Pure-`Init` cert), polite v2 errata to Olga Holtz (`arXiv:2612.03144v1` phantom `\embedfile` supplement & Thm-B rank debt).
     - **SOP-10 Sibling Queue:** `terrorproforma/maths`, `terrorproforma/SpacePDHCG`, `rleshner/three-check-qutrit-codes`, `rleshner/erdos-51`, `rleshner/graph-state-false-approvals`, `nasqret/riemann-rev`.
2. **Update Persistent Disk Ledgers (`SOP-7` — inspect tails `<=40L` first, preserve existing numbering/format cleanly):**
   - Append `P415`–`P417` + sibling portal pointers to `$HOME/Projects/expedition/cartography/frontier_portals.md`.
   - Append the ranked falsifiable experiment cards (with explicit controls & kill gates) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Append timestamped Turn-0 ingestion & audit catch receipt (with SHA-256s, Law-4 `N0` tags) to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. **Run `SOP-8` Corpus Sync (`Foundation-0/aletheia-corpus` Pass `#112`):**
   - Follow the exact verified compiler/sync recipe used in Pass `#111` (`WAVE2_SHIP_CORPUS_PASS111_RECEIPT.md`): secret-scrubbed compiler, `3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets, `0` conflicts, push to `corpus/bulk-initial-import` (do NOT touch PR `#2`!).
   - Remember: standalone `git -C <dir> push ...` if needed (no chaining `&&` on network push).
   - Write receipt to `$HOME/Projects/expedition/scratch/CORPUS_PASS112_RECEIPT.md`.
4. **Run quick sanity check:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose` (just verify health stayed `>=95.0` and ledgers are valid; keep stdout bounded).

## Constraints
- Stay `<250K` context (`<=120L` slices, never `StartLine=None` on large ledgers — inspect tail lines only!).
- Zero secrets, zero local host paths in public-facing text, zero GPU touch (`K-06`).
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with `PORTALS_DEC04_SYNTHESIS.md` SHA-256, updated ledger SHA-256s, corpus Pass `#112` commit SHA, diagnose health, and top 3 recommended next moves) AND `swarm_wait(since=6261)` in the same turn.
