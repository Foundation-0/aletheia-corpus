# Brief: Atomic Portal Ledger Merge — Dec-05 Wave-2 (`portal-ledger-sync2`)

## Mission
Atomically merge BOTH Dec-05 Wave-2 portal dossiers & DAGs (`12` URLs) into the expedition ledgers per SOP-7, SOP-12, SOP-18, SOP-19, and SOP-23, keeping `@coordinator` thin and verifying `aletheia diagnose == HEALTHY 100.0`.

## Inputs (Read-Only)
1. `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_MS.md` (`sha256:0890b36a4a01e358c7b66a73ec07d05b2c1d1246ead7e8bdffd99e117be605de`)
2. `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_MS.json` (`sha256:e551433f30ae8eb72ee1dc61a2ca67b0cf039dafdad4e37e999ffa1dacd7eeb5`)
3. `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_WT.md` (`sha256:3f0509001514d4aa6cc9980f2a5195dbdb886db74a3061dbab16b8b22356bde9`)
4. `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_WT.json` (`sha256:35242a451726feef24d7a3112c81fbc2a22cffffb971519c80355a2e3a6ffca6`)

## Required Updates (Append Cleanly — NEVER Truncate Existing History!)
1. **`$HOME/Projects/expedition/cartography/frontier_portals.md`**:
   - Append structured Dec-05 Wave-2 Portal section (`P508+`) logging all 12 URLs, license & security quarantine boundaries (**SECURITY REJECT & QUARANTINE `antigravity-supermemory`** due to `license:null`, PR#3 raw `transcript_full.jsonl` exfiltration bypassing redaction, `baseUrl` bearer key hijack, `~/.gemini` mutation; **Apple ZERO-COPY clean-room-only** on `dStreamer`; **AGPL/FSL quarantine** on `cuabot`), `SOP-9/10/18/19/16` interposition hits (including `HistoConceptBench` `PR<6` <-> `transverse-interp` `PR=3.02`, `Latent Merger` SVD == `W2`-refuted `UnanchoredSum-SVD`, `deleting-weights` `<0.05%` gate masks, `Chantless` `2.50 bpw` lacking `Had.16.3`/`Feistel`/`3bK2bV`, `dStreamer` GDN/Mamba obstruction).
2. **`$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`**:
   - Append EV-ranked falsifiable tracks from both dossiers with explicit Stage-1 kill gates, matched nulls, and license guardrails:
     - `EXP-CHANTLESS-SILIQUANT-FEISTEL-BRAID` (`EV=27/1`: `Chantless S1` + `SiliQuant Had.16.3 / 3bK2bV / Feistel Trellis`)
     - `EXP-ORTHNULL-SVD-DELETING-WEIGHTS-GATE` (`EV=24/1`: Devin `W2 OrthNull-SVD` + `deleting-weights` `MIT` `2611.10866` `<0.05%` gate mask)
     - `EXP-DSTREAMER-CLEANROOM-MLA-ADAPTER` (`EV=20/1`, Apple ZERO-COPY clean-room only: MLA-only draft KV vs `uzu`)
     - `EXP-HISTOCONCEPTBENCH-PR-CONVERGENCE` (`transverse-interp` `PR=3.02` vs `HistoConceptBench` `PR<6` `Margin@10<0`)
     - `EXP-AION-23B-SILIQUANT-QAT-TARGET` (`microsoft/Aion-1.0-Instruct-2.3B` `7` YaRN/`21` SWA + QK-norm eval target)
3. **`$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`**:
   - Append staged `SOP-23` candidates (ZERO external pushes/PRs!):
     - `DeusExperiments/chantless` (`Apache-2.0`): `learn.py:1498` (`shexp`), `pipeline.py:1714` (`gen_base_ref`), `PR#18` `gptq`.
     - `microsoft/Sico`: `sico_gui.py` + `skill/service.py` bugs from MS dossier.
     - `apple/dStreamer` (issue/bug note only — Apple ZERO-COPY license): `accept.py:62` (`tok-0 cdf`), `decode_spec.py:358` (EOS crash), `train_rlvr.py` (`Alg.2 drift`).
     - Quarantine notes on `antigravity-supermemory` (security reject) & `cuabot` (AGPL/FSL).
4. **`$HOME/Projects/expedition/verification/AUDIT_LOG.md`** (tail-append only — NEVER read full file!):
   - Append concise timestamped `SOP-12` Preregistration Amendment (`AUDIT-508-DEC05-PORTAL-W2-SYNC`) recording exact SHA-256 digests of both dossiers & DAGs + security quarantine of `antigravity-supermemory`.

## Verification & Exit
- Run:
  `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia diagnose "$HOME/Projects/expedition/cartography/frontier_portals.md" "$HOME/Projects/expedition/verification/AUDIT_LOG.md"`
  and confirm `HEALTHY 100.0` (`alerts=0`, `warnings=0`).
- Verify `0` new literal `[REDACTED_SECRET:unix_home_path]` leaks.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]` with updated ledger SHA-256s + `diagnose` verdict) + `swarm_wait(since=<head>, mentions_only=True)`.
