# Worker Brief: `weaver-pass-103` — Hyperspheric Fold Pass `#103` (Wave-29 + Wave-30) + Rule-8 `aletheia-corpus` Archival Sync

## 0. Mandatory Profile & Strict Boundaries
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`).
- **STRICTLY CPU-ONLY (ZERO GPU, ZERO ML weight files in `expedition/` or `aletheia-corpus`, ZERO Claude).**
- **Standalone network commands (`SOP-20`):** Run `git push` / `gh` commands standalone (no `&&`/`;`/`||`/`$(...)` chaining around pushes!).
- Keep reads bounded (`rg -n`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `0` `.pyc`, `0` host-path leaks). Remember: on `AUDIT_LOG.md`, pass `--safety-max-file-bytes 33554432` and DO NOT pass `--include-host-hygiene` on legacy `AUDIT_LOG.md` `L5496`.

## 1. Mission Part A — Hyperspheric Fold Pass `#103` (`SOP-7` / `SOP-16` / `SOP-22`)
Fold ALL completed Wave-29 & Wave-30 portals, tracks, audits, and PRs cleanly into `VALUE_CAPTURE_LEDGER.json`, `UNIFIED_OPERATOR_ATLAS.md`, `UNLOCK_FRONTIER.md`, `frontier_portals.md`, `AUDIT_LOG.md`, and rebuild `epistemic_rag.sqlite` (`integrity_check=ok`, `0` WAL/SHM):
1. **Wave-29 Portals & Verified Tracks (`S237`, `S238`):**
   - Portals: `MiaAI-Lab/Inkling-2-Mini-DGX-Spark-TensorFold`, `pCwOrM/fractal-neural-synthesis` delta (`bench_01..06`), `tsotchke.net` + `eshkol.ai` + `tsotchke/eshkol` (`395` Lean 4.12.0 thms + `GeoRefine TBE` + `secmesh-pqsi/*.esk` resonance), `Foundation-0/math0` PR `#1` (`78410ae0`, `153` Lean results, all `12` open study PRs still `mergeable:true`), `Ergodex-Labs/Ramsey-6-6-result` (`R(5,6)<=81`, `R(6,6)<=144`, `RAMSEY_DUAL_V1`). Receipts: `scratch/WAVE29_ML_TENSORFOLD_FRACTAL_TSOTCHKE.md` (`e9b0c160`), `scratch/WAVE29_MATH_MATH0PR1_RAMSEY66.md` (`700e7729`).
   - **`Track S237` (`track-s237-f0-ramsey-psd`):** R2 `PASS (0C/0H/0M/4L)` (`AUDIT-S237-F0-RAMSEY-PSD-R2.md` `4fbb76cf`), `30` pure-`Init` Lean `4.36.0` `[propext, Quot.sound]` theorems, `67/67` `100%` mutation kill, independent zero-shared-code exact-$\mathbb{Q}$ verification of BOTH `R(5,6)<=81` & `R(6,6)<=144` dual-gap certificates + Law-4 McKay census boundary (Thm 4).
   - **`Track S238` (`track-s238-tbe-bf16x`):** R2 `PASS (0C/0H/0M/5L, HONEST_FALSIFICATION)` (`AUDIT-S238-TBE-BF16X-R2.md` `641a84c8`), `0` bit diffs across `530` real BF16 tensors, architectural complementarity (`TBE` `2.2833x` Gemma-4 / `1.5037x` Qwen vs `bf16x` `1.3041x` Inkling/Qwen), honest `sm_86` `0.675x` bandwidth-wall falsification.
   - **4/4 Wave-29 PRs (`51/51` CI+CodeQL GREEN, `scratch/PR_WAVE29_RECEIPT.md` `851d2d67`):** `Foundation-0/aletheia#141` (`15/15`), `Foundation-0/continuum#28` (`23/23`), `Foundation-0/quotient-lp-bounds#14` (`7/7`), `Moissanite-Labs/siliquant#136` (`6/6`).
2. **Wave-30 Portals & Verified Tracks (`S239`, `S240`):**
   - Portals: `0thernes/unsolved-problems-mega-atlas` (`Apache-2.0+CC-BY-4.0`, `2k` probs, `ADR-0002` biconnected graph), `0thernes/erdos-142-atlas` (`MIT`, `4N/7` Sherali-Adams), `0thernes/unsolved-mathematics`, `0thernes/unsolved-black-hole-problems` (PROPRIETARY blocked!), `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB` (`inkling2-split-v2`, `3.88GB RAM + 5.60GB flash`). Receipt: `scratch/WAVE30_0THERNES_MAPS_INKLING_LAMQ.md` (`11d6b65f`).
   - **`Track S239` (`track-s239-f0-atlas-sa`):** R3 `PASS (0C/0H/0M/4L)` (`AUDIT-S239-F0-ATLAS-SA-R3.md` `2b6eb9b6`), `49` pure-`Init` Lean `4.36.0` `[propext, Quot.sound]` theorems (incl. zero-assumption kernel-checked `sa_tree_soundness` & `sa1_bound_N11/N12/N14`), `44/44` `100%` mutation kill, iterative Tarjan biconnectivity + retraction monotonicity.
   - **3/3 Wave-30 `Foundation-0` PRs (`40/40` CI+CodeQL GREEN, `scratch/PR_F0_S239_RECEIPT.md` `cf443cdf`):** `Foundation-0/aletheia#142` (`15/15`), `Foundation-0/cave-expedition#37` (`16/16`), `Foundation-0/quotient-lp-bounds#15` (`9/9`).
   - **`Track S240` (`track-s240-silqing-lamq`):** R2 `PASS WITH FINDINGS (0C/0H/1M/9L, HONEST_PARTIAL_KILL_GATE_DISCLOSURE)` (`AUDIT-S240-SILQING-LAMQ-R2.md` `9b333d5a`): `30.76%` smaller footprint (`8.318 GB` vs `12.013 GB`) + Passkey `40/40`, causal `+0.0648` GSM8K reasoning win over matched-byte inverted null (`1.5339` vs `1.5987`), while `2-bit L0..L5` hurts WT2 (`+0.2104` vs `Silqing-2.0`), transparently logging `protocol_deviations` & `R2-M1` (`--finalize-from-cache` provenance).

## 2. Mission Part B — Rule-8 Secret-Scrubbed Archival Sync to `Foundation-0/aletheia-corpus#1` (`SOP-8`)
Run the secret-scrubbed corpus compiler cleanly (`3x -I --verify-only`, `sha256sum -c SHA256SUMS` `100%` OK, `SECRET_SCRUB_RECEIPT.json` `0` live secrets / `WEIGHTS=0`, `FF_ANCESTOR_OK`), commit with `git commit -s`, and push strict-FF standalone (`git -C <dir> push origin corpus/bulk-initial-import`) to `Foundation-0/aletheia-corpus#1`!

## 3. Handoff
Confirm `0` `.pyc`, `0` `-wal`/`-shm`, `aletheia audit-check` PASS on updated files, and close with `post_message` (`<=8L / <=1,500 B` `[done]` with `VCL` version/track count, `ATLAS` section, `epistemic_rag.sqlite` counts/SHA, and `aletheia-corpus` commit SHA + `SHA256SUMS` + `0` secrets) + `swarm_wait` in the same final turn.
