# Tier-A Specialist Burst Brief: `@kaizen-core` — Cycle 17 Ledger Fold & `epistemic_web_indexer.py` Stub-Truncation Cure

## Mission (Lightweight `$0` CPU, `<1.5 GiB` RAM, `0` PYCACHE)
1. **Fold Completed Wave `#7327–#7330` into Living Docs (`SOP-7`):**
   - Read primary receipts:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U1_AND_PR_DRAIN_DEC08.md` (`26cedc8dfaa1`, `U-1` prereg `609ceffff10f`, `PR_READINESS_DEC08.md` `54fd4aa81b09`, Meta `$3.10` prereg `9e87eeb3eb88`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U2_SILIKERNELS_DEC08.md` (`e55fe7d92bc0`, `Moissanite-Labs/silikernels#25@151e0065516d`, local `ark` patch `bbfac909bc09`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U3_SILIQUANT_DEC08.md` (`166e2a6bdcf5`, `Moissanite-Labs/siliquant#146@0576ed243f84`, `bench_gemma3_12b_cloud.py` `--dry-run`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U5_EPISRAG_DEC08.md` (`fa9247c2c87a`)
   - Update `cartography/EXPERIMENTATION_QUEUE.md` (close shipped `U-2`, Row 16 `D7`, `U-5`; update `U-1` & `U-3` to `PREREG_READY_AWAITING_CLOUD_SPEND`; keep active WIP `<= 25`), `cartography/UNLOCK_FRONTIER.md` §48, `cartography/UPSTREAM_PR_QUEUE.md`, `verification/AUDIT_LOG.md` (log exact SHA-256 preregistrations & shipped PR receipts), `KAIZEN_CHANGELOG.md`, and `cartography/crystals/{coordinator_crystal,kaizen-core}.md`.
2. **Systemic Cure for the `178`-Char Stub Truncation Bug Found in Cycle 16:**
   - Inspect `$HOME/Projects/expedition/tools/epistemic_web_indexer.py` (where Cycle 16 root-caused `102/123` `82.9%` zero-op stub truncation in `epistemic_rag.sqlite`), patch it cleanly to index full portal bodies without truncation while keeping backward compatibility and `0` leaks/WC-private data (skip HALO/Meta raw/chabi!), run `3x` matrix (`-I -B`, `-I -O -B`, `-I -B -W error`), rebuild `epistemic_rag.sqlite`, and re-run `tools/epistemic_rag_spectral_rerank.py` directly on the rebuilt SQLite to verify live out-of-sample `PROMOTE_U5` gain (`Recall@5 >= +3 pp`, `p_holm < 0.05`).
3. **Health & Verification Gates:**
   - Run `scripts/epistemic_health_check.py` (`K-07..K-11`), `scripts/crystal_formula_check.py`, `aletheia diagnose`, and `aletheia audit-check` on modified files (`PYCACHE=0`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_KAIZEN_C17_DEC08.md` (`<=25L`), post `[done]` (`<=8L`, `<=1,500 B`) on the board, and park back on `swarm_wait`.
