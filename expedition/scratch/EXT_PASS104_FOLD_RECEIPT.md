# EXT Pass #104 Fold Receipt (2026-12-01, single-agent, CPU-only, NO git push)

## Folded ledgers (SHA-256)
- `cartography/frontier_portals.md` `96fe95122cf3df5e`
- `cartography/EXPERIMENTATION_QUEUE.md` `4883d58f0df6c218`
- `cartography/UNIFIED_OPERATOR_ATLAS.md` `1fa0a8d98738decc`
- `cartography/UNLOCK_FRONTIER.md` `7c02476505d2df8a`
- `cartography/VALUE_CAPTURE_LEDGER.json` `bff916fc9080ae6a`
- `verification/AUDIT_LOG.md` `b1e8c7ee3588bc9f`
- `cartography/epistemic_rag.sqlite` `cecd134a178e6f6c`
- `cartography/EPISTEMIC_WEB_INDEX.json` `6702b382049ccd0e`

- Portals 324-335; queue `EXP-Q118a..g` = `STRIKE-0..6` (kill gates, Law-4, SOP-23 targets); Atlas 6.117 + Unlock S20 (`LOCK-C1..C16`, convergences A-E, `A_N` descent {2,4,6,8,12}, `V120` pi-defect); Ledger `v1.2.98` valid JSON (schema `aletheia.value_capture.v1.2.45`, queue=330); Audit `AUDIT-P104-W33-PREREG` + `AUDIT-P104-SOP23-36584`.
- RAG: web-index hyperspheric-fold verified (943 nodes); `epistemic_rag.sqlite` rebuilt+verified (`integrity_check=ok`, 996 nodes / 14222 edges, graph `a8977c8a3e21d316`).
- Corpus `sync-wave31-33-continuum-pass104` cutoff #5535: 9277 files, 1673270614 B, `live_secrets_remaining=0`, redactions=15937; clone tree `w31_src` excluded via compiler `EXCLUDED_DIR_NAMES`.
- Corpus verify: `3x -I --verify-only` 3/3 rc=0 byte-identical (`ce29e656`), `--self-test PASS`, `sha256sum -c SHA256SUMS` 9276/9276 OK, `SECRET_SCRUB_RECEIPT.json` 0 live secrets, `WEIGHTS=0` (no safetensors/sqlite staged; 1 pre-existing tracked telemetry `.bin` unchanged from HEAD), symlinks=0, deleted-in-manifest=0.
- Staging: `publish/aletheia-corpus` changes `git add -A` staged locally only; NOT committed, NOT pushed (coordinator pushes standalone). Expedition root is not a git repo.
- Hygiene (Pass-104 added blocks): 0 raw home paths, 0 secrets, 0 model names (repo identifiers only, as tasked); historical ledger content untouched.
- Fold script: `scratch/fold_pass104.py` (idempotent-guarded); logs: `scratch/pass104_{web_indexer,rag_build,corpus_compile}.json`.
