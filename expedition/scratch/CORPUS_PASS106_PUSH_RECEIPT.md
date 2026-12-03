# Corpus Pass 106 Push Receipt (`Foundation-0/aletheia-corpus`)

- **Timestamp (UTC):** `2026-12-02T11:04Z`
- **Repository:** `Foundation-0/aletheia-corpus` (`isPrivate: true`, default branch `main`)
- **Branch:** `corpus/bulk-initial-import` -> `origin/corpus/bulk-initial-import`
- **Commit SHA:** `b2b8764644851cc7f1158c67feacb82063eec410`
- **Parent SHA:** `9bdc5222cc77c74e7844111acad16087525907f4` (fast-forward, zero history rewrite, no `--force`)
- **Remote HEAD Parity:** `MATCH` (`git ls-remote origin refs/heads/corpus/bulk-initial-import` == `b2b8764644851cc7f1158c67feacb82063eec410`; post-push `git status -sb` clean)
- **External CLI Harness / Model (`SOP-11` / `H4` non-Claude):** `opencode` / `opencode-go/glm-5.3` (`ext_worker_run.py`, `rc=0`, `elapsed=200.1s`, `route=PASS`, `h4=PASS`, raw log `scratch/EXT_CORPUS_PASS106_OPENCODE.log`)

## Pass 106 Scope & Verification Summary

- **Stage Label:** `sync-s259-wall-breaker-pass106` (Swarm cutoff seq `#5600`, `25` archived agents)
- **Scope Covered:** Waves 35–39, Tracks `S254`–`S259` / `EXP-Q125`–`EXP-Q127`, Portals `348`–`355`, and `6` live Hugging Face micro-model receipts
- **Corpus File Count:** `11,667` compiled files (`11,669` verified in post-scrub receipt); `1,877` files changed in Pass 106 commit (`+636,264` / `-304`)
- **Size Cap Check (`< 95 MiB` / `99,614,720 B`):** `PASS` (`0` files above cap; max single file `78,017,341 B` = `74.40 MiB` at `transcripts/coordinator/transcript_full.jsonl`)
- **Secret Scrub Verification (`SECRET_SCRUB_RECEIPT.json`):** `PASS` (`passed=true`, `live_secrets_remaining=0`, `16,008` total redactions across `141` files)
- **Hash Integrity (`sha256sum -c SHA256SUMS`):** `PASS` (`rc=0`, `0` failures)
- **3x `-I` Compiler Parity (`tools/compile_aletheia_corpus.py --corpus-root . --verify-only`):** `PASS` x 3 (`-I -B`, `-I -O -B`, `-I -B -W error`; all `rc=0`, `valid=true`)

## Manifest & Receipt SHA-256 Digests

| File | SHA-256 |
| --- | --- |
| `SHA256SUMS` | `cf8d0ab1b5a33b18895353a4634c2af8fe77235e3b182b24d2054077806ae208` |
| `SECRET_SCRUB_RECEIPT.json` | `560e234ecd8a5ae11a6a3dfad7615340c5e492b5639c3639ebfe388795587daf` |
| `CORPUS_MANIFEST.json` | `31662ea77f0dee46d11875898671548ad2ce3892a63621245cf46965806b5259` |
