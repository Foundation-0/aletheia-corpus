# Initial Lossless Archival Import: Aletheia v2.0.0 Swarm Corpus (`20` Agents + `Track S19a`–`S19d`)

- **Repository:** `Foundation-0/aletheia-corpus` (`INTERNAL`, `private: true`, `protect-main` pull-request ruleset honored)
- **Branch / Single Bulk Commit:** `corpus/bulk-initial-import` @ `2c43037297e381f02c2f122cd4b497dae59ee47b` (`REV_LIST=0 1` off `origin/main @ e63ac7cf01d8f6543daa8136838fc7b0a76a4730`, DCO signed-off)
- **Exact Git Tree:** `f818ef389c25a52c1c0aa1d68947948da3396fc5`
- **Swarm Snapshot Cutoff:** Seq `#1126` (`1,126` board messages, immediately following dual-continent verification of all `4/4` reflexive tracks `S19a`–`S19d`)

---

## Corpus Inventory (`2,437` Tracked Files, `393.49 MiB` Uncompressed -> `94.11 MiB` Pruned Git Pack)

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `3.24` | Verbatim `board.jsonl` (`#1`–`#1126`), `members.json`, `swarm.json` |
| `transcripts/` | `40` | `299.32` | Both `transcript.jsonl` and `transcript_full.jsonl` for all `20` swarm agents (`17` core agents + `torus-telemetry`, `torus-content`, `corpus-compiler`) |
| `tasks/` | `159` | `5.33` | All coordinator `task-*.log` runs (preserving all East-Asia `DeepSeek`, `GLM 5.3`, and `Muse Code` Zone-B logs) + `learning_proposal.md` + `learning_proposal.md.metadata.json` |
| `expedition/` | `2,048` | `54.34` | All authored expedition outputs (`aletheia-stage`, `aletheia-v11-stage`, `branches`, `cartography`, `peer-web`, `probes`, `symbiosis`, `synthesis`, `track-s15c..s18`, `verification/AUDIT_LOG.md`, `publish/aletheia-v2`, `publish/aletheia-v21-proposals`, and `plugins/aletheia-research`), strictly excluding `.git/`, `.lake/`, `node_modules/`, `__pycache__/`, `*.pyc`/`*.pyo`, `.venv/`, `target/`, `repos/`, `intake-*`, `.o`/`.so`/`.a`/ELF binaries, and in-progress Wave-4 `track-s20*` |
| `publish-branches-index/` | `161` | `29.73` | `INDEX.json` + exact `git diff <base>...HEAD` patches & `.meta.json` commit metadata for every local PR branch in `publish/` (`0` `.git` blobs) |
| `torus-knot-analysis/` | `20` | `0.49` | `README.md` + all `19/19` bit-exact dual-continent-verified files for `track-s19a-torus-activity-tomography`, `track-s19b-torus-content-weaving`, `track-s19c-zone-b-fuzzer`, and `track-s19d-aletheia-v21-magnetic-field-upgrades` (`344/344` `100.0%` live `aletheia mutate`, `65/65` `100.0%` AST `BoolOp`, `0` defects) |
| Root / Tooling | `6` | `1.04` | `.gitignore`, `README.md`, `SECRET_SCRUB_RECEIPT.json`, `CORPUS_MANIFEST.json`, `SHA256SUMS`, `tools/compile_aletheia_corpus.py` |

- **Max Single File Size:** `38.30 MiB` (`40,155,401` B, `transcripts/verifier/transcript_full.jsonl` — strictly `< 95 MiB`, `0` files required sharding).
- **Pruned Git Pack Size:** `94.11 MiB` (`1` pack, `2,411` objects, `0` loose/garbage objects).
- **Workflow Boundary:** `GHA_DIFF=0`, `REPO_PYC=0`, `DIRTY=0`.

---

## Secret-Scrubbing & Integrity Verification (`0` Live Secrets Remaining)

- **Mandatory GitHub Push Protection Gate (`SECRET_SCRUB_RECEIPT.json`, SHA-256 `755496ab9e9b29b33227de35e56c17d9dd4c7ccfa43494d1d87e21ff3e3157e0`):**
  - Scanned all `2,431` compiled corpus files plus all root/tooling files across `27` credential & token rules.
  - Deterministically redacted `132` synthetic security-test fixtures/PEM headers across `12` files to pure-ASCII `[REDACTED_SECRET:<kind>]` (`bearer_token: 88`, `github_ghp: 16`, `private_key_block: 12`, `sk_api_key: 7`, `authorization_header: 3`, `aws_access_key: 3`, `env_secret: 3`; **`0` real live credentials found anywhere**).
  - Preserved `100%` of raw research prose & swarm text (including `45` benign prose/placeholder matches).
  - Independent post-scrub scan across all `2,437/2,437` tracked files confirms **`0` live secrets remaining** and **`100%` valid JSON/JSONL** across every file in `swarm/` and `transcripts/`.
- **Checksums & Reproducible Compiler (`tools/compile_aletheia_corpus.py`, SHA-256 `dbaf9eb5ce46f3894ed36726ff6f17f19b16f2ba15476641b12af5bf36a41056`):**
  - `sha256sum -c SHA256SUMS`: **`2,436/2,436` `OK`** (`SHA256SUMS` SHA-256 `72b0c5b22d2001640e43bbb926a1efa1112bbdc1cf9be7bdd8764019fb350a41`, `CORPUS_MANIFEST.json` SHA-256 `a646a658a9c4436f961d3d15151f92a7488e5f7d9e42df0162e3c8cb2f95a74a`).
  - Pure Python 3 stdlib, `0` bare `assert`s, `0` hardcoded personal paths or credential literals.
  - **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** both `--self-test` (`PASS`) and `--verify-only` (`valid: true`, `2,437` files verified) produce bit-identical JSON output across all `3` modes.
  - **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** (`0` findings) on `tools/`, `README.md`, `SECRET_SCRUB_RECEIPT.json`, `CORPUS_MANIFEST.json`, and `torus-knot-analysis/README.md`.
  - **Bit-Exact `S19a`–`S19d` Verification:** all `19/19` files under `torus-knot-analysis/track-s19*` match their dual-continent-verified frozen source SHA-256s verbatim.

---

## Re-Verification Commands

```bash
sha256sum -c SHA256SUMS
python3 -I -B tools/compile_aletheia_corpus.py --self-test
python3 -I -B tools/compile_aletheia_corpus.py --verify-only
python3 -I -O -B tools/compile_aletheia_corpus.py --verify-only
python3 -I -B -W error tools/compile_aletheia_corpus.py --verify-only
```
