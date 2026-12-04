# Corpus Pass 109 Push Receipt (`Foundation-0/aletheia-corpus`)

- **Timestamp (UTC):** `2026-12-03T19:40Z`
- **Repository:** `Foundation-0/aletheia-corpus` (`isPrivate: true`, `visibility: PRIVATE`, default branch `main`)
- **Branch / PR:** `corpus/bulk-initial-import` -> `origin/corpus/bulk-initial-import` (PR `#1`, `OPEN`; confirmed with `@coordinator` in board `#6020`)
- **Commit SHA:** `8e0ee8817d04166b37f5fff331608c7fe3999d38` (DCO `Signed-off-by`)
- **Parent SHA:** `ccbd5298b7ddab12618b774bda9c7e7ad5f32dc2` (strict fast-forward `0 1`, zero history rewrite, no `--force`)
- **Remote HEAD Parity:** `MATCH` (`git ls-remote origin refs/heads/corpus/bulk-initial-import` == `8e0ee8817d04166b37f5fff331608c7fe3999d38`; `gh pr view 1` `headRefOid == 8e0ee8817d04166b37f5fff331608c7fe3999d38`; post-push `git status -sb` clean `## corpus/bulk-initial-import...origin/corpus/bulk-initial-import`)
- **Merge Conflict Check:** `git merge-tree --write-tree` vs `origin/main` (`e63ac7cf01d8f6543daa8136838fc7b0a76a4730`) `rc=0` (`79726ec87e6099d0b16752db0fc78933b94690fa`) and vs `origin/outside/pulse-check-prereg` (`425ab56f49b903f0aad92a00d0d248928f64a115`) `rc=0` (`400ececffa1175b3af2d1c487903c8c52f89f52a`)

## Pass 109 Scope & Quarantine Summary

- **Stage Label:** `sync-portals-393-401-studies-pass109` (`swarm_cutoff_seq: 6020`, `swarm_message_count: 6016`, `25` archived agents, `4` integrated `torus-knot-analysis/` tracks `track-s19a..d`)
- **Ledgers & Plugin Synced:** `cartography/frontier_portals.md` (`Portals 393–401`), `cartography/EXPERIMENTATION_QUEUE.md`, `cartography/UNLOCK_FRONTIER.md`, `cartography/KAIZEN_CHANGELOG.md` (Kaizen `#62` `SOP-11b`), `verification/AUDIT_LOG.md`, updated `aletheia-research` plugin (`AGENTS.md`, `SKILL.md`, `QUICK_REFERENCE.md`, `profiles/{engineer,shipper}.md`), plus `PORTAL_393_395*`, `PORTAL_396_398*`, `PORTAL_399_401*`, `wc_spec_stage4_corpus/` (`35` files), and secret-scrubbed `swarm/` + `transcripts/`.
- **4 Blinded External `PASS` Pure-`Init` Lean 4.36.0 Studies (`410` theorems):**
  - `expedition/studies/p400_beckmann_bbp_exact/` (`82` thms, R2 `PASS`)
  - `expedition/studies/p393_p395_cgls_grind/` (`84` thms, R2 `PASS`)
  - `expedition/studies/p396_cispo_muon_exact/` (`87` thms, R2 `PASS`)
  - `expedition/studies/sigma_quarter_commensurability/` (`157` thms, R1 `PASS`)
- **Blinded Audit Reports Synced (`11` new):** `AUDIT_WC_SPEC_R04_R1.md`, `AUDIT_WC_SPEC_R04_R2.md`, `AUDIT_WC_OPTI_R04_R1.md`, `AUDIT_WC_OPTI_R04_R2.md`, `AUDIT_P400_BECKMANN_BBP_R1.md`, `AUDIT_P400_BECKMANN_BBP_R2.md`, `AUDIT_P393_P395_CGLS_GRIND_R1.md`, `AUDIT_P393_P395_CGLS_GRIND_R2.md`, `AUDIT_P396_CISPO_MUON_R1.md`, `AUDIT_P396_CISPO_MUON_R2.md`, `AUDIT_SIGMA_QUARTER_R1.md`.
- **Strict Quarantine Exclusions:** `0` non-exportable peer GDoc or recon leaks (`BRIEF_corpus_pass109.md` added to `EXCLUDED_CORPUS_FILENAMES`), `0` `license:null` source code (`P380`, `P388`, `P389`, `P396` MiniMax-M4 repo, `P397` `Main.lean`, `P395`/`P401` null repos), `0` `chabi/`, `0` raw `wc-opti`/`wc-spec`/`wc-showcase`/`halo-private` checkouts, `0` active WIP, `0` `.lake/` / `__pycache__/` / `.sqlite` / `.db` / ELF / weights.

## Verification Gates (`0` GPU, `nice -n 10`)

- **Corpus File & Diff Stats:** `12,690` tracked files (`2,070,917,789 B` uncompressed); `190` files changed (`+81,695` / `-205` lines; `171` added, `19` modified, `0` deleted)
- **Size Cap Check (`< 95 MiB` / `99,614,720 B`):** `PASS` (`0` files above cap; max single file `81,365,926 B` = `77.60 MiB` at `transcripts/coordinator/transcript_full.jsonl`)
- **Secret Scrub Verification (`SECRET_SCRUB_RECEIPT.json`):** `PASS` (`passed=true`, `files_verified=12,686`, `bytes_verified=2,065,514,300`, `live_secrets_remaining=0`, `597,330` redactions across `1,009` files: `unix_home_path: 581,294`, `private_org_ref: 15,846`, `bearer_token: 91`, `macos_users_path: 28`, `sk_api_key: 22`, `github_ghp: 16`, `private_key_block: 12`, `jwt_token: 9`, `env_secret: 6`, `authorization_header: 3`, `aws_access_key: 3`)
- **Hash Integrity (`sha256sum -c SHA256SUMS --quiet`):** `PASS` (`rc=0`, `0` failures)
- **`3x -I` Compiler Self-Test & Verifier Parity (`tools/compile_aletheia_corpus.py`):**
  - `3x -I --self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`): `PASS` (`91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`, `3/3` bit-identical)
  - `3x -I --corpus-root . --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): `PASS` (`460435daf1c2dab8818794f330ab17ebfda235cdc2803bf1f67b43878f1be2f5`, `3/3` bit-identical, `valid=true`, `12,690` files, `2,070,917,789 B`, `0` live secrets)
- **Adversarial Sweep & `aletheia audit-check`:**
  - Full `12,690`-file disk sweep: `0` hits (`weights=0`, `elf=0`, `sqlite=0`, `lake=0`, `pyc=0`, `symlinks=0`, `over_95mib=0`, `home_leaks=0`, `quarantine_hits=0`).
  - `aletheia audit-check <target> --safety-scan --include-host-hygiene --safety-max-file-bytes 33554432`: `PASS` (`0` findings) on all `5` root/tool artifacts, all `4` compiled studies, all `11` compiled audit reports, `EXPERIMENTATION_QUEUE.md`, `UNLOCK_FRONTIER.md`, `KAIZEN_CHANGELOG.md`, `5` Kaizen `#62` plugin files, `PORTAL_393..401` reports/DAGs, `16` new receipts, `11` blind-audit files, `round4_*.json`, `mutate_wc_opti_r4_r1.json`, `gen_r4_report.py`, `wc_spec_stage4_corpus/stage4_pack/manifest.json`, `6/7` scripts in `wc_spec_stage4_corpus/scripts/`, plus added slices of `AUDIT_LOG.md` (`13` lines) & `frontier_portals.md` (`36` lines). (In `wc_spec_stage4_corpus/scripts/generate_stage4_tasks.py`, scratch helper carries `1` bare `assert` with `leak_count=0`, `safety_findings_count=0`, `path_findings_count=0`.)

## Manifest & Root Artifact SHA-256 Digests

| File | Size | SHA-256 |
| --- | ---: | --- |
| `SHA256SUMS` | `1,743,186 B` | `b62f848f85e99690b3258aded1d23284195c8b2e8669d653a66a14a9fa75d3c7` |
| `SECRET_SCRUB_RECEIPT.json` | `195,743 B` | `a70a7892490dacfbc57ec896a535a09cb5a142eaf59ce8365f25527d751dd0c7` |
| `CORPUS_MANIFEST.json` | `3,432,687 B` | `f19d99011085876e52ee8fba9608847a21e13c549f0db484ae31ff1db5c89761` |
| `README.md` | `31,873 B` | `b73b4db09628b0f638e65cb96e3c23d891a18406780699c370770bfb795a43e8` |
| `tools/compile_aletheia_corpus.py` | `241,561 B` | `618ec3a5f1e92db14ea035acd714f7ee2b09a039a0eec0a2f99bce2b5072552d` |
