# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Sync Snapshot (24 Agents incl. council-router & s105-lean + Track S19a..S19d + Track S20a..S94 + S96 + S99..S105 incl. S101/S102/S104/S105 Dual Chow Matroid & S91 R3/S92 R4/S93 R2/S99 R2/S100 R2 + Fold Pass 27 Portal 110 + 590/590 Live Lean 4.36.0 Thms + 15 Shipped Public Ready PRs + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#2687` (`2687` board messages)
- **Agents Archived:** `24` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `4155` (`954.22 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `61.50 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `12716` tokens/fixtures redacted across `68` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `8.70` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `48` | `770.88` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `451` | `13.67` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `3196` | `101.81` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s94`, `track-s96`, `track-s99..s105` incl. `S101` Bend2/PTX/Loom Compiler Tomography, `S102` R2 Drosophila MaleCNS Connectome, `S103` Exoplanets Frontier Audit, `S104` Kronecker-Factored Embeddings & Triple-Gate, `S105` Dual Chow Matroid Tomography, `S91` R3, `S92` R4, `S93` R2, `S99` R2, `S100` R2, `590/590` live pure-Init Lean 4.36.0 kernel theorems, `Foundation-0/aletheia#79-#84` & 15 shipped public Ready PRs), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/{alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/` incl. 12-family `SOP-11` `ALETHEIA_POST_COMPACTION_RUNBOOK.md`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. 12-family council `COLLAB-*`/`AUDIT-*`/`BULK-*`/`REDTEAM-R12-*`/`REVIEW-*`, `cartography/` incl. `UNIFIED_OPERATOR_ATLAS.md`, `PUBLIC_GITHUB_LANDING_PLAN.md`, Fold Pass 27 Portals 1-110), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, ELF/Mach-O binaries, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `437` | `58.67` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
| `torus-knot-analysis/` | `20` | `0.49` | Reflexive magnetic-field / torus-knot tracks (`track-s19a`..`track-s19d`) |

## Verification & Reproducibility

```bash
# Verify SHA-256 integrity of every file in the corpus
sha256sum -c SHA256SUMS

# Run independent fail-closed corpus, manifest, size-cap, and post-scrub verification
python3 -I -B tools/compile_aletheia_corpus.py --verify-only
python3 -I -O -B tools/compile_aletheia_corpus.py --verify-only
python3 -I -B -W error tools/compile_aletheia_corpus.py --verify-only
```
