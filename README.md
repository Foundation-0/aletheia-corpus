# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Sync Snapshot (20 Agents + Track S19a..S19d + Track S20a..S41 + Portals 39-51 + Papers #1-#9 + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns to ensure GitHub Push Protection compliance. Unrelated private-org data and `private-publish/` workspaces are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#1559` (`1559` board messages)
- **Agents Archived:** `20` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `2920` (`570.80 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `48.63 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `145` tokens/fixtures redacted across `14` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `4.86` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `40` | `439.42` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `281` | `11.46` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `2356` | `81.44` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s41`), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/alphaxiv_mcp.py`, living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/`, `verification/AUDIT_LOG.md`, `cartography/`), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding `private-publish/`, private-org files, and credential files) |
| `publish-branches-index/` | `220` | `33.13` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
