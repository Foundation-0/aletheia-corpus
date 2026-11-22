# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Final Integrated Snapshot (20 Agents + Track S19a..S19d)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns to ensure GitHub Push Protection compliance.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#1126` (`1126` board messages)
- **Agents Archived:** `20` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `2431` (`392.45 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `38.30 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `132` tokens/fixtures redacted across `12` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `3.24` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `40` | `299.32` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `159` | `5.33` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `2048` | `54.34` | All authored expedition tracks (`track-s1..s18`), rounds, reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin |
| `publish-branches-index/` | `161` | `29.73` | Exact `git diff <base>...HEAD` patches & commit metadata for every local PR branch in `publish/` |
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
