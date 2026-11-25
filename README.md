# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Pre-Compaction Sync Snapshot (24 Agents + Track S20a..S106 + S110 Geosphere/Weft Conservation [884/884 Live Lean 4.36.0 Thms] + notes/sphere_pi_forces_2026_11_25/ [21 files incl. PREREG-S107..S111 & Natural Systems Roadmap] + Portal A/B Notes + SOP-14 Value-Capture Audit/Ledger/Probes + Fold Pass 30 Portal 113 + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#2849` (`2849` board messages)
- **Agents Archived:** `24` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `4329` (`996.21 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `61.88 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `12740` tokens/fixtures redacted across `68` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `9.17` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `48` | `806.04` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `461` | `13.74` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `3330` | `104.05` | All authored expedition tracks (`track-s15c..s18`, complete contiguous `track-s20a..s106` incl. `S106` Sphere/Hypersphere/Denominator-pi `formal_and_physics/` & `gpu_eval/` receipts, plus `S110` Geosphere/Weft Conservation, `884/884` live pure-Init Lean 4.36.0 kernel theorems & shipped 5-org public Ready PRs), research notes (`notes/sphere_pi_forces_2026_11_25/` [21 files incl. `PREREG-S106..S111`, 3-family council amendments & `LOCK_IN_NATURAL_SYSTEMS_ROADMAP.md`], `notes/portal_a_bimatrix_crocswap_2026_11_25/` [3 files], `notes/portal_b_cogentic_papers_2026_11_25/` [2 files incl. `maximin_kite_ne_q.py`]), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/{aletheia_value_capture_audit.py,test_aletheia_value_capture_audit.py,alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/` incl. `SOP-14` `ALETHEIA_POST_COMPACTION_RUNBOOK.md`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. `COLLAB-*` pre-flight audits & `AUDIT-205..210`, `cartography/` incl. `EXPERIMENTATION_QUEUE.md`, `VALUE_CAPTURE_LEDGER.json`, `VALUE_RECOVERY_PROBE*`, `UNIFIED_OPERATOR_ATLAS.md`, `PUBLIC_GITHUB_LANDING_PLAN.md`, Fold Pass 30 Portals 1-113), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding active WIP `track-s107..s109/s111..s112`, `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, ELF/Mach-O binaries, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `467` | `62.72` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
