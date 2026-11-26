# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Rule-8 Sync Snapshot (25 Agents + Complete Contiguous Track S20a..S151 incl. S126 HoloEmit R2 & Standalone holoemit, S130 LoopCDStrang [38/38 Lean 4.36.0], S140 Arabic, S142 Andean Khipu/Amazonian [khipu.db excluded], S143 South Asia, S145 Med/Africa, S146 Hybrid RAG [sqlite excluded], S147 continuum#9, S148 aletheion, S149 cave-expedition, S150 Socratic Seminar + Live 7-Seat Pilot 1 Topics 1-2, Anonymized S151 Open-Room Interposition [AV=0, 0 raw media/sensor cache] + Hyperspheric Fold + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#3702` (`3702` board messages)
- **Agents Archived:** `25` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `5280` (`1235.28 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `63.20 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `15610` tokens/fixtures redacted across `106` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `11.74` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `50` | `1007.61` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `476` | `13.81` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `4194` | `128.78` | All authored expedition tracks (`track-s15c..s18`, complete contiguous `track-s20a..s151` incl. `S106` Sphere/Hypersphere/Denominator-pi Phase 2/3 (`aletheia#102`, `H6c` -11.5% BPB), `S107..S111` pre-flight harnesses (code/JSON/MD only), `S110` Geosphere/Weft Conservation, `S112` Natural-Systems Stage-B Lean (`918/918` live pure-Init Lean 4.36.0 kernel theorems, `aletheia#103`), `S113` Multi-Sensor Live Silicon Physics (scripts, reports, certificates & JSON manifests only; raw `local_raw_av/`, `.npz`/`.npy`/`.s32le`/`.yuyv`/`.grey` captures and compiled binaries strictly excluded), and shipped 5-org public Ready PRs), research notes (`notes/sphere_pi_forces_2026_11_25/`, `notes/natural_systems_stage_b_2026_11_25/`, `notes/multisensor_silicon_2026_11_25/`, `notes/minimal_medium_terracore_2026_11_25/`, `notes/holosphere_kernel_transformer_2026_11_25/`, `notes/portals_wave11_2026_11_25/`, `notes/portals_wave12_2026_11_26/`, `notes/portals_wave13_2026_11_26/`, `notes/portals_wave14_2026_11_26/`, `notes/portals_wave15_2026_11_26/`, `notes/portals_wave16_2026_11_26/`, `notes/portals_wave17_2026_11_26/`, `notes/portals_wave18_2026_11_26/`, `notes/portals_wave19_2026_11_26/`, `notes/portals_wave20_2026_11_26/`, `notes/portal_a_bimatrix_crocswap_2026_11_25/`, `notes/portal_b_cogentic_papers_2026_11_25/`), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/{aletheia_value_capture_audit.py,test_aletheia_value_capture_audit.py,epistemic_web_indexer.py,epistemic_rag_graph.py,socratic_operator_seminar.py,alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/` incl. `SOP-14` `ALETHEIA_POST_COMPACTION_RUNBOOK.md`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. `COLLAB-*` pre-flight audits & `AUDIT-205..213, AUDIT-AL-LEANGATES-R14, AUDIT-100R2-EXT`, `cartography/` incl. `SHARED_WORKSPACE.md`, `EXPERIMENTATION_QUEUE.md`, `VALUE_CAPTURE_LEDGER.json`, `VALUE_RECOVERY_PROBE1..3`, `UNIFIED_OPERATOR_ATLAS.md`, `PUBLIC_GITHUB_LANDING_PLAN.md`, `EPISTEMIC_WEB_INDEX.json/.md`, Hyperspheric Fold Passes 54-55), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding active WIP `track-s152+`, `.sqlite`/`.db` derived/third-party binary databases, `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, ELF/Mach-O binaries, raw sensor captures, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `537` | `72.85` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
