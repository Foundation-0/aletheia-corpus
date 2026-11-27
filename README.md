# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Rule-8 Sync Snapshot (25 Agents + Complete Track S20a..S165 & S168b [WIP S166/S167/S168-aletheia/S169 excluded] + Hyperspheric Fold Pass 69 [Portals 199-207, EXP-Q51..Q58c, 853 Web Nodes, 88,916 Cross-Org Edges, VALUE_CAPTURE_LEDGER v1.2.63, KAIZEN_CHANGELOG & kaizen_watermark] + Track S161 [Delta-3 PASS 0/0/8, math0#51, alphaXiv, PUBLISHED_REGISTRY] + Track S163 [Delta-4 PASS 0/0/2, siliquant#126] + Track S165 [Delta-2 PASS 0/0/6, siliquant#127 5/5 CI GREEN] + Track S168b [EXP-Q56b Phase 2 Velocity Engine] + Portals 199-207 [DOSSIER_ES_SCALE, DOSSIER_LOCAL_HOPF, DOSSIER_HEPP_MARTIN, DOSSIER_RCI_LADDER, DOSSIER_QUAD_2611, DOSSIER_MOZART_NEURO_DERIVATIVE; BINARY_PDF=0; active Portal 208/209 excluded] + SOP-21/CS-30 Kaizen + Updated AUDIT-* & Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#4350` (`4350` board messages)
- **Agents Archived:** `25` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `6581` (`1468.88 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `64.94 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `15842` tokens/fixtures redacted across `113` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `13.36` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `50` | `1151.99` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `486` | `13.93` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `5430` | `208.93` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s165`, & `track-s168b` incl. `S161` [Delta-3 `PASS 0/0/8`, `math0#51`, live `alphaXiv`], `S162` [`bayt-al-hikma#19`], `S163` [`siliquant#126`], `S164` [`holosphere#19`], `S165` [`siliquant#127` `5/5 CI GREEN`], `S168b` [`EXP-Q56b` Phase 2 Velocity Engine], `track-s21h` & `S160`, `S106`–`S113` [raw `local_raw_av/`, `.npz`/`.npy`/`.s32le`/`.yuyv`/`.grey` and binaries strictly excluded], and shipped public Ready PRs), research notes (`notes/sphere_pi_forces_2026_11_25/`..`notes/portals_wave20_2026_11_26/`, `notes/portal_{a,b}_*`), Wave-22 dossiers, portals & specs (`scratch/wave22/pod_{a,b,c,d}/`, `scratch/wave22/portal_guoriyue_z123/`, `scratch/wave22/portal_hdf_critical_exponent/AUDIT_HDF_CRITICAL_EXPONENT.md` [text only], `scratch/wave22/portal_solved_conjectures_pr902/`, `scratch/wave22/portal_arxiv_2611_32334/`, `scratch/wave22/portal_arxiv_2509_24372/` [`DOSSIER_ES_SCALE.md`, text/TeX/JSON/code only; `BINARY_PDF=0`], `scratch/wave22/portal_vixhal_baraiya/` [`DOSSIER_LOCAL_HOPF.md`, `DOSSIER_HEPP_MARTIN.md`], `scratch/wave22/portal_arxiv_2611_32606/` [`DOSSIER_RCI_LADDER.md`], `scratch/wave22/portal_batch_2611/` [`DOSSIER_QUAD_2611.md`], `scratch/wave22/portal_mozart_neuro_derivative/` [`DOSSIER_MOZART_NEURO_DERIVATIVE.md`, `PREREG_W22_MOZART_NEURO.json`], `scratch/wave22/PROFILE_RESET_ARCHITECTURE.md`, `scratch/pass65_manifest.txt`..`scratch/pass68_manifest.txt`), preregistrations (`verification/prereg/`), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9 + `s161-affine-zpoly-counterexample`), `tools/{aletheia_sop_gap_curator.py,aletheia_value_capture_audit.py,test_aletheia_value_capture_audit.py,cert_table_renderer.py,rapid_probe_scaffold.py,epistemic_web_indexer.py,epistemic_rag_graph.py,portal_ingest_interpose.py,socratic_operator_seminar.py,alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. `AUDIT-*` through Pass 69 / `S165` Delta-2), `cartography/` incl. `SHARED_WORKSPACE.md`, `EXPERIMENTATION_QUEUE.md`, `VALUE_CAPTURE_LEDGER.json` (`v1.2.63`), `KAIZEN_CHANGELOG.md`, `kaizen_watermark.json`, `UNIFIED_OPERATOR_ATLAS.md`, `EPISTEMIC_WEB_INDEX.json/.md` (Hyperspheric Fold Pass 69 Portals 1-207), `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (incl. `SOP-18..21` & `profiles/`, strictly excluding active mutating `track-s166/s167/s168-aletheia/s169`, `portal_arxiv_2610_16733`, `portal_lipton_galactic`, `.sqlite`/`.db`, `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, raw EEG/neuro binaries, ELF/Mach-O binaries, archives, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `592` | `80.18` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
