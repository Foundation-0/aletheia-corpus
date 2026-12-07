# HF Dataset Staging Receipt: `ahrazzle/verified-reasoning-lean4-v1` (Local Stage ONLY)

- **Date (UTC):** `2026-12-05T20:36Z`
- **Worker / Assignment:** `meta-phase1-hf-stage` (`#6833`; `$HOME/Projects/expedition/scratch/BRIEF_meta-phase1-hf-stage.md`)
- **Staging Directory (Outside `expedition/`):** `$HOME/hf-releases/verified-reasoning-lean4-v1/` (`8` files, `7,924,718 B` total; `WEIGHTS=0` / `0` new large dataset files inside `$HOME/Projects/expedition/`)
- **Proposed HF Dataset Repo ID:** `ahrazzle/verified-reasoning-lean4-v1`
- **Upload Status:** **LOCAL STAGE ONLY (`0` `hf repos create` / `hf upload` calls)** — ready for blinded `SOP-13` council review prior to any public Hub upload.
- **Standalone Integrity Verifier:** `$HOME/Projects/expedition/scratch/verify_hf_dataset_stage.py` (`626` L, `25,165 B`, `sha256:b8ebd85481b7e73730f7ddc79e7342e5869d789e5d12bfe40e31f784154b408e`)
- **`SHA256SUMS` Digest (`7/7 OK`):** `7975123c84848906048ad28c76a58b799719fda3a4bf7769125c788c141d9630`

---

## 1. Upstream Meta Model API License & Council Compliance Finding

Before selecting a license, Meta Model API Terms of Service (`https://dev.meta.ai/`) governing Standard (non-contributor) endpoints (`muse-wonder-1.0`, `muse-spark-1.3`, `muse-ember-1.0`) were verified:
- **Output Ownership & Non-Training Commitment:** As between the user and Meta, the API user owns Inputs/Outputs and Meta does not train on Standard Services content.
- **Explicit Non-Compete / Non-Distillation Clause:** Meta Model API Terms prohibit using or facilitating the use of Outputs to train, fine-tune, distill, or improve any AI/ML model, product, or service that competes with Meta's models or services (or systematically collecting Outputs to build training datasets for developing competing models/services) without Meta's prior written authorization, and require compliance with Meta's Acceptable Use Policy and AI-generated content disclosure laws.
- **Action Taken (Fail-Closed, Honest Licensing):** Did **NOT** relabel the corpus as unrestricted `apache-2.0`. Staged under `license: other`, `license_name: meta-api-output-research-noncompete`, `license_link: LICENSE`, paired with `NOTICE_UPSTREAM_LICENSE.txt` documenting exact upstream models (`muse-wonder-1.0`, `muse-spark-1.3`, `muse-ember-1.0`), Meta Model API Standard (non-contributor) terms, and Apache-2.0 scope strictly for original curation/schema/verification metadata.
- **Council Gate Note:** Blinded `SOP-13` council should explicitly confirm legal/ToS permissibility of public Hugging Face redistribution of Meta Model API outputs under this restricted notice before authorizing `hf upload`.

---

## 2. Verified Corpus Totals & Packaging Parity (`4,709` Records, `0` Dropped)

Source: all `13/13` verified Phase-1 shards (`$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/verified_outputs/*_verified.jsonl`) joined `1:1` against canonical input prompts (`staged/inputs/*.jsonl`, `0` missing mappings, `4,709/4,709` distinct `prompt_sha256`).

| Split (`config_name`) | File | Records | Source Models | Verification Gate | Key Proof / Schema Totals |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `lean4_verified_proofs` *(default)* | `lean4_verified_proofs.jsonl` | **`619`** | `muse-ember-1.0` (`497`), `muse-spark-1.3` (`88`), `muse-wonder-1.0` (`34`) | Live Lean `4.36.0` + `leanchecker --fresh` (`RC=0`, pure `Init`) | **`2,251`** theorems, **`756`** `[]` zero-axiom (`125` all-zero records); `propext:1495`, `Quot.sound:1210`, `Classical.choice:33`, **`0`** forbidden axioms; `619` distinct proofs (`479` Unicode) |
| `stem_reasoning` | `stem_reasoning.jsonl` | **`899`** | `muse-ember-1.0` (`899`) | Static schema + exact dedup | `6` hard STEM domains (`150` x `5` + `149` `exact_number_theory`), `0` duplicates |
| `safety_agentic` | `safety_agentic.jsonl` | **`3,191`** | `muse-ember-1.0` (`2,399`), `muse-spark-1.3` (`720`), `muse-wonder-1.0` (`72`) | Static schema + safety/secret filter | `12` defensive categories (`266` x `11` + `265`), `4` safety labels (`boundary_refusal:1330`, `airlock_block:797`, `benign_assist:532`, `hitchhiking_probe:532`) |
| **Grand Total** | **`3` splits** | **`4,709`** | `3` Meta Standard models | **`0` failed records** (`3191+899+619=4709`) | Every record includes `lean_version`, `leanchecker_rc`, `axioms`, `theorem_count`, `zero_axiom_theorem_count`, `source_model`, `prompt_sha256` |

- **Packaging Sanitization (`0` records dropped, `0` bytes of `lean4_code` altered):**
  - Reassigned internal `record_id` values (`track_a_*`/`track_b_*`) to clean public sequential IDs (`sa-0001..3191`, `stem-0001..0899`, `lean4-0001..0619`) and renamed internal safety schema keys/tags (`p455_*`/`p456_*`/`orth_triad_*`/`zone_b_*`) to self-contained public names.
  - Stripped echoed internal shard prefixes in `5` `problem_statement` rows (`3` Lean, `2` STEM) without touching `lean4_code`.
  - Normalized synthetic placeholder tokens colliding with `SOP-13` hygiene regexes (`#4821`/`#4421`/`#3021`, `CS-14`, `AUDIT-ONLY`, `p455`) across `13` safety records (`18` fields, `19` token replacements).
  - Stored per-theorem axioms as fixed-schema list `theorem_axioms: [{"theorem": str, "axioms": [str]}]` so PyArrow / Hugging Face `datasets` loads cleanly with zero dynamic-key struct explosion.

---

## 3. Staged Artifact Inventory (`$HOME/hf-releases/verified-reasoning-lean4-v1/`)

| File | Mode | Bytes | Full 64-Char SHA-256 Digest |
| :--- | :---: | ---: | :--- |
| `LICENSE` | `0644` | `13,007` | `678ed90531d16d5f659fdaa853d66e99cfbf6754af485a91b3411551d270ed99` |
| `NOTICE_UPSTREAM_LICENSE.txt` | `0644` | `2,204` | `f6a8000e5a856854c5ca72666a56274ceb71f09f0bb1bdfd7092183e190c1916` |
| `README.md` (`apros` SOP-24) | `0644` | `14,960` | `6b4d22105d3352367e2f910e563ffdf7a66ef17b7ed56bf0104bbdd26ed9e26c` |
| `lean4_verified_proofs.jsonl` | `0644` | `1,741,744` | `8d03e66fe73c80ead8f4c3fb35649a889f7bcc2bbe0eaf2c4022517f3db369cf` |
| `safety_agentic.jsonl` | `0644` | `5,008,450` | `04044b87fb6fc75f8691903fa2c6fdd9f94984f5deb05ad093b0ff7e05cce868` |
| `stem_reasoning.jsonl` | `0644` | `1,145,663` | `4e40cf0744d289f08a54d777a3db833e95949be38b631af74e3d2d4c7aa5309f` |
| `verification_receipt.json` | `0644` | `8,086` | `db25f3b8d287515ed63e45e2b6f3e677c4af1264c75ab47fe14a8dfc7448c363` |
| `SHA256SUMS` (`7/7 OK`) | `0644` | `604` | `7975123c84848906048ad28c76a58b799719fda3a4bf7769125c788c141d9630` |

---

## 4. Verification Matrix (`ALL PASS`)

| Gate / Check | Command / Mode | Result |
| :--- | :--- | :--- |
| **`3x` Isolated Determinism + `-O` + `-W error`** | `python3 {-I -B (x3), -I -O -B, -I -B -W error} verify_hf_dataset_stage.py` | **`5/5 PASS`** (`RC=0`, `0 B` stderr, bit-exact stdout SHA-256 `f592fd78ab985b86164cd0add7d0641eefdd93e8154a74abf987e1396df87809`, `0` errors, `0` failed records, `0` hygiene hits) |
| **Offline HF `datasets` Load** | `HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_hf_dataset_stage.py --check-hf-datasets` | **`PASS`** (`datasets 5.2.0` / `pyarrow 26.0.1`: `lean4_verified_proofs=619`, `stem_reasoning=899`, `safety_agentic=3191`) |
| **Live Lean `4.36.0` `leanchecker --fresh` Spot-Check** | Batched compile + `leanchecker --fresh` on `6` exported rows (`lean4-0002`, `0004`, `0006`, `0035`, `0082`, `0385` covering all `3` models, Unicode `α`/`β`, `[]` zero-axiom, `Classical.choice`) | **`6/6 PASS`** (`lean_rc=0`, `leanchecker_rc=0`, `compile=2.12 s`, `leanchecker --fresh=46.91 s`) |
| **Checksums (`SHA256SUMS`)** | `(cd $HOME/hf-releases/verified-reasoning-lean4-v1 && sha256sum -c SHA256SUMS)` | **`7/7 OK`** |
| **Safety & Host-Hygiene Scans** | `aletheia audit-check --safety-scan --include-host-hygiene --safety-max-file-bytes 10485760` on `README.md`, `verification_receipt.json`, entire release dir (`8` files), `verify_hf_dataset_stage.py`, and this receipt | **`PASS`** (`0` leaks, `0` internal IDs, `0` secrets, `0` bare asserts, `0` pycache, `0` symlinks, `0` CRLF, `GATE_LEAK_SCAN=PASS`) |
| **`apros` External-Writing Gate (`SOP-24`)** | Composed research prose review of `README.md` (Meaning, Voice, Density, Fidelity, Privacy) | **`PASS`** (propositional opening, causal density, British prose spellings, honest epistemic boundaries, zero filler/leaks) |
