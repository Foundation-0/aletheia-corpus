# Publish Public HF Dataset `ahrazzle/frustrated-quantum-magnet-certificates` (SOP-13 + apros)

**EXECUTION DIRECTIVE:** The PI has ALREADY explicitly pre-approved public Hugging Face publishing for this dataset. Do NOT stop, pause, or ask for confirmation; execute autonomously end-to-end through live upload, post-upload verification, cleanup, and receipt writing!

You are staging and publishing the public Hugging Face dataset **`ahrazzle/frustrated-quantum-magnet-certificates`** combining our two live, verified exact-rational LTI/SDP quantum magnetism studies from `Foundation-0/physics0` (**34 exact-rational certificates across 5 lattices**, staged **unmodified** under their true matching study names):
1. **`heisenberg_2d_frustrated/`** — exact unmodified copy of `Foundation-0/physics0` PR #40 (branch `feat/heisenberg-2d-frustrated-lti-bounds`, commit `3601dc824db5bd15294d28ab4f8f62765c06e693`, directory `studies/heisenberg-2d-frustrated-lti-bounds/`, **20 certificates** across square $J_1$-$J_2$ [14], triangular [1], kagome [2], and 1D chain [3]).
2. **`quantum_spin_liquids/`** — exact unmodified copy of `Foundation-0/physics0` PR #41 (branch `feat/quantum-spin-liquids-lti-bounds`, commit `f57be0a7c9148fed352513d2e7ea122e88ac38d3`, directory `studies/quantum-spin-liquids-lti-bounds/`, **14 certificates** across Shastry-Sutherland [8] and triangular $J_1$-$J_2$ [6]).

## Mandatory Skills to Read FIRST
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
5. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

## Staging & Packaging Requirements (SOP-13)
1. Stage strictly under `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` (keep this staging directory intact post-publish per SOP-13; reuse `$HOME/.cache/pr_stage/hf_magnets_src/` if already cloned, and delete all temporary dirs under `$HOME/.cache/pr_stage/` after live verification!).
2. Copy the two exact unmodified study trees into:
   - `heisenberg_2d_frustrated/`
   - `quantum_spin_liquids/`
   Copy upstream `LICENSE` (and `LICENSE-CC-BY-4.0` if present in `Foundation-0/physics0`) into root so license matches upstream accurately (use `license: apache-2.0` in YAML frontmatter matching `Foundation-0/physics0` `LICENSE`, and note CC-BY-4.0 for prose/data if dual-licensed in repo root).
3. Build a unified, schema-clean root **`certificates_summary.jsonl`** containing **all 34 rows** (20 from `heisenberg_2d_frustrated/` + 14 from `quantum_spin_liquids/`), one JSON object per certificate (`study`, `lattice`, `model`, `coupling`, `certificate_file`, `lower_bound_exact`, `lower_bound_decimal`, `upper_bound_exact`, `upper_bound_decimal`, `novelty_tag`, `psd_blocks`, `status`, etc.).
4. Run **3x R4 verification** (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3`) inside BOTH subdirectories (`heisenberg_2d_frustrated/` and `quantum_spin_liquids/`) on their main verifier and mutation scripts, confirming exit 0, 0 stderr, and byte-identical stdout matching their shipped transcripts!
5. Write a clear, concise, Raz-voiced dataset card **`README.md`** with valid HF dataset YAML frontmatter (`license: apache-2.0`, `task_categories`, `tags`, `pretty_name`, `configs` pointing cleanly to `certificates_summary.jsonl`), honestly describing all **34 exact-rational certificates across 5 spin-1/2 lattices** (Square $J_1$-$J_2$, Shastry-Sutherland, Triangular $J_1$-$J_2$ across both studies, Kagome, and 1D Chain), noting cleanly that the directory layout accommodates additional studies in future revisions, with exact novelty accounting (`N2`/`N1`/`N0`), honest fragility/tie-rule disclosures, links to `Foundation-0/physics0#40` and `Foundation-0/physics0#41`, and exact offline verification commands (`sha256sum -c SHA256SUMS` + pure-stdlib verifiers).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH full `README.md` and YAML-stripped body, requiring **0 failures AND 0 warnings**!
6. Seal root **`SHA256SUMS`** (`LC_ALL=C` sorted, relative paths, covering EVERY staged file except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` (`100% OK`).
7. Run complete **Zero-Leak & Internal-ID Gate** across ALL staged files:
   - ZERO `/home/`, `/Users/`, username paths
   - ZERO internal IDs (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec`, `pure_math_physics`)
   - ZERO em dashes (`—`), en dashes (`–`), or `@`-mentions in markdown
   - ZERO `__pycache__`, `.pyc`, `.log`, or model weights (`WEIGHTS=0`).
8. Publish to public Hugging Face **`ahrazzle/frustrated-quantum-magnet-certificates`** (`repo_type="dataset"`, `private=False`) via `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh` or `hf` CLI (`$HOME/.venvs/aletheia-gpu/bin/hf` / `huggingface_hub` in `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).
9. **Post-Upload Live Verification:**
   - Fetch live dataset metadata (`private=False`, live commit SHA).
   - Download live `README.md` and verify byte-identical SHA-256 + `verify_apros_gate.py --dupes --strict` `0/0`.
   - Download full live repo into a temp dir under `$HOME/.cache/pr_stage/hf_magnets_live_verify/`, run `sha256sum -c SHA256SUMS` (`100% OK`), then delete `$HOME/.cache/pr_stage/hf_magnets_src/` and `$HOME/.cache/pr_stage/hf_magnets_live_verify/` (keeping `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` intact per SOP-13!).
10. Write concise receipt to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_SPIN_LIQUIDS_PUBLISH_RECEIPT.md`
    recording exact live HF URL, commit SHA, `private=False`, source PR commits, file count, total size, `certificates_summary.jsonl` row count, `3x R4` stdout digests, `apros 0/0`, leak scan `0`, live `SHA256SUMS` confirmation, and temp cleanup confirmation.
