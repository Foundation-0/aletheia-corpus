# Publish Public HF Dataset `ahrazzle/quantum-error-detection-certificates` (SOP-13 + apros)

**EXECUTION DIRECTIVE:** The PI has ALREADY explicitly pre-approved public Hugging Face publishing for this dataset. Do NOT stop, pause, or ask for confirmation; execute autonomously end-to-end through live upload, post-upload verification, temp cleanup, and receipt writing!

You are staging and publishing the public Hugging Face dataset **`ahrazzle/quantum-error-detection-certificates`** from our live, audited **`Foundation-0/math0` PR #508** (`feat/quantum-error-detection-bounds`, commit `e9d46a85fca8ba3bbf878aa4de4d7def317d9e0c`, directory `studies/quantum-error-detection-bounds/`, 34 files, 14 exact-rational certificates, 212 PSD blocks, `3 N2 / 0 N1 / 11 N0`).

## Mandatory Skills to Read FIRST
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
5. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

## Staging & Packaging Requirements (SOP-13)
1. Stage strictly under `$HOME/hf-releases/quantum-error-detection-certificates/` (keep this staging directory intact post-publish per SOP-13; delete all temporary clones under `$HOME/.cache/pr_stage/` after live verification!).
2. Clone `Foundation-0/math0` (`--depth 1 --branch feat/quantum-error-detection-bounds`) into `$HOME/.cache/pr_stage/hf_qec_src/`, verify HEAD == `e9d46a85fca8ba3bbf878aa4de4d7def317d9e0c`, and copy the exact contents of `studies/quantum-error-detection-bounds/` into `$HOME/hf-releases/quantum-error-detection-certificates/` (preserve exact filenames & relative layout so all verifiers run unmodified out of the root!). Copy upstream `LICENSE` from `Foundation-0/math0` root into staging `LICENSE` (Apache-2.0).
3. Build a schema-clean root **`certificates_summary.jsonl`** containing **14 rows** (one per certificate: `id`, `route`, `n`, `K0`, `upper_bound_U`, `prior_general_U`, `novelty_tag`, `psd_blocks`, `gap_exact`, `certificate_file`, `status`).
4. Run **3x R4 verification** (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3`) inside `$HOME/hf-releases/quantum-error-detection-certificates/` on:
   - `verify_quantum_codes.py` (`14/14` PASS, `212` PSD blocks)
   - `independent_quantum_codes_recheck.py` (`14/14` PASS, zero shared code)
   - `mutate_quantum_codes.py` (`3,645/3,645` killed, `0` survivors)
   - `check_boundaries.py` (`62/62` PASS, `0` uncontrolled exceptions)
   Confirm exit 0, 0 stderr, and byte-identical stdout digests matching `parity.txt`!
5. Write a clear, concise, Raz-voiced Hugging Face dataset card **`README.md`** (replacing/upgrading the copied `README.md` with valid HF dataset YAML frontmatter `license: apache-2.0`, `task_categories`, `tags`, `pretty_name`, `configs` pointing cleanly to `certificates_summary.jsonl`), preserving exact honest accounting:
   - Biased-complement positive operator $R = (1-r^2)I - T + rV = (1-r^2)(I - Q_+ - Q_-) \succeq 0$ + low-weight projector moment reduction, valid for ALL impure, inhomogeneous, nonadditive binary quantum error-detecting codes `((n,K,2))_2`.
   - Honest tally **`3 N2 / 0 N1 / 11 N0`**: provisional `N2` bounds `K_max(21,2)_2 <= 490,511` (`-260`), `K_max(23,2)_2 <= 1,973,833` (`-885`), `K_max(25,2)_2 <= 7,934,974` (`-3,057`) vs Xiang (aiXiv 2612.03867 v2); explicit credit to Physics Commons issue 4203 (`n=9`) and Z. Nie v2.0 (`n=9..19`, unrefereed) for `N0` rows, plus 5 exact controls (`code05 <= 6`, `code10 <= 24`, `AME(4,2)`, `AME(8,3)`, `AME(12,4)`).
   - Links to `Foundation-0/math0#508`, AST purity (`0` floats, `0` `/`, `0` asserts), `2,640/2,640` explicit matrix checks (`stress_operator_proof.py`), and exact offline verification commands.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH full `README.md` and YAML-stripped body, requiring **0 failures AND 0 warnings**!
6. Seal root **`SHA256SUMS`** (`LC_ALL=C` sorted, relative paths, covering EVERY staged file except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` (`100% OK`).
7. Run complete **Zero-Leak & Internal-ID Gate** across ALL staged files (`0` `/home/`, `/Users/`, username; `0` internal IDs `ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-[0-9]|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|quantum_codes_blinded|CANDIDATE-QEC`; `0` em/en dashes; `0` `@`-mentions in `.md`; `WEIGHTS=0`; `0` `__pycache__`).
8. Publish to public Hugging Face **`ahrazzle/quantum-error-detection-certificates`** (`repo_type="dataset"`, `private=False`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` / `hf` CLI (`publish_hf_artifact.sh` or `HfApi`).
9. **Post-Upload Live Verification:**
   - Fetch live dataset metadata (`private=False`, live commit SHA).
   - Download live `README.md` and verify byte-identical SHA-256 + `verify_apros_gate.py --dupes --strict` `0/0`.
   - Download full live repo into `$HOME/.cache/pr_stage/hf_qec_live_verify/`, run `sha256sum -c SHA256SUMS` (`100% OK`), then delete `$HOME/.cache/pr_stage/hf_qec_src/` and `$HOME/.cache/pr_stage/hf_qec_live_verify/` (keeping `$HOME/hf-releases/quantum-error-detection-certificates/` intact per SOP-13!).
10. Write concise receipt to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_QEC_PUBLISH_RECEIPT.md`
    recording exact live HF URL, commit SHA, `private=False`, source PR commit, file count, total size, `certificates_summary.jsonl` row count, `3x R4` stdout digests, `apros 0/0`, leak scan `0`, live `SHA256SUMS` confirmation, and temp cleanup confirmation.
