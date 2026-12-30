# HF Dataset v2 Update Brief: ahrazzle/frustrated-quantum-magnet-certificates (54 Exact-Rational Certificates Across 6 Lattices)

## Mission (PI ALREADY PRE-APPROVED — EXECUTE AUTONOMOUSLY WITHOUT WAITING FOR CONFIRMATION)

Update our live public Hugging Face dataset **`https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates`** (v1 commit `c32776b68f855310340595829faecd1bd5f1a806`, staging directory `$HOME/hf-releases/frustrated-quantum-magnet-certificates/`) to **v2**, expanding it from `34` exact-rational certificates across `5` lattices to **`54` exact-rational certificates across `6` lattices** by adding the unmodified **`studies/kagome-kitaev-lti-bounds/`** study from live **`Foundation-0/physics0` PR #42** (`branch feat/kagome-kitaev-lti-bounds`, commit `336f43c9bc2a1eacc088f972fabb529c7659eb6d`)!

- **Receipt to write upon completion:** `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_MAGNETS_V2_PUBLISH_RECEIPT.md`

Before editing `README.md` or uploading, read:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`

---

## Step-by-Step Execution Plan

1. **Fetch Verified Source (`Foundation-0/physics0#42`):**
   - Clone `https://github.com/Foundation-0/physics0.git` (`--depth 1 --branch feat/kagome-kitaev-lti-bounds`) into `$HOME/.cache/pr_stage/hf_magnets_v2_src/` (NEVER `/tmp`).
   - Verify HEAD commit SHA equals `336f43c9bc2a1eacc088f972fabb529c7659eb6d` and verify `(cd studies/kagome-kitaev-lti-bounds && sha256sum -c SHA256SUMS)` passes `38/38` OK!
2. **Update Staging Directory (`$HOME/hf-releases/frustrated-quantum-magnet-certificates/`):**
   - Leave existing `heisenberg_2d_frustrated/` (`20` certs, `physics0#40`) and `quantum_spin_liquids/` (`14` certs, `physics0#41`) completely unmodified!
   - Copy `studies/kagome-kitaev-lti-bounds/` UNMODIFIED into `$HOME/hf-releases/frustrated-quantum-magnet-certificates/kagome_kitaev/` (preserving its internal `SHA256SUMS`, all `20` certificates, all `7` Python scripts, all transcripts, `README.md`, `REPORT.md`, `PRIOR_ART.md` — verify `0` `__pycache__` and `0` forbidden weight extensions).
   - Rebuild the top-level **`certificates_summary.jsonl`** to cover ALL **`54`** certificates in deterministic order (`20` from `heisenberg_2d_frustrated/`, `14` from `quantum_spin_liquids/`, `20` from `kagome_kitaev/`), preserving exact JSONL schema & fields, verifying exact totals: **`54` rows**, **`6` lattices** (Square $J_1$-$J_2$, Shastry-Sutherland, Triangular $J_1$-$J_2$, Kagome $J_1$-$J_2$, Honeycomb Kitaev-Heisenberg, and 1D Chain), and exact novelty breakdown **`17` N2 / `14` N1 / `23` N0**! (Verify each tag directly from the 3 subdirectories' exact ground truth — never guess!)
   - Update top-level **`README.md`** (keeping YAML frontmatter clean with `license: apache-2.0` / `cc-by-4.0`, updating counts to `54` certificates across `6` lattices, adding the `kagome_kitaev/` directory table & `Foundation-0/physics0#42` citation, cleanly noting the exact Klein-dual `L = U = -3/8`, pure Kitaev interval, and the `4` robust vs `3` fragile Kagome/KH `N1` points — zero em/en dashes, zero internal IDs, zero host paths, zero model/vendor/CLI names, zero `@`-mentions!).
3. **Verify 3x R4 Parity in Staging (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
   - Run `$HOME/.venvs/aletheia-gpu/bin/python3` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) on:
     - `kagome_kitaev/verify_kagome_kitaev_lti.py` (`20/20 PASS`, `184` PSD blocks)
     - `kagome_kitaev/mutate_kagome_kitaev_lti.py` (`2,096/2,096 killed`)
     - `kagome_kitaev/check_boundaries.py` (`34/34` rejected, `3/3` controls pass)
     - Plus quick `-I -B` sanity verification on `heisenberg_2d_frustrated/` and `quantum_spin_liquids/` verifiers to confirm zero regressions across all 3 subdirectories (`54/54` certs verified)!
   - Confirm exit `0`, `0` stderr bytes, byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`.
4. **Gate Checks & Seal Top-Level `SHA256SUMS`:**
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on top-level `README.md` (full AND YAML-stripped body) -> require **`0` failures, `0` warnings**.
   - Run zero-leak scan across ALL staged files (check `/home/`, `/Users/`, username, `ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-[0-9]`, `AUDIT-`, `Track S`, `kaizen`, `aletheia`, em/en dashes in top-level `README.md`, `@`-mentions in `.md`, `__pycache__`, weight blobs). Note: use `CS-[0-9]` (NOT bare `CS-`) so valid public physics URLs like `ucsc` or `physics-commons` are not false-flagged!
   - Regenerate top-level `SHA256SUMS` (`LC_ALL=C` sorted, relative paths, covering every staged file except top-level `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes `100%` OK.
5. **Upload v2 to Public HF & Re-Verify Live:**
   - Push `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` to `ahrazzle/frustrated-quantum-magnet-certificates` (`repo-type dataset`, public) using `hf` CLI (`$HOME/.venvs/aletheia-gpu/bin/hf` or `publish_hf_artifact.sh` per `aletheia-hf-publish` skill).
   - Fetch live metadata (`private=False`, new live commit SHA, sibling count).
   - Download live `README.md` and confirm byte-identical SHA-256 + `verify_apros_gate.py --dupes --strict` `0/0` (full & YAML-stripped).
   - Download full live repo to `$HOME/.cache/pr_stage/hf_magnets_v2_live_verify/`, run `sha256sum -c SHA256SUMS` (`100%` OK), verify live `certificates_summary.jsonl` has exact `54` rows & exact novelty counts.
   - Delete `$HOME/.cache/pr_stage/hf_magnets_v2_src/` and `$HOME/.cache/pr_stage/hf_magnets_v2_live_verify/` after verification passes. **KEEP `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` intact per SOP-13!**
6. **Write Receipt:**
   - Write complete receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_MAGNETS_V2_PUBLISH_RECEIPT.md` with live URL, v2 commit SHA, `private=False`, total file count & size, `54`-row `certificates_summary.jsonl` breakdown & SHA-256, `3x R4` digests, `apros 0/0` staged & live, zero-leak & live `SHA256SUMS` status, and temp cleanup confirmation.
