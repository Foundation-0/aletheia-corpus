# Task: Publish Companion Public Hugging Face Dataset `ahrazzle/tournament-flag-algebra-certificates`

You are a CPU-only verification, dataset-card gating, and Hugging Face Hub publishing worker (`CUDA_VISIBLE_DEVICES=""` at all times).

## Mandatory Skills (READ ALL THREE BEFORE ACTING!)
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Source & Target
- Source GitHub branch (exact audited & verified commit `2d1a7ac30e4e75f35c575f91de085a53c8526904`):
  - Repo: `https://github.com/Foundation-0/math0.git`
  - Branch: `feat/tournament-flag-algebra-certificates`
  - Subdirectory: `studies/tournament-flag-algebra-certificates/`
  - Live PR URL to reference in dataset card: `https://github.com/Foundation-0/math0/pull/507`
- Local staging directory (per SOP-13): `$HOME/hf-releases/tournament-flag-algebra-certificates/`
- Target Hugging Face Dataset repo (public): `ahrazzle/tournament-flag-algebra-certificates` (repo type: `dataset`)
- Receipt to write on completion: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_FLAG_ALGEBRAS_PUBLISH_RECEIPT.md`

## Strict Rules
1. **Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `hf` CLI** (NEVER `/usr/bin/python3` for `huggingface_hub` calls; note `HF_HUB_OFFLINE` must NOT be set when uploading!).
2. **ZERO LEAKS & `apros 0/0`**:
   - Across ALL files in `$HOME/hf-releases/tournament-flag-algebra-certificates/` (including `README.md` dataset card, `SHA256SUMS`, certificates, scripts, transcripts): ZERO host paths (`/home/`, `/Users/`, username), ZERO internal IDs (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec`, `pure_math_physics`), ZERO em dashes (`—`) or en dashes (`–`), ZERO `@`-mentions!
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on the dataset card `README.md` (body below YAML frontmatter AND full file if supported — strip YAML header to a temp check file if needed so the prose itself passes `0/0` cleanly!).
   - Follow license/attribution requirements cleanly (MIT / CC-BY-4.0 consistent with `Foundation-0/math0` and `ahrazzle/grothendieck-exact-certificates` — check `ahrazzle/grothendieck-exact-certificates` card format via `hf` CLI if helpful for exact dataset-card YAML conventions!).
3. **Carry Honest Scientific Scope & Disclosures**:
   - Exact closed-form theorem **$I(G_3) = 7/64$** (halving prior `7/32`) with exact 15-block PSD dual over all `456` unlabeled (`2,097,152` labeled) 7-tournaments, exact equality on precisely the `10` locally transitive 7-tournaments, quantitative stability (`slack >= 0.00917 > 1/125`, rank-one weight `1/1000` PSD), and carousel limit uniqueness via Coregliano (arXiv:1503.04124v2 `#page=13`, Lemma 3.2).
   - 3 additional `N2` certificates (`P7` gap `< 2.151e-9`, `other7`, `E7` with explicit disclosure of Sikora-Kuc v3 App. B uncertified numerical `1.7` vs certified `64*U_E7 ~ 1.8843`), 1 `N1` (`E5`), and 7 `N0` controls (`Reg7`, `C3`, `Mantel`, `two_triples`, `sandwich`, `twotop`, `cone`).
   - All 4 pure-stdlib verifiers included (`verify_flag_algebras.py`, zero-shared-code `independent_flag_algebras_recheck.py`, `mutate_flag_algebras.py` `1,547/1,547` killed, `check_boundaries.py` `97/97` PASS).
   - Provide a compact `certificates_summary.jsonl` (12 rows, one per certificate, with exact rational string `L`, `U`, `tight_count`, `novelty_tag`, `certificate_path`, `sha256`) so the HF Dataset Viewer renders a clean, browsable table right on the Hub page!

## Step-by-Step Procedure
1. Clone `Foundation-0/math0` branch `feat/tournament-flag-algebra-certificates` into `$HOME/.cache/pr_stage/hf_flag_algebras_src/`, verify commit `2d1a7ac30e4e75f35c575f91de085a53c8526904`.
2. Stage cleanly into `$HOME/hf-releases/tournament-flag-algebra-certificates/`:
   - Copy all files from `studies/tournament-flag-algebra-certificates/` (keep `REPORT.md`, `PRIOR_ART.md`, `certificates/*.json`, `verify_flag_algebras.py`, `independent_flag_algebras_recheck.py`, `mutate_flag_algebras.py`, `check_boundaries.py`, `generate_flag_algebras.py`, `audit_flag_algebras.sh`, transcripts; rename study `README.md` or fold cleanly into the HF dataset card `README.md` with proper YAML metadata so nothing is duplicated or confusing!).
   - Generate `certificates_summary.jsonl` (12 clean JSONL records derived deterministically from `certificates/*.json` and `verification.txt`) for the HF Dataset Viewer.
   - Write the public HF dataset card `README.md` (proper YAML frontmatter + clean Raz-voice prose passing `apros 0/0`, linking to `https://github.com/Foundation-0/math0/pull/507`).
   - Re-verify `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_flag_algebras.py`, `independent_flag_algebras_recheck.py`, `mutate_flag_algebras.py`, `check_boundaries.py` inside `$HOME/hf-releases/tournament-flag-algebra-certificates/` (confirm exact matching digests and `0` stderr!).
   - Generate fresh `SHA256SUMS` (sorted `LC_ALL=C`, covering every staged file except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Run `apros 0/0` gate + strict zero-leak scan (`0` hits!).
3. Create/update public HF dataset repo `ahrazzle/tournament-flag-algebra-certificates` and upload `$HOME/hf-releases/tournament-flag-algebra-certificates/` cleanly (use `aletheia-hf-publish` / `hf` CLI cleanly, excluding `.git` or `__pycache__`).
4. Post-upload live verification:
   - Fetch the live commit SHA and live `README.md` from Hugging Face Hub (`ahrazzle/tournament-flag-algebra-certificates`), verify `apros 0/0` + zero leaks on the live `README.md`, and verify remote file list matches staged `SHA256SUMS` count!
5. Remove temporary `$HOME/.cache/pr_stage/hf_flag_algebras_src/` (keep `$HOME/hf-releases/tournament-flag-algebra-certificates/` cleanly staged per SOP-13).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_FLAG_ALGEBRAS_PUBLISH_RECEIPT.md` with live HF URL (`https://huggingface.co/datasets/ahrazzle/tournament-flag-algebra-certificates`), HF commit SHA, file count, total size, `3x R4` digests, `apros 0/0` results (staged + live re-fetched), and zero-leak verification.
