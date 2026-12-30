# Publish Public Hugging Face Dataset: `ahrazzle/grothendieck-exact-certificates`

**Authorization:** Pre-approved by PI (standing approval for public HF releases of verified artifacts).
**Working/Staging Directory:** `$HOME/hf-releases/grothendieck-exact-certificates/` (STRICT: NEVER store large artifacts or weights inside `$HOME/Projects/expedition/`!).
**Receipt Target:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/HF_GROTHENDIECK_SHIP_RECEIPT.md`

## 1. Mandatory Skills to Read First (ZERO Skips!)
Read these three skills BEFORE staging or uploading anything:
1. `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `$HOME/.agents/skills/hf-cli/SKILL.md`
3. `$HOME/.agents/skills/apros/SKILL.md` (and `$HOME/.agents/skills/apros/references/source-examples.md`)

## 2. Exact Verified Contents to Bundle (From Live `Foundation-0/math0` PRs)
Fetch the exact committed study directories directly from `Foundation-0/math0` (use a clean temporary clone in `$HOME/.cache/pr_stage/hf_grothendieck_src/` and delete it after copying):
1. **`Foundation-0/math0#502`** (Exact-rational real Grothendieck constant lower bounds $K_G(4)$ through $K_G(8)$) -> place under `grothendieck_kg4_kg8_lower_bounds/`
2. **`Foundation-0/math0#504`** (Exact-rational real $K_G^{\mathbb{R}}(9..10)$ + Complex Grothendieck ceilings) -> place under `grothendieck_real910_complex_ceilings/`
3. **`Foundation-0/math0#506`** (Exact-rational two-qubit Werner threshold $v_c \ge 13839711/20000000 = 0.69198555$, $K_G(3) \le 20000000/13839711 < 1.4451168815$, with both independent zero-shared-code verifiers and `148/148` mutation audit) -> place under `grothendieck_kg3_werner_threshold/`

**Inspect the exact branch/directory names of PRs `#502`, `#504`, and `#506` via `gh pr view <num> --repo Foundation-0/math0 --json headRefName,files,title,url` first** so every link, SHA, and numerical bound in the dataset card is 100% verbatim from the committed files!

## 3. Verification Before Upload
1. Inside each of the 3 subdirectories under `$HOME/hf-releases/grothendieck-exact-certificates/`:
   - Run `sha256sum -c SHA256SUMS` -> MUST PASS 100%!
   - Run the primary pure-stdlib zero-float verifier in `-I -B` mode to confirm PASS directly on the staged release tree!
   - Confirm ZERO `/home/` host paths, ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `OPUS-*`, `ASTRA-*`, `#45xx`), ZERO model/CLI/vendor names, ZERO `__pycache__`/`.pyc`, ZERO secrets!
2. Create a top-level `SHA256SUMS` covering all files in `$HOME/hf-releases/grothendieck-exact-certificates/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
3. Include a clean `LICENSE` file (MIT / CC-BY-4.0 matching `Foundation-0/math0` — verify `Foundation-0/math0` license first!).
4. Write a crisp, publication-grade Hugging Face dataset card (`README.md`) with valid YAML frontmatter (`license`, `task_categories`, `tags`, `pretty_name`) and prose in Raz's voice (`apros` compliant):
   - Include a clear summary table of all certified exact-rational bounds across $K_G(3)$ through $K_G(10)$ (real and complex), exact links to `Foundation-0/math0` PRs `#502`, `#504`, `#506`, exact standalone reproduction commands (`python3 -I -B ...`, pure Python standard library, zero external packages), and honest novelty/prior-art citations (including Hirsch et al. 2017, Designolle et al. 2023/2024, etc., verbatim from the committed `PRIOR_ART*.md` files!).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict "$HOME/hf-releases/grothendieck-exact-certificates/README.md"` -> MUST return `0` errors / `0` warnings!
   - Run a zero-leak grep over the entire `$HOME/hf-releases/grothendieck-exact-certificates/` tree -> `0` hits!

## 4. Publish to Hugging Face Hub (`ahrazzle/grothendieck-exact-certificates`)
- Use the `hf` CLI (or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub` — NEVER `/usr/bin/python3`!) per `hf-cli` and `aletheia-hf-publish` skills:
  1. Verify auth (`hf auth whoami`).
  2. Create public dataset repo `ahrazzle/grothendieck-exact-certificates` (`--repo-type dataset`, `--exist-ok`).
  3. Upload `$HOME/hf-releases/grothendieck-exact-certificates/` cleanly (`hf upload ahrazzle/grothendieck-exact-certificates ... --repo-type dataset`).
  4. Verify live upload: list remote files & fetch live `README.md` from Hugging Face, confirm `SHA256SUMS` match local, and run `verify_apros_gate.py --dupes --strict` on the re-fetched live `README.md` -> `0/0`!
- Delete `$HOME/.cache/pr_stage/hf_grothendieck_src/` cleanly after staging.

## 5. Write Receipt
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/HF_GROTHENDIECK_SHIP_RECEIPT.md` recording:
- Live HF URL (`https://huggingface.co/datasets/ahrazzle/grothendieck-exact-certificates`),
- Commit SHA on HF Hub,
- Exact file count & total size,
- `SHA256SUMS` verification counts for all 3 bundled studies + top-level manifest,
- Primary verifier PASS receipts on the staged tree,
- `apros 0/0` verification on both local and re-fetched live HF `README.md`,
- Zero-leak confirmation (`0` host paths / internal IDs / secrets),
- Cleanup confirmation for `$HOME/.cache/pr_stage/hf_grothendieck_src/`.
