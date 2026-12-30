# Brief: SOP-15 Breakthrough Tracker Updates across 4 Public Repositories (Dec 30 Wave)

## 0. Scope & Mandate
CPU-only GitHub issue/comment updates across four owned public repositories (`Foundation-0/quotient-lp-bounds`, `Foundation-0/physics0`, `Foundation-0/math0`, `Moissanite-Labs/kernels`).
Do NOT touch code branches, do NOT merge PRs, and do NOT open issues on third-party repos.

## 1. Mandatory External Writing & Zero-Leak Hygiene (HARD GATE)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if needed) before drafting any public GitHub text.
Every single issue body and comment body MUST pass BOTH before posting (staged `.md` file) AND after posting (live re-fetched via `gh issue view` / `gh api`):
1. `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` -> **0 fail / 0 warn**!
2. **ZERO leaks:**
   - ZERO `/home/<user>` host paths or local scratch directories,
   - ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `Track S*`, `AUDIT-*`, `WAVE_SYNC*`),
   - ZERO model/vendor/CLI/workflow names (`claude`, `opus`, `codex`, `astra`, `gemini`, `neon`, `mistral`, `vibe`, `openai`, `anthropic`, `deepmind`, `aletheia`),
   - ZERO em dashes (`—`) or en dashes (`–`) — use plain ASCII hyphens `-` or punctuation instead,
   - ZERO `@`-mentions (write plain usernames like `ahrazzle` without `@`).
3. **Attribution footer:** End every issue body and comment body with the exact final line:
   `Posted via an automated research workflow on behalf of ahrazzle.`
4. **Verify live facts before writing:** Run `gh pr view <num> --repo <owner>/<repo> --json title,state,headRefOid,url` on every PR you cite, and verify exact Hugging Face URLs/revisions so every PR number, title, commit SHA (short 8-char or full), and novelty tag (`N0` / `N1_provisional` / `N2_provisional`) is 100% faithful to live PRs!

## 2. Exact Four Tracker Targets
1. **`Foundation-0/quotient-lp-bounds` — Comment on existing Tracker Issue `#13`:**
   - Inspect `#13` first (`gh issue view 13 --repo Foundation-0/quotient-lp-bounds`) to match its tone/format.
   - Log **PR #52** (`studies/spherical-codes-exact-3pt-sdp/`, `18` exact-rational Bachoc-Vallentin 3-point SDP + SOS certificates [`11` provisional `N2`, `7` `N0`] + `11/11` infinite-degree Delsarte LP obstructions, `75/75` mutations, `3x R4` deterministic pure-stdlib verification) and its companion public Hugging Face dataset `https://huggingface.co/datasets/ahrazzle/spherical-codes-exact-certificates` (`Apache-2.0`, revision `260649e0`).
2. **`Foundation-0/physics0` — Open NEW Breakthrough Tracker Issue** (first verify with `gh issue list --repo Foundation-0/physics0` that no tracker issue exists yet):
   - Title: `Breakthrough Tracker` (clean, matching sibling repos).
   - Log **PR #40**, **PR #41**, and **PR #42** (verify exact titles, SHAs, and scope via `gh pr view` for each — covering the 1D/2D frustrated quantum magnet LTI exact-rational certificate wave across 6 lattices) and companion public Hugging Face dataset `https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates` (v2, revision `6585a3e1`).
3. **`Foundation-0/math0` — Comment on existing Tracker Issue `#54`:**
   - Inspect `#54` first (`gh issue view 54 --repo Foundation-0/math0`) to match its tone/format.
   - Log **PR #505**, **PR #506**, **PR #507**, **PR #508** (verify exact titles, SHAs, and novelty tags via `gh pr view` for each — including quantum error detection/correction bounds and exact tournament flag algebra certificates) plus check `gh pr list --repo Foundation-0/math0 --limit 5` to include **PR #509** if already opened, AND companion public Hugging Face datasets `https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates` (`f7bedee3`) and `https://huggingface.co/datasets/ahrazzle/tournament-flag-algebra-certificates`.
4. **`Moissanite-Labs/kernels` — Comment on existing Tracker Issue `#24`:**
   - Inspect `#24` first (`gh issue view 24 --repo Moissanite-Labs/kernels`) to match its tone/format.
   - Log **PR #98**, **PR #99**, **PR #100**, **PR #101** (`studies/complexspinor-epistemic-polarity-256k/`, `613/613` mutations, honest falsification of scratch epistemic-polarity gating), and **PR #102** (`studies/pretrained-graph-epigate-256k/`, `352/352` mutations, frozen `SmolLM2-360M` rescuing poisoned `256K` from `161/576` to `533/576` with `0/4,520` decoys and flat `824.73 MiB` VRAM vs full attention OOM at `112,237` tokens; verify exact SHAs/titles via `gh pr view`). Note: do NOT link unrelated magnets HF dataset in `kernels#24`!

## 3. Standalone Push/Post Hygiene & Live Verification
- Run every `gh issue create` / `gh issue comment` cleanly as a standalone command (no chained `&&` on mutating `gh` calls).
- After posting each comment/issue, re-fetch the live posted text via `gh api` or `gh issue view --json body,comments`, save to a temp file in the working directory, run `verify_apros_gate.py --dupes --strict` on the live re-fetched text (`0 fail / 0 warn`), and confirm zero leaks! Clean up temp files when done.

## 4. Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOP15_TRACKERS_DEC30_RECEIPT.md` listing:
- Exact live URLs for all 4 tracker posts (`quotient-lp-bounds#13` comment URL, new `physics0` issue URL, `math0#54` comment URL, `kernels#24` comment URL),
- Exact `verify_apros_gate.py --dupes --strict` results (staged & live re-fetched: `0 fail / 0 warn`),
- Zero-leak scan confirmation (`0` hits).
