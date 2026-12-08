# Brief: `hf-cards-publisher` — Push Approved HF Gemma Fix + 4 Private HALO HF Cards (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- Load skills:
  - `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (`SOP-13`)
  - `$HOME/.agents/skills/hf-cli/SKILL.md`
  - `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24`)
- **PI EXPLICITLY GREENLIT BOTH HF ACTIONS (`2026-12-08T13:18-06:00`):**
  1. Edit live public `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw` as needed.
  2. Push the 4 staged `apros` cards to the 4 **PRIVATE** HALO HF repos (`push_private_hf_cards.sh`).
- **STRICT `H4` (`0` Claude):** NEVER invoke Claude.
- **HARD SAFETY INVARIANTS:**
  - **ZERO multi-GB weight downloads (`K-06`):** Use `huggingface_hub.HfApi` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) / `hf` CLI metadata (`lfs.sha256` / `blob_id`) and text-only downloads.
  - **ALL `5/5` HALO HF repos MUST REMAIN `private=True`** before AND after pushes! NEVER touch `ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2`!
  - **ZERO secrets, ZERO host paths (`/home/<user>`, `/Users/<user>`), ZERO internal expedition IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`).

## Mission
### Part 1 — Fix Live `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw`
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_GEMMA_AUDIT_DEC08.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_GEMMA_CARD_PROPOSED.md` (`cebe4e90ffc7`).
2. Verify `HF_GEMMA_CARD_PROPOSED.md` passes `aletheia audit-check --safety-scan` (`0` secrets/paths/internal IDs) and accurately states:
   - Dequantized `F16` GGUF (`49.09 GiB`, `434` F16 linears = `248` attn + `186` FFN), runs on vanilla upstream `llama.cpp` (`7fe450e19`, no custom fork), true bit-packed would be `~14.82 GiB`.
   - `hA16BG128`: `p=0.25` diagonal imatrix column scaling (ZERO Hadamard; no `block-hadamard` tag), `BG128` = `128` weights/ball, `b560` = `560` code bits/ball (`4.5018` modeled bpw).
   - Matched `--ngl 4` control `file:Q4_K_M-imat@16` (`-9.47 SE` / `-42.40%`), accurate per-row `--ngl` values, inherited Unsloth KV disclosure, `license: gemma`, `vocab_size=262208`, Energy Efficiency & Power Profile section + verbatim disclaimer, natural `apros` prose.
3. Upload the fixed `README.md` to `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw`.
4. Regenerate a clean, **dotfile-free** `SHA256SUMS` (excluding `.gitattributes`, `SHA256SUMS` itself, and any dotfiles!) covering every non-dotfile artifact in the repo using exact SHA-256 hashes (for the `49.09 GiB` GGUF, use the live HF Hub LFS `sha256` verified via `HfApi.repo_info(files_metadata=True)` — DO NOT download the 49 GiB GGUF!; for all small text/JSON files, compute exact local/downloaded SHA-256 matching the live repo bytes after `README.md` upload!). Upload fixed `SHA256SUMS` and verify EVERY single hash in `SHA256SUMS` matches the live repo `files_metadata` 100%!
5. Fix HF Collections:
   - Remove `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw` from `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008`.
   - Keep it in `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` and update its item note with a crisp `apros` note (vanilla `llama.cpp` compatible, `hA16BG128:b560s16` `4.50 bpw` modeled rate stored as dequantized `F16` GGUF, `-9.47 SE` / `-42.40%` Wiki KL vs matched `Q4_K_M-imat@16`).
6. Post-push verify: re-fetch live `README.md`, `SHA256SUMS`, commit SHA, `trackDownloads=True`, `license: gemma`, `block-hadamard` absent, and live collections!

### Part 2 — Push 4 Staged `apros` Cards to the 4 PRIVATE HALO HF Repos
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WC_WRITEUP_DEC08.md` and locate `push_private_hf_cards.sh` (`d9b85178`) + the 4 audited `apros` cards (`63c4d095/06af2a9d/78b37130/c33fc50f`).
2. Confirm `0` secrets/paths/internal IDs on all 4 cards, execute the upload to the 4 **PRIVATE** HALO repos (`ahrazzle/gemma-4-31b-it-orthtriad-lora`, `ahrazzle/muse-glimmer-30b-orthtriad-lora`, + both dataset repos), and update any `SHA256SUMS` / `verification_receipt.json` inside those repos if present so hashes remain 100% consistent!
3. **MANDATORY POST-PUSH PRIVACY CHECK:** Query `HfApi` on all `5` HALO HF repos and confirm EVERY ONE has **`private == True`**, and **`ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2`** head SHA is unchanged (`6a3f60923c1c`)!

## Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HF_CARDS_PUBLISH_DEC08.md` (`<=30L` receipt with every live HF repo ID, new commit SHA, collection IDs, `SHA256SUMS` check verdict, `5/5 private=True` check).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, live SHAs, verdicts) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
