# Brief: `hf-gemma-audit` — New Live HF Model Audit & Siliquant Alignment (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md`
- Also read skills BEFORE evaluating or drafting any external HF/GitHub prose:
  - `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (`SOP-13`)
  - `$HOME/.agents/skills/hf-cli/SKILL.md`
  - `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24`, mandatory for ALL external prose/cards/PR comments)
- **STRICT `H4` (`0` Claude):** Quantization / LLM release track. NEVER invoke Claude.
- **PI Data-Retention Policy:** Data retention is ON everywhere; no ZDR bans or pre-CLI text scrubbing. Never expose live secrets (`chabi/*`, `.env`, tokens) or host paths (`/home/<user>`) in public outputs.
- **Safety / Sign-Off:** Do NOT modify or push directly to public HF repos without PI approval (`SOP-13`). Audit thoroughly, cross-check exact numbers, and stage any recommended `apros`-polished README patch or siliquant PR link update locally.
- **Host RAM (`K-06`):** Do NOT download multi-GB model weight files (`*.safetensors` / `*.gguf` > 50 MiB). Inspect HF Hub metadata, file listings, SHA256/LFS pointers, `config.json`, `README.md`, and small JSON receipts via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi`).
- **Context Budget (`SOP-20`):** Keep context `<350K`; use targeted slices `<=120L`, never `StartLine=None` on huge files.

## Mission
The PI just reported: **"new model live on hf"** (following earlier context: the MacBook Gemma-27B experiment finished, the model went live on Hugging Face, and companion work is in `Moissanite-Labs/siliquant` PRs `#143` and `#144` / branch `exp/gemma-27b-1e`).

1. **Discover & Inventory the New Live HF Model(s):**
   - Query HF Hub (`HfApi` / `hf`) for recently created/modified models, datasets, and collections under `ahrazzle` AND `Moissanite-Labs` (and check `siliquant#143`, `siliquant#144`, `exp/gemma-27b-1e`, and `$HOME/hf-releases/` for exact repo IDs and new commits/comments since `2026-12-08T15:00Z`).
   - Record exact repo ID(s), latest commit SHA, timestamp, file tree + sizes + LFS SHA256s, tags, license, gated/public status, and model card frontmatter (`YAML`).

2. **Cross-Verify Against Ground-Truth Experiment Artifacts (`Law 3` & `Law 4`):**
   - Compare every metric, architecture detail, quantization spec (`hA16BG128`, `hEBG128`, `hZBG128`, `bpw`, `wdb`, `Wiki KL`, `ab07d1e` `26/26` rows, etc.), base model (`google/gemma-*`), and hardware/compute statement in the live HF model card against:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SILIQUANT_DEC08_AUDIT.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SILIQUANT_EXEC_DEC08.md`
     - `Moissanite-Labs/siliquant` PR `#143`, PR `#144`, and branch `exp/gemma-27b-1e` (fetch/inspect via `gh` / `git`).
   - Check for any discrepancy, missing metric, stale number, or unverified claim.

3. **`SOP-13` (`aletheia-hf-publish`) + `SOP-24` (`apros`) Release Audit:**
   - Check all `SOP-13` release invariants:
     - Upstream license & Gemma Terms of Use attribution (`license`, `base_model`, notice file if required).
     - `0` internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`).
     - `0` host-path literals (`/home/<user>`, `/Users/<user>`), `0` secrets.
     - `SHA256SUMS` / verification receipt / reproducibility commands (exact loader/CLI usage so anyone downloading the model can actually run it!).
     - Hardware/energy metrics & disclaimer if present.
     - `apros` prose check (natural Raz voice, concise, honest scope/caveats, zero AI boilerplate).
   - Check if `siliquant#143` or `#144` have any new team reviews/CI updates or need the live HF link added.

4. **Deliverables:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_GEMMA_AUDIT_DEC08.md` (with top `<=30L` Executive Summary + exact `SOP-13` pass/fail table + exact metric parity table + `siliquant#143/#144` live status).
   - If any HF card improvements/fixes are needed, write a ready-to-upload `apros`-polished candidate card to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HF_GEMMA_CARD_PROPOSED.md` (with diff summary in the audit report) so the PI can approve pushing in 1 line.
   - Final turn MUST call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, exact HF repo ID + SHA, `SOP-13` verdict, and concrete next action) AND `swarm_wait(since=...)` in the same turn. Never emit `tool_calls=[]`.
