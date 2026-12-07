# Shipper Brief: `ship-flag4-holosphere` — LIVE PUBLISH Flagship `#4: SiliSphere-2.0` (`ahrazzle/SiliSphere-2.0` $\leftrightarrow$ `Moissanite-Labs/holosphere`)

## 0. Mandatory Profiles & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`L1..120`) AND `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **CPU-ONLY (ZERO GPU).**
- **STRICTLY FLAGSHIP `#4` (`SiliSphere-2.0`) ONLY** — Flagships `#1` (`ahrazzle/Silqing-2.0`), `#2` (`ahrazzle/SiliGemma-3.0`), and `#3` (`ahrazzle/SiliQwen-3.0`) are ALL ALREADY LIVE in exact strict order!
- **Standalone network commands (`SOP-20`):** Run `git push`, `gh`, and `hf` upload commands standalone (no `&&`/`;`/`||`/`$(...)` chaining around pushes!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`) or `hf` CLI for HF Hub API calls.
- **ZERO internal IDs** anywhere in HF repo, commit messages, PR title/body, or issue comments (`NO` `Track S*`, `S235`, `S224`, `S227`, `S229`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`, `unix_home_path`).
- **`CLAIMS-RULING F(c)`:** HF `README.md` + verification receipt carry live `100 Hz` NVML data with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer AND honest Law-4 disclosure (`4/5` gates passed — BPB `2.5345` (`-0.2006` vs V5), Woodbury `2.41% <= 2.50%`, `B=16` `7.63x`, parity/SECDED/IRIS PASS; `B=1` `2634 < 3500 tok/s` & train VRAM `4.08 > 3.50 GiB` did not meet initial targets); **GitHub `Moissanite-Labs/holosphere` `README.md` / PR MUST contain ZERO laptop power/energy (`W`/`J/tok`/`Wh`) claims!**

## 1. Read Live `Moissanite-Labs/holosphere` Issues (`#5`, `#14`, `#20`, `#22`, `#23`, tracker) First
- Verify `gh api repos/Moissanite-Labs/holosphere --jq .private` == `false`.
- Read open issues (`gh issue list -R Moissanite-Labs/holosphere --state open`) so the PR accurately references/closes ONLY the issues genuinely addressed (e.g., `#5`, `#14`, `#20`, `#22`, `#23` — check each issue live first!).

## 2. Publish `ahrazzle/SiliSphere-2.0` on Public Hugging Face (`SOP-13`)
1. Confirm `$HOME/hf-releases/staging-silisphere-2.0/` passes `sha256sum -c SHA256SUMS` (`9/9 OK`), `run_silisphere2_inference.py --verify --allow-partial-gates PASS` (verify exact flag!), and `publish_hf_artifact.sh --dry-run PASS`.
2. Execute live publish via `bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh"` to **`ahrazzle/SiliSphere-2.0`** (public model repo).
3. Verify LIVE on Hugging Face Hub (`https://huggingface.co/api/models/ahrazzle/SiliSphere-2.0`):
   - All `9` files present (`config.json`, `README.md`, `SHA256SUMS`, `LICENSE`, `.slhs` weights, `run_silisphere2_inference.py`, receipt, tokenizer/modeling files),
   - **`config.json` at repo root (`auto_map` intact!) and `trackDownloads=True` / `untracked_banner=False` verified live!**
   - ZERO internal IDs in live README/receipt; honest Law-4 gate disclosure intact.
4. Update the public HF Flagship Collection **`ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`**:
   - Add `ahrazzle/SiliSphere-2.0` (`item_type="model"`) cleanly via `HfApi().add_collection_item(...)` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) — completing all 4 next-gen flagships in the collection!

## 3. Open & Verify Companion GitHub PR on `Moissanite-Labs/holosphere` (`SOP-14`/`15`)
1. Check `gh api repos/Moissanite-Labs/holosphere/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `codeql.yml` if `"configured"`!).
2. Clone `Moissanite-Labs/holosphere` into `$HOME/.cache/ship-holosphere-2/` and create branch `silisphere-2.0-release`.
3. Inspect existing repo structure and integrate the R2-verified `SiliSphere-2.0` (`HoloSphere-V6 15M`) updates cleanly from `$HOME/Projects/expedition/track-s235-silisphere-v2/` + `$HOME/hf-releases/staging-silisphere-2.0/run_silisphere2_inference.py` (guided by `HOLOSPHERE_REPO_SYNC_NOTES.md`, ZERO internal IDs, ZERO weights/ELF/`.pyc`, ZERO laptop `W`/`J/tok`/`Wh` claims in GitHub `README.md` or PR body!).
4. Run repo CPU tests + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/.cache/ship-holosphere-2" --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/warnings!).
5. Commit with `git commit -s` (DCO sign-off), push branch cleanly (standalone `git -C "$HOME/.cache/ship-holosphere-2" push -u origin silisphere-2.0-release`), open a **NON-DRAFT** PR (`gh pr create`) linking `https://huggingface.co/ahrazzle/SiliSphere-2.0` and accurately referencing/closing matching open issues.
6. Wait for ALL GitHub Actions CI + CodeQL checks on the PR to pass **100% GREEN** (fix cleanly if any CI failure arises; NEVER `--draft`, `--admin`, or `--force`!).
7. Post clean public release update on `Moissanite-Labs/holosphere` Breakthrough Tracker issue (`0` internal IDs!).
8. Clean up `$HOME/.cache/ship-holosphere-2/`.

## 4. Handoff
Write receipt `$HOME/Projects/expedition/scratch/PUBLISH_FLAGSHIP_4_HOLOSPHERE_RECEIPT.md` (`aletheia audit-check PASS`) and close with `post_message` (`<=8L / <=1,500 B` `[done]` with live HF URL, commit SHA, `trackDownloads` live API value, collection status, PR URL + CI status, issue comment URLs, and receipt SHA-256) + `swarm_wait` in the same final turn.
