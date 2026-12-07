# Shipper Brief: `ship-flag2-siligemma` — LIVE PUBLISH Flagship `#2: SiliGemma-3.0` (`ahrazzle/SiliGemma-3.0` $\leftrightarrow$ `Moissanite-Labs/siligemma`)

## 0. Mandatory Profiles & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`L1..120`) AND `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **CPU-ONLY (ZERO GPU! Another worker owns GPU0 right now — NEVER run CUDA/GPU code!).**
- **STRICTLY FLAGSHIP `#2` (`SiliGemma-3.0`) ONLY** — Flagship `#1` (`ahrazzle/Silqing-2.0`) is ALREADY LIVE! Do NOT touch `SiliQwen-3.0` or `SiliSphere-2.0`.
- **Standalone network commands (`SOP-20`):** Run `git push`, `gh`, and `hf` upload commands standalone (no `&&`/`;`/`||`/`$(...)` chaining around network pushes!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`) or `hf` CLI for HF Hub API calls.
- **ZERO internal IDs** anywhere in HF repo, commit messages, PR title/body, or issue comments (`NO` `Track S*`, `S233`, `S204`, `S200`, `s204`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`, `unix_home_path`). Note: use `gemma4_e4b_farkas_v4.slgb` (NEVER `s204`) everywhere!
- **`CLAIMS-RULING F(c)`:** HF `README.md` + verification receipt carry the live `100 Hz` NVML data with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer; **GitHub `Moissanite-Labs/siligemma` `README.md` / PR MUST contain ZERO laptop power/energy (`W`/`J/tok`/`Wh`) claims!**

## 1. Read Live `Moissanite-Labs/siligemma` Issues (`#1`, `#6`, etc.) First
- Verify `gh api repos/Moissanite-Labs/siligemma --jq .private` == `false`.
- Read open issues (`gh issue list -R Moissanite-Labs/siligemma --state open` and `gh issue view 6 -R Moissanite-Labs/siligemma` plus `#1` if open) so every detail of `siligemma#6` (`"Standard-Stack Release"`) and `silqing#4` (`config.json` + `trackDownloads: true`) is cleanly honored!

## 2. Publish `ahrazzle/SiliGemma-3.0` on Public Hugging Face (`SOP-13`)
1. Confirm `$HOME/hf-releases/staging-siligemma-3.0/` passes `sha256sum -c SHA256SUMS` (`9/9 OK`), `publish_hf_artifact.sh --dry-run PASS`, and has ZERO internal IDs (`grep -iE "s204|s233|s200|track s|exp-q|kg-|sop-|cs-|audit-" README.md NOTICE_UPSTREAM_LICENSE.txt SHA256SUMS config.json` == `0` matches!).
2. Execute live publish via `bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh"` to **`ahrazzle/SiliGemma-3.0`** (public model repo).
3. Verify LIVE on Hugging Face Hub (`https://huggingface.co/api/models/ahrazzle/SiliGemma-3.0`):
   - All `9` files present (`gemma4_e4b_farkas_v4.slgb`, `config.json`, `README.md`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, tokenizer/generation files, receipt),
   - **`config.json` at repo root and `trackDownloads: true` / `untracked_banner=False` verified live!**
   - Inherited Gemma license terms & `siligemma#6` `"Standard-Stack Release"` note cleanly visible, ZERO internal IDs.
4. Update the public HF Flagship Collection **`ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`**:
   - Add `ahrazzle/SiliGemma-3.0` (`item_type="model"`) cleanly via `HfApi().add_collection_item(...)` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).

## 3. Open & Verify Companion GitHub PR on `Moissanite-Labs/siligemma` (`SOP-14`/`15`)
1. Check `gh api repos/Moissanite-Labs/siligemma/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `codeql.yml` if `"configured"`!).
2. Clone `Moissanite-Labs/siligemma` into `$HOME/.cache/ship-siligemma-3/` and create branch `siligemma-3.0-release`.
3. Inspect existing repo structure and integrate the R2-verified SiliGemma-3.0 updates cleanly from `$HOME/Projects/expedition/track-s233-siligemma-v3/` (guided by `SILIGEMMA_REPO_SYNC_NOTES.md` — fix any stale `s204` filename reference to `gemma4_e4b_farkas_v4.slgb`! ZERO internal IDs, ZERO weights/ELF/`.pyc`, ZERO laptop `W`/`J/tok`/`Wh` claims in GitHub `README.md` or PR body, honoring `siligemma#6`!).
4. Run repo CPU tests + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/.cache/ship-siligemma-3" --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/warnings!).
5. Commit with `git commit -s` (DCO sign-off), push branch cleanly (standalone `git -C "$HOME/.cache/ship-siligemma-3" push -u origin siligemma-3.0-release`), open a **NON-DRAFT** PR (`gh pr create`) linking `https://huggingface.co/ahrazzle/SiliGemma-3.0` and referencing/addressing `#6` (and any other open matching issues).
6. Wait for ALL GitHub Actions CI + CodeQL checks on the PR to pass **100% GREEN** (fix cleanly if any CI failure arises; NEVER `--draft`, `--admin`, or `--force`!).
7. Post a clean public release update on `Moissanite-Labs/siligemma#1` (Breakthrough Tracker) and `#6` (if appropriate, `0` internal IDs!).
8. Clean up `$HOME/.cache/ship-siligemma-3/`.

## 4. Handoff
Write receipt `$HOME/Projects/expedition/scratch/PUBLISH_FLAGSHIP_2_SILIGEMMA_RECEIPT.md` (`aletheia audit-check PASS`) and close with `post_message` (`<=8L / <=1,500 B` `[done]` with live HF URL, commit SHA, `trackDownloads` live API value, collection status, PR URL + CI status, issue comment URLs, and receipt SHA-256) + `swarm_wait` in the same final turn.
