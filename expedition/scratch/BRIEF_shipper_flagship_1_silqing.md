# Shipper Brief: `shipper-flagship-1-silqing` — LIVE PUBLISH Flagship `#1: Silqing-2.0` (`ahrazzle/Silqing-2.0` $\leftrightarrow$ `Moissanite-Labs/silqing`)

## 0. Mandatory Profiles & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`L1..120`) AND `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **CPU-ONLY (ZERO GPU! Another worker owns GPU0 right now — NEVER run CUDA/GPU code!).**
- **STRICTLY FLAGSHIP `#1` (`Silqing-2.0`) ONLY** — DO NOT publish `SiliGemma-3.0`, `SiliQwen-3.0`, or `SiliSphere-2.0`!
- **Standalone network commands (`SOP-20`):** Run `git push`, `gh`, and `hf` upload commands standalone (no `&&`/`;`/`||`/`$(...)` chaining around network pushes!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`) or `hf` CLI for HF Hub API calls.
- **ZERO internal IDs** anywhere in HF repo, commit messages, PR title/body, or issue comments (`NO` `Track S*`, `S232`, `S185`, `S216`, `P223a`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`, `unix_home_path`).
- **`CLAIMS-RULING F(c)`:** HF `README.md` + `silqing_verification_receipt.json` carry the live `100 Hz` NVML data with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer; **GitHub `Moissanite-Labs/silqing` `README.md` / PR MUST contain ZERO laptop power/energy (`W`/`J/tok`/`Wh`) claims!**

## 1. Read Live `Moissanite-Labs/silqing` Issues (`#2`, `#3`, `#4`) First
- Verify `gh api repos/Moissanite-Labs/silqing --jq .private` == `false`.
- Read open issues (`gh issue list -R Moissanite-Labs/silqing --state open` and `gh issue view 2`, `3`, `4` `-R Moissanite-Labs/silqing`) so every requirement of `#2`, `#3`, and `#4` (HF `config.json` + `trackDownloads: true`!) is satisfied cleanly.

## 2. Publish `ahrazzle/Silqing-2.0` on Public Hugging Face (`SOP-13`)
1. Confirm `$HOME/hf-releases/staging-silqing-2.0/` passes `sha256sum -c SHA256SUMS` (`9/9 OK`) and `publish_hf_artifact.sh --dry-run PASS`.
2. Check `bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --help` and execute the live publish to **`ahrazzle/Silqing-2.0`** (public model repo).
3. Verify LIVE on Hugging Face Hub (`https://huggingface.co/api/models/ahrazzle/Silqing-2.0`):
   - All `9` files present (`config.json`, `README.md`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `silqing_verification_receipt.json`, `.slqi` weights, tokenizer files),
   - **`config.json` at repo root and `trackDownloads` verified (`!= false`, check `config` / `downloads` metadata live!)**,
   - Re-verify `README.md` on HF has `0` internal IDs and `0` host paths.
4. Update the public HF Flagship Collection **`ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`**:
   - Inspect current items via `HfApi().get_collection("ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008")` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).
   - Add `ahrazzle/Silqing-2.0` (`item_type="model"`) cleanly to the collection!
   - Also check `ahrazzle/Silqing` (v1): if `silqing#4` notes `ahrazzle/Silqing` lacked root `config.json`, check whether `ahrazzle/Silqing` already has a `config.json` — if missing, upload the exact verified `config.json` to `ahrazzle/Silqing` too (and add a 2-line upgrade notice banner at top of `ahrazzle/Silqing/README.md` linking to `ahrazzle/Silqing-2.0`) so BOTH v1 and v2 satisfy `silqing#4`!

## 3. Open & Verify Companion GitHub PR on `Moissanite-Labs/silqing` (`SOP-14`/`15`)
1. Check `gh api repos/Moissanite-Labs/silqing/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `codeql.yml` if `"configured"`!).
2. Clone `Moissanite-Labs/silqing` into `$HOME/.cache/ship-silqing-2/` and create branch `silqing-2.0-release`.
3. Inspect existing repo structure and integrate the R5-verified Silqing-2.0 updates cleanly from `$HOME/Projects/expedition/track-s232-silqing-v2/` (guided by `SILQING_REPO_SYNC_NOTES.md`, ZERO internal IDs, ZERO weights/ELF/`.pyc`, ZERO laptop `W`/`J/tok`/`Wh` claims in GitHub `README.md` or PR body, addressing `#2`, `#3`, and `#4`!).
4. Run repo CPU tests + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/.cache/ship-silqing-2" --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/warnings!).
5. Commit with `git commit -s` (DCO sign-off), push branch cleanly (standalone `git -C "$HOME/.cache/ship-silqing-2" push -u origin silqing-2.0-release`), open a **NON-DRAFT** PR (`gh pr create`) linking `https://huggingface.co/ahrazzle/Silqing-2.0` and referencing/closing `#2`, `#3`, `#4`.
6. Wait for ALL GitHub Actions CI + CodeQL checks on the PR to pass **100% GREEN** (fix cleanly if any CI failure arises; NEVER `--draft`, `--admin`, or `--force`!).
7. Post a clean public release note on `Moissanite-Labs/silqing#4` (confirming live `config.json` + `trackDownloads` verified on `ahrazzle/Silqing-2.0` and PR link) + Breakthrough Tracker issue if open (`0` internal IDs!).
8. Clean up `$HOME/.cache/ship-silqing-2/`.

## 4. Handoff
Write receipt `$HOME/Projects/expedition/scratch/PUBLISH_FLAGSHIP_1_SILQING_RECEIPT.md` (`aletheia audit-check PASS`) and close with `post_message` (`<=8L / <=1,500 B` `[done]` with live HF URL, commit SHA, `trackDownloads` live API value, collection status, PR URL + CI status, `#4` comment URL, and receipt SHA-256) + `swarm_wait` in the same final turn.
