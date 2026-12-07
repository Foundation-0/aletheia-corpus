# Shipper Brief: `ship-flag3-siliqwen` — LIVE PUBLISH Flagship `#3: SiliQwen-3.0` (`ahrazzle/SiliQwen-3.0` $\leftrightarrow$ `Moissanite-Labs/siliqwen`)

## 0. Mandatory Profiles & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`L1..120`) AND `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md` (`L1..120`).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **CPU-ONLY (ZERO GPU).**
- **STRICTLY FLAGSHIP `#3` (`SiliQwen-3.0`) ONLY** — Flagships `#1` (`ahrazzle/Silqing-2.0`) and `#2` (`ahrazzle/SiliGemma-3.0`) are ALREADY LIVE! Do NOT touch `SiliSphere-2.0` (which publishes strictly 4th after you finish!).
- **Standalone network commands (`SOP-20`):** Run `git push`, `gh`, and `hf` upload commands standalone (no `&&`/`;`/`||`/`$(...)` chaining around pushes!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (NEVER `/usr/bin/python3`) or `hf` CLI for HF Hub API calls.
- **ZERO internal IDs** anywhere in HF repo, commit messages, PR title/body, or issue comments (`NO` `Track S*`, `S234`, `S220`, `S223`, `S225`, `S194`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`, `unix_home_path`).
- **`CLAIMS-RULING F(c)`:** HF `README.md` + `verification_receipt.json` carry live `100 Hz` NVML data with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer; **GitHub `Moissanite-Labs/siliqwen` `README.md` / PR MUST contain ZERO laptop power/energy (`W`/`J/tok`/`Wh`) claims!**

## 1. Read Live `Moissanite-Labs/siliqwen` Issues (`#1`, `#3`, etc.) First
- Verify `gh api repos/Moissanite-Labs/siliqwen --jq .private` == `false`.
- Read open issues (`gh issue list -R Moissanite-Labs/siliqwen --state open` and `gh issue view 3 -R Moissanite-Labs/siliqwen` plus `#1` if open) so every detail of `siliqwen#3` is addressed cleanly!

## 2. Publish `ahrazzle/SiliQwen-3.0` on Public Hugging Face (`SOP-13`)
1. Confirm `$HOME/hf-releases/staging-siliqwen-3.0/` passes `sha256sum -c SHA256SUMS` (`12/12 OK`), `run_siliqwen3_inference.py --verify PASS`, and `publish_hf_artifact.sh --dry-run PASS`.
2. Execute live publish via `bash "$HOME/.gemini/config/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh"` to **`ahrazzle/SiliQwen-3.0`** (public model repo).
3. Verify LIVE on Hugging Face Hub (`https://huggingface.co/api/models/ahrazzle/SiliQwen-3.0`):
   - All `12` files present (`config.json`, `README.md`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `run_siliqwen3_inference.py`, `verification_receipt.json`, `.slqw` weights, tokenizer files),
   - **`config.json` at repo root (`19/19` Bartleby parity: `rope_theta=1e6`, `max_position_embeddings=32768`) and `trackDownloads=True` / `untracked_banner=False` verified live!**
   - ZERO internal IDs in live README/receipt.
4. Update the public HF Flagship Collection **`ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`**:
   - Add `ahrazzle/SiliQwen-3.0` (`item_type="model"`) cleanly via `HfApi().add_collection_item(...)` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).

## 3. Open & Verify Companion GitHub PR on `Moissanite-Labs/siliqwen` (`SOP-14`/`15`)
1. Check `gh api repos/Moissanite-Labs/siliqwen/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `codeql.yml` if `"configured"`!).
2. Clone `Moissanite-Labs/siliqwen` into `$HOME/.cache/ship-siliqwen-3/` and create branch `siliqwen-3.0-release`.
3. Inspect existing repo structure and integrate the R6-verified SiliQwen-3.0 updates cleanly from `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/run_siliqwen3_inference.py` (guided by `SILIQWEN_REPO_SYNC_NOTES.md`, ZERO internal IDs, ZERO weights/ELF/`.pyc`, ZERO laptop `W`/`J/tok`/`Wh` claims in GitHub `README.md` or PR body, addressing `#3`!).
4. Run repo CPU tests + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/.cache/ship-siliqwen-3" --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/warnings!).
5. Commit with `git commit -s` (DCO sign-off), push branch cleanly (standalone `git -C "$HOME/.cache/ship-siliqwen-3" push -u origin siliqwen-3.0-release`), open a **NON-DRAFT** PR (`gh pr create`) linking `https://huggingface.co/ahrazzle/SiliQwen-3.0` and closing `#3` (if `#3` matches; check live issue first!).
6. Wait for ALL GitHub Actions CI + CodeQL checks on the PR to pass **100% GREEN** (fix cleanly if any CI failure arises; NEVER `--draft`, `--admin`, or `--force`!).
7. Post clean public release updates on `Moissanite-Labs/siliqwen#1` (Breakthrough Tracker) and `#3` (`0` internal IDs!).
8. Clean up `$HOME/.cache/ship-siliqwen-3/`.

## 4. Handoff
Write receipt `$HOME/Projects/expedition/scratch/PUBLISH_FLAGSHIP_3_SILIQWEN_RECEIPT.md` (`aletheia audit-check PASS`) and close with `post_message` (`<=8L / <=1,500 B` `[done]` with live HF URL, commit SHA, `trackDownloads` live API value, collection status, PR URL + CI status, issue comment URLs, and receipt SHA-256) + `swarm_wait` in the same final turn.
