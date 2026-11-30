# `Moissanite-Labs/silqing#4` — Full Text & Engineering Requirements

- **Issue URL:** `https://github.com/Moissanite-Labs/silqing/issues/4`
- **State:** `open` (`comments: 0`, `labels: []`)
- **Author:** `@zero-aska`
- **Created / Updated:** `2026-11-29T23:04:42Z` / `2026-11-29T23:04:42Z`
- **Linked PRs / Branches in `Moissanite-Labs/silqing`:** None directly linked on timeline (`0` timeline events on `#4`). Sibling open items in repo: PR `#2` (`silqing-v2` @ `e2afdae57a6d8432621d02220535d7ccd6ccdcc0` -> `main` @ `9fa33b768bf6f6442a31894944e70068de819340`), Issue `#1` (Breakthrough Tracker), Issue `#3` (Follow-ups from proof review of `#2`).
- **Title:** `HF upload checklist: include root config.json so Hub download tracking is active`

---

## Verbatim Issue Body

```markdown
## Oversight

[`ahrazzle/Silqing`](https://huggingface.co/ahrazzle/Silqing) was uploaded with `library_name: custom-cuda` and no root `config.json`. Because Hugging Face Hub only tracks downloads for repositories without a built-in library rule when a standard config file (such as `config.json`) is present and fetched, the Hub displayed `"Downloads are not tracked for this model"` (`trackDownloads: false`) and did not count downloads from the initial release.

By contrast, [`ahrazzle/SiliGemma-2.0`](https://huggingface.co/ahrazzle/SiliGemma-2.0) and [`ahrazzle/SiliQwen-2.0`](https://huggingface.co/ahrazzle/SiliQwen-2.0) use the same `library_name: custom-cuda` tag and track downloads normally because both include the base model's `config.json` at the repo root.

## Fix Applied

- Committed `config.json` (2,722 bytes, exact copy from [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini/raw/main/config.json)) to [`ahrazzle/Silqing`](https://huggingface.co/ahrazzle/Silqing) in commit [`8102497a`](https://huggingface.co/ahrazzle/Silqing/commit/8102497a5f40966d0a48f156c46a94d22274e8ba).
- Verified live on the model page that `trackDownloads` switched to `true` and the `"Downloads are not tracked"` banner is gone.
- Existing checksummed files (`SHA256SUMS`, `silqing_verification_receipt.json`, `inkling2_formb.slqi`, tokenizer files) were left untouched.

## Checklist for Future HF Uploads

- Include a root `config.json` (e.g., copied from the base model) in every Hugging Face release package—including `custom-cuda` / bare-metal binary repos—so Hub download tracking is active from day one.
- Keep the README download command fetching the full repo (`hf download <repo> --local-dir ...`) or explicitly fetching `config.json` alongside the weights.
- Note: Hub does not backfill downloads from before `config.json` was added, so catching this before the initial upload matters.
```

---

## Extracted Requirements, Bugs & Design Constraints for Next `SiliQing` Release

1. **Mandatory Root `config.json` on Day One (No Backfill):** Every HF staging directory (e.g., `$HOME/hf-releases/staging-silqing-*`) and HF upload for `custom-cuda` / bare-metal `.slqi` releases MUST include a root `config.json` (copied from `thinkingmachines/Inkling-2-Mini` or matching the architecture config) before initial publish. Hugging Face Hub only enables `trackDownloads: true` when a recognized standard config file is present and fetched, and never backfills prior downloads.
2. **Download-Tracking Parity with Sibling Flagships:** `ahrazzle/SiliGemma-2.0` and `ahrazzle/SiliQwen-2.0` both use `library_name: custom-cuda` and track downloads properly specifically because they ship root `config.json`. Any HF pre-upload gate (`SOP-13`) for `SiliQing` must assert `config.json` presence in the staging bundle and verify `trackDownloads == true` post-upload.
3. **README & Client Fetch Discipline:** Keep the HF model card `README.md` download snippet pulling the full repo (`hf download <repo> --local-dir ...`) or explicitly fetching `config.json` alongside `.slqi` weights so Hub download counters increment on user pulls.
4. **Checksum & Local Staging Sync Gap Observed Today:**
   - Live HF `ahrazzle/Silqing` HEAD is now `8102497a5f40966d0a48f156c46a94d22274e8ba` (`2026-11-29T22:58:50Z`, `11` files incl. `config.json` `2,722` B).
   - Because `config.json` was hot-committed to HF without touching `SHA256SUMS`, HF `SHA256SUMS` currently hashes only `8` files (excluding `config.json`), `$HOME/hf-releases/staging-silqing-1.0/` still has `9` local files without `config.json`, and `VALUE_CAPTURE_LEDGER.json` still pins the previous HF commit `2303a7aafa7bb58b50a942e72874027daa20908e`.
   - For the next `SiliQing` flagship release, generate `config.json` inside the local staging directory *before* computing `SHA256SUMS` and `silqing_verification_receipt.json` (`file_sha256` manifest) so `config.json` is checksum-bound end-to-end.
5. **Companion Open Constraints in `Moissanite-Labs/silqing`:**
   - Issue `#3` (proof review follow-ups on `#2` @ `e2afdae5`): keep uncontrolled laptop throughput/energy disclosures intact (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), bind README/receipt benchmark figures in `verify_silqing.py --check` if published, and avoid implying `silqing` V2 is Lean-certified unless pointing to an explicit verified receipt SHA.
   - `code-scanning/default-setup` on `Moissanite-Labs/silqing` is currently `not-configured` and PR `#2` (`silqing-v2`) remains open against `main` (`V1` pre-audit head `9fa33b768bf6f6442a31894944e70068de819340`).
