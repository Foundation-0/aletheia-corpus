You are executing a targeted SOP-9 / SOP-10 / SOP-18 deep excavation of high-signal branches and sibling repositories of GitHub user `jschmied` (all H4-restricted ML/inference systems — non-Claude track).

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/`
Write your concise technical excavation receipt (`<=90` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/NANO_EXCAVATE_JSCHMIED_DEEP_RECEIPT.md`

### Exact Targets to Fetch (read-only via `gh api` / `gh repo clone --depth 1` into `/tmp/jschmied_deep` and delete `/tmp/jschmied_deep` on finish!)
1. **`jschmied` repo list:** Re-fetch `gh api "users/jschmied/repos?per_page=100" --jq '.[] | {name, description, language, stargazers_count, fork, default_branch, updated_at}'` and save to `jschmied_repos_full.json`.
2. **`jschmied/slrn` Priority-1 Branches (`SOP-9`):** Inspect diffs / READMEs / docs / key Python modules on:
   - `adapter-stage1-interface`
   - `adapter-stage2-kv-format`
   - `adapter-stage2-kv-transplant`
   - `adapter-stage2-kv-workspace`
   (Compare each against `main` via `gh api repos/jschmied/slrn/compare/main...<branch>` or shallow branch checkout.)
   Specifically extract: how does `slrn` represent KV-transplant / cartridge format / cross-executor alignment? Does it already address `O(d)` gauge alignment / Procrustes / shared canonical basis, OR does it leave that open?
3. **`jschmied/HKV` (or `HorizonKV` — check exact repo name in `jschmied_repos_full.json`):** Fetch README + core operator code. Compare directly against `ashhart/HKV` (which we previously excavated) to establish whether it is a fork, independent convergence, or different operator (Law-4 novelty & prior-art accounting!).
4. **`jschmied/TensorFold` and `jschmied/TFQ`:** Fetch READMEs, exact math/quantization/kernel operators, hardware targets (Apple Silicon MLX / CUDA / Zig), benchmarks, and open issues/branches/PRs. Check for any direct cross-pollination with `SphereMap v4` / `EquiQuant` / M1 Max Metal kernels.
5. **SOP-19 Interposition:** Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "jschmied_deep_slrn_hkv_tfq" --text "<domain-stripped bare operators>" --json > INTERPOSE_JSCHMIED_DEEP.json` and report the pillar hits.
6. **Zero external GitHub writes!** Do NOT comment, open issues, or open PRs. If a clean technical suggestion or bug fix is discovered, log it strictly in the receipt for PI review.

Clean up `/tmp/jschmied_deep` before exiting.
