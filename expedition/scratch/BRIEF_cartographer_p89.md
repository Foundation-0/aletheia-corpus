# Worker Brief: `cartographer-p89` — Hyperspheric Fold Pass 89 (`SOP-7` / `SOP-16` / `SOP-22`)

## Mission & Strict Resource Constraints
- Update our living knowledge graph and ledgers for **Hyperspheric Fold Pass 89** covering everything landed since Pass 88 (`Foundation-0/aletheia-corpus#1 @ 90bbf6aa5ebcb692`):
  1. **`SiliSphere` (`HoloSphere-V5 15M`) UNANIMOUS R3 Certification (`PASS | HIGH=0, MED=0, LOW=0`):** `AUDIT-S189-SILISPHERE-V5-R3.md` (`66a481ee...`), `holosphere#21 @ 7d5ab7fd6a`, `ahrazzle/SiliSphere @ 1a9d546f41`, `holosphere#2` comment `7243046006` — **completes `4/4` `SiliQuant Flagships` ALL CERTIFIED `HIGH=0, MED=0 PASS`**!
  2. **8-Layer Custom Stack Capture & Merges:** `Moissanite-Labs/siligemma#5` MERGED (`2a875fae16`), `Moissanite-Labs/silikernels#16` MERGED (`ec422dd4ce`), `Moissanite-Labs/silisense#11` MERGED (`9284518000`), plus live repos `silitrain`, `silitok`, `sililoop`, `silistack`, and green PRs `holosphere#21`, `silqing#2`, `siliquant#129`.
  3. **`Track S190` (`EXP-Q88b` Cellular Weight-Cloud ES & Activation-Weighted Rounding):** `STAGE1_VERDICT.json` (`65f0ed3e...`) — honest `N1` `KILL_FALSIFIED` on cellular ES (`0/3` vs Iso/Rand) & cellular vs random-block ActGram-EF (`+0.0370 dB < +0.10 dB`), PLUS key `N1` structural unlock: **partition-invariant Activation-Gram Error Feedback (`+4.51 dB` Output SQNR on `4.0 bpw A_16`, `Qwen2.5-1.5B WT2 NLL 2.84830 -> 2.70170`)**, spawning **`SOP-22` `U-1` Compositional Unlock (`Sloane Had.16.3` + zero-permutation `ActGram-EF`)** for `Gemma-4-E4B-it` (`Track S193`) & `SiliQwen V2`! Also record the disclosed NVML pre-`__exit__` `avg_power_w` division-by-`1e-6` bug truthfully.
  4. **`Track S191` (`EXP-Q85e` + `EXP-Q85c`, `LuminaBench/solved-conjectures`):** Stage-1 (`00e72b09...`, `10/10` pure-$\mathbb{Q}$ oracles, `97`-v minimal $P_4$-blowup, live `Lean 4.36.0` companion) + R1 non-Claude audit (`AUDIT-S191-LUMINABENCH-R1.md` `1f515d0f...`, `3H/8M/5L`, R2 fix in progress).
  5. **`Track S192` (`EXP-Q84c`, Portals 231–233 `ultrametrica` + `kenwu-lab` + `openai/math`):** Stage-1 (`e350ac9b...`, `250/250` public theorem audit, `CS-09` small-index detector, `W12-OBS-3` lower-bound anchor closed via `oaM` $\underline{R}(T_n) \ge n^{9/4}$, `11/11` `Lean 4.36.0`) + R1 non-Claude audit (`AUDIT-S192-P231-MATH-R1.md` `7921c1d0...`, `5H/9M/6L`, R2 fix in progress).
  6. **Kaizen Cycle `#39` (`scan_count=40`, `b4824`).**
- **DO NOT touch `track-s191-luminabench-exact/` or `track-s192-p231-exact-math/`** (`s191-r2-fix` and `s192-r2-fix` are actively editing those two directories!). Read only their existing audit reports & `AUDIT_LOG.md` entries if needed.
- **Host Resource Guard (`K-06`):** When rebuilding `cartography/epistemic_rag.sqlite` (if using sentence-transformer / embedding model), wrap the rebuild command in:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 300 -- <cmd>`
  Confirm post-exit `nvidia-smi < 50 MiB`.
- **Zero Claude & Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere. Keep context `< 300K` (`rg -n`, `<= 120L` slices, no giant dumps).

## Targets to Update in `$HOME/Projects/expedition/cartography/` & `verification/`
1. `cartography/VALUE_CAPTURE_LEDGER.json` (Pass 89 entry + updated counts/SHAs).
2. `cartography/UNIFIED_OPERATOR_ATLAS.md` (add `ActGram-EF` partition-invariance law, `Spec`/`Proof` blind referee, `CS-09` small-index detector, `oaM` $\underline{R}(T_n) \ge n^{9/4}$ closing `W12-OBS-3`, and `4/4` certified flagships).
3. `cartography/UNLOCK_FRONTIER.md` (`SOP-22`: run `tools/forward_unlock_explorer.py` if available or update cleanly with `U-1` `Had.16.3 + ActGram-EF` for `Track S193` `Gemma-4-E4B-it` and `SiliQwen V2`).
4. `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md` (ensure `Track S190` / `EXP-Q88b` + `SiliSphere` R3 `0/0/0` + `Track S193` `Gemma-4-E4B-it` queue row are cleanly logged with zero duplicates).
5. `cartography/epistemic_rag.sqlite` (rebuild cleanly under `host_resource_guard.py`, verify query self-test returns Pass 89 entries).
6. Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <EACH_UPDATED_MD_OR_JSON_FILE> --safety-scan --include-host-hygiene` (single path per call!) and confirm `0` leaks.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (Pass 89 summary, updated file SHA-256s, RAG row count, `audit-check` PASS, post-exit `nvidia-smi < 50 MiB`) AND call `swarm_wait` in the **same final turn**!
