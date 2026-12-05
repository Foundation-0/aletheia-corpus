# Mission: Package qwen4-tokgroup (SLQW4PLE + Q5 QSA) for GitHub & Hugging Face Release

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` AND read `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (plus its `references/RESEARCH_MODEL_CARD_TEMPLATE.md` and `scripts/publish_hf_artifact.sh`) BEFORE writing release artifacts.

## Hard Constraints
- **DO NOT push to GitHub or upload to Hugging Face yet!** Both are public targets (`isPrivate==false`, `SOP-11`/`SOP-13`/`SOP-14`), so we build, verify (`3x -I`, `audit-check`), and stage cleanly locally first; an independent non-Claude blinded council will audit right after you finish, and then we ship immediately!
- **ZERO internal IDs** anywhere in release code, READMEs, dataset cards, JSONs, or commit messages (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`).
- **ZERO host paths** (`unix_home_path`), secrets, or weights inside `expedition/`. Stage HF artifacts strictly under `$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/` (`WEIGHTS=0` in `expedition/`).
- **Strict Law-4 Honesty:** Separate (a) **Real `Qwen/Qwen4-35B-A3B@849378c8` tokenizer measurements** (`248,320` vocab, `80.79%` in `35,068` clusters, `22.8%` Arabic dotless-rasm consolidation, `10.03x-14.28x` N-gram-major `4K` page reduction) from (b) **Controlled synthetic weight-regime benchmarks (`Reg-A`/`Reg-B`, `15/15` blind seeds)**, and explicitly note that live real-`layers.1.ple` (`38.15 GiB` BF16) weight validation (`diagnose_real_qwen4_ple.py`) + full `SiliQwen-4-35B-A3B-8GB-B2-Pro` model release runs on cloud silicon next.
- **No bare `assert`s** in production/test code (must pass `-I -B`, `-I -O -B`, `-I -B -W error`).
- Keep your context `<300K`: read targeted slices (`<=120L`), never dump huge JSONs to stdout.

## Source Artifacts to Synthesize
1. `$HOME/Projects/expedition/scratch/QWEN4_LINGUISTIC_TOKENPAGE_PLE.md` & `probe_qwen4_linguistic_ple.py` (`qwen4-tokgroup`)
2. `$HOME/Projects/expedition/scratch/QWEN4_PLE_OPTIMIZATION_EXPEDITION.md` & `probe_qwen4_ple_opt.py` (`qwen4-ple-opt`)
3. `$HOME/Projects/expedition/scratch/QWEN4_QSA_INDEXER_SYNTHESIS.md` & `probe_qwen4_qsa_indexer.py` (`qwen4-qsa-opt`)
4. Existing repos: check `$HOME/Projects/tokenpage` (and `gh repo view Moissanite-Labs/tokenpage --json name,isPrivate,defaultBranchRef,licenseInfo`), `$HOME/Projects/siliqwen` (branch `feat/siliqwen4-bankai-8gb @ 71b4ad73fcae`), and `Foundation-0/bayt-al-hikma` (`fe53f834`) for exact attribution & imports.

## Deliverables (3 Clean Packages, Local Verified)
1. **GitHub Package 1 — `Moissanite-Labs/tokenpage` (new branch `feat/qwen4-linguistic-ple-tokenpage` off latest `origin/main`):**
   - Production module(s) for N-gram-major `TokenPage` PLE paging + `Bayt al-Hikma` cross-script/dotless-rasm/morphological token grouping + `GL(128)^16` whitening + `SLQW4PLE` `64b` binary ABI (`D4`/`E8` auto-gated centroid-residual codec) + `NullModem` exact entropy/RLE accounting + standalone `diagnose_real_qwen4_ple.py` (live Brev/GPU diagnostic for real `Qwen4` `layers.1.ple` weights).
   - Deterministic real-vocab `Qwen4` cluster extractor script + unit/parity test suite (`3x -I` bit-exact, `R5` domain-valid adversarial negative controls).
   - Clean docs/README section with exact attribution (`Qwen/Qwen4-35B-A3B` Apache-2.0, `Foundation-0/bayt-al-hikma`, `Moissanite-Labs/tokenpage`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file_or_dir> --safety-scan --include-host-hygiene` (1 path per invocation). Commit locally on branch (0 pushes).

2. **GitHub Package 2 — `Moissanite-Labs/siliqwen` (branch `feat/siliqwen4-bankai-8gb` on top of `71b4ad73fcae`):**
   - Integrate `SLQW4PLE` (PLE `38.15 -> 3.23-3.83 GiB`, `160 MiB` GPU hot cache + `MXFP8` proj, `B2 Pro` Host RAM `12.56 -> 6.0-6.6 GiB`) AND `Q5` QSA Indexer (`D4+H64` `85 B/t` + `DetReduce` Fix A `0`-ULP + Pre-RoPE `D3`-EMA `3.64-4.00x` fewer scans → `128K` in `8 GiB` VRAM, `256K/1M` tiered) cleanly into `.slqw v4` packer/loader/tests.
   - Update `run_brev_siliqwen4_build.sh` so Step 1 on Brev runs `diagnose_real_qwen4_ple.py` on real `layers.1.ple` (`~60s`) and saves real-weight JSON receipts before full `B2 Pro` quantization/packing.
   - Verify `3x -I` `--cpu-selftest`, `--torch-selftest` (via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` under `host_resource_guard.py --exec --min-mem-gib 4`), `run_brev_siliqwen4_build.sh --dry-run`, and `audit-check --safety-scan --include-host-hygiene PASS`. Commit locally on branch (0 pushes).

3. **Hugging Face Dataset/Artifact Staging — `$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/` (target repo: `ahrazzle/qwen4-linguistic-tokenpage-ple`, dataset repo):**
   - Follow `aletheia-hf-publish` (`SKILL.md` + `publish_hf_artifact.sh --audit-only` or equivalent dry audit).
   - Generate the real `248,320`-token `Qwen/Qwen4-35B-A3B@849378c8` linguistic cluster map (`data/qwen4_linguistic_clusters.parquet` — verify Parquet loads cleanly via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or pyarrow/json fallback if pyarrow missing, plus `data/qwen4_cluster_summary.json`, `data/qwen4_slqw4ple_layout.json`), clean standalone `scripts/build_qwen4_clusters.py` & `scripts/diagnose_real_qwen4_ple.py`, `LICENSE` (Apache-2.0), `NOTICE` (upstream `Qwen4` Apache-2.0 attribution), `README.md` (with proper HF YAML frontmatter, clear real-vocab vs synthetic-weight benchmark table, reproduction commands, zero internal IDs), and `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
   - Verify `0` internal IDs, `0` host paths, `0` secrets, and `audit-check` PASS on text/code files (and SHA-256 on binary `.parquet`).

## Output
Write concise receipt to `$HOME/Projects/expedition/scratch/TOKGROUP_GITHUB_HF_STAGE_RECEIPT.md` with exact branch names, commit SHAs, file lists, `3x -I` test digests, `SHA256SUMS` digests, and `audit-check` results. Post `<=8L / <=1,500 B` `[done]` message to `@coordinator`, then call `swarm_wait`.
