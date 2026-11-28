# Worker Brief: `p241-loopedqwen-scout` — Portal 241 (`P241a..c`) Deep Two-Way Symbiotic Excavation (`Looped-Qwen3.8-27B` / `jasontitus/loopedqwen` / `tiltastech` Blog)

## Mission & Strict Resource Constraints (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
- **CPU-ONLY PORTAL EXCAVATION, CODEBASE AUDIT, & TWO-WAY SYMBIOTIC PR DESIGN.**
- **NEVER touch GPU, CUDA, PyTorch model weight downloads (do NOT download the 27B checkpoint!), `epistemic_rag.sqlite`, or `track-s193*`/`s194*`/`s196*`/`s197*`/`s198*`** (`s193-r2-fix-gpu` holds the GPU lock!). Keep RAM `< 512 MiB`.
- **HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` RULE:** NEVER invoke Claude anywhere.
- **Public-only / Zero CAPTCHA bypass:** Verify `isPrivate == false` on all GitHub repos & `private == false` on all HF repos; NEVER bypass any gate/CAPTCHA.
- **Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere.

## Three Target Portals (`Portal 241`: `P241a`, `P241b`, `P241c`)
1. **`P241a` (Technical Blog):** `https://blog.tiltastech.com/projects/looped-qwen38-recurrent-depth/`
   - Fetch full text cleanly (e.g. `curl -fsSL` or Python `urllib` — check HTTP status; if blocked, report honestly without bypassing).
   - Extract ALL exact technical details (base model `Qwen3.8`, recurrent depth block indices, loop adapter/prelude/coda/bridge layers, KV-cache handling across loop steps, training objective/hyperparameters, benchmarks, failure modes, and ALL outbound links!).
2. **`P241b` (Hugging Face Checkpoint & Author Portfolio — `SOP-18`):** `https://huggingface.co/sliderforthewin/Looped-Qwen3.8-27B`
   - Fetch `config.json`, `README.md`, `tokenizer_config.json`, `generation_config.json`, custom modeling `.py` files (if any!), and file list via HF Hub API / `$HOME/.local/bin/hf` (do NOT download giant `.safetensors` shards!).
   - Enumerate ALL public `sliderforthewin` HF repos (`models`, `datasets`, `spaces`, `collections`) per `SOP-18`!
3. **`P241c` (GitHub Repo, ALL Branches/PRs/Issues, & Author Portfolio — `SOP-9` & `SOP-10`):** `https://github.com/jasontitus/loopedqwen`
   - Verify `isPrivate == false` (`gh repo view jasontitus/loopedqwen --json isPrivate,defaultBranchRef,licenseInfo,description 2>/dev/null`).
   - Enumerate **ALL branches** (`gh api repos/jasontitus/loopedqwen/branches --paginate`), **ALL open & recent PRs** (`gh pr list -R jasontitus/loopedqwen --state all --limit 20`), and **ALL open issues** (`gh issue list -R jasontitus/loopedqwen --state all --limit 20`)!
   - Inspect the FULL source tree (`pyproject.toml`/`requirements.txt`, modeling/inference/training/eval/quantization files, tests, exact dependencies & Python/PyTorch/Transformers versions!) via `gh api` or shallow clone into `$HOME/.cache/p241-loopedqwen/`.
   - Scan `jasontitus`'s other public GitHub repos (`isPrivate == false` only!) per `SOP-10` to catch sibling repos/tools!
   - Build a cycle-safe recursive link DAG (`depth 1 -> 2`) saved to `$HOME/Projects/expedition/scratch/p241_loopedqwen_link_dag.json`!

## Required Two-Way Symbiotic Analysis (`$HOME/Projects/expedition/scratch/PORTALS_P241_LOOPEDQWEN.md`)
Write a crisp, evidence-backed engineering blueprint (citing exact file paths, line numbers, commit SHAs, and dependency constraints — zero handwaving, honest `N0`/`N1`/`N2` novelty tags!):

### Direction 1 — INBOUND (What We Pull Into Our Stack: `SiliQwen 2.0` / `sililoop` / `silitrain` / `siliquant` / `SiliGemma`)
- Exact recurrent-depth block design, prelude/core/coda boundaries, input injection / gating / residual normalization, KV-cache sharing across iterations, and training/eval insights from `jasontitus/loopedqwen` + `Looped-Qwen3.8-27B` that we do NOT yet have (or that sharpen our existing `sililoop` / `silitrain` / `SiliQwen 2.0` design!).
- Concrete falsifiable kill-gated experiments (`EXP-Q95`) to test inbound transfers on our RTX 3080 (`Qwen2.5-1.5B` / `Qwen3` / `SiliQwen 2.0`).

### Direction 2 — OUTBOUND (What We Push Back to `jasontitus/loopedqwen` — STRICTLY FORM-A COMPATIBLE!)
**CRITICAL PI CONSTRAINT:** Must maintain **100% compatibility with his exact dependencies, Python/PyTorch/Transformers/vLLM/etc. environment, and repo architecture** (NO custom `.cu`/`sm_86` bare-metal engine requirements, NO heavy new dependencies — pure Form-A drop-in Python/PyTorch/Transformers modules!).
Identify and rank concrete, high-value, clean PR candidates we can build and test against his exact test suite / model architecture:
1. **Audit for any real bugs, edge cases, or numerical/KV/BOS/determinism defects** in `jasontitus/loopedqwen` (with exact file:line citations!).
2. **Pure-PyTorch Drop-In Loop Enhancements from Our Verified `sililoop` / `SiliGemma V2` / `Silqing V2` / `SiliQwen 2.0` Work:**
   - **`LoopCD-Hidden` Zero-Coda Contrastive Decoding** (pure PyTorch inference wrapper — zero weight changes, zero extra deps — benchmarked on his exact loop architecture!).
   - **Spectral-Radius / Riccati-Cayley Damping Guard ($\rho < 0.618$) & Norm-Gated Adaptive Halting** (prevents hidden-state blowup at high recurrence depth $K$, plus `Track S195`'s closed-loop innovation-driven `EchoLock` halting candidate!).
   - **FP32 Massive-Outlier Channel Residual Guard** (generalizing `d_2027` outlier protection to Qwen3.8 looped blocks in pure PyTorch!).
   - **Form-A Standard-PyTorch `U-1` (`Sloane Had.16.3 + Zero-Perm ActGram-EF`) Quantization / Calibration Compatibility Helper** (pure PyTorch/safetensors compatible with his exact loading path so his `27B` model compresses cleanly without requiring our bare-metal runtime!).
   - **Exact PR Implementation Spec (`EXP-Q95b`):** Pick the single highest-impact, cleanest, zero-bloat Form-A PR (or 2 clean modular PRs) respecting his repo style, license, contributing guidelines, and zero-external-dep constraint (do NOT open any external PR yet — produce the verified blueprint + local test plan first so we validate on real code/weights before submitting!).

### `SOP-16` Historical-Corpus Interposition & Living Ledgers (`SOP-7`)
- Run a concise `SOP-16` / Law-5 check (exact rational/iterative convergence recurrences in `bayt-al-hikma`, e.g., al-Kāshī fixed-point iteration vs damped loop convergence — honest transfer or obstruction).
- Append `Portal 241` (`P241a..c`) cleanly to `$HOME/Projects/expedition/cartography/frontier_portals.md`.
- Append `EXP-Q95` (Inbound) and `EXP-Q95b` (Outbound Form-A PR to `jasontitus/loopedqwen`) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTALS_P241_LOOPEDQWEN.md" --safety-scan --include-host-hygiene` -> `PASS (0 leaks)`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 300K` tokens (`rg -n`, `<= 120L` slices).
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (`PORTALS_P241_LOOPEDQWEN.md` + `p241_loopedqwen_link_dag.json` paths & SHA-256s, exact repo commit/license/branches/PRs/deps, top 3 Inbound pulls, top 3 Form-A Outbound PR candidates, `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
