# Brief: `opti-build-v1` (Build & Verify Initial Results + Codebase in `Foundation-0/wc-opti` — HALO `opt-*` Play A)

## Mission
Build, locally verify (CPU + Lean 4.36.0 + `silitok` real CPU benchmark!), and push the **initial working optimization codebase, real Day-1 CPU/Lean results, and Modal (`H100/H200/B200`) `Halo 1.3.0` cloud benchmark runner** into the private team repo **`$HOME/Projects/wc-opti` (`Foundation-0/wc-opti`)** so our external collaborators can review real code, real baseline numbers, and give concrete feedback!

## Strict Safety, Hardware & Rule Guardrails (`SOP-20` / `K-06` / `H4`)
1. **CPU-ONLY LOCALLY (`K-06`):** `@fix-q129-3e` holds the local RTX 3080 right now. **DO NOT run CUDA/PyTorch GPU workloads on the local GPU!** Run pure CPU Python/NumPy/PyTorch-CPU/Arrow/`silitok`, Lean 4.36.0 (`lake build`), and static inspection only (`CUDA_VISIBLE_DEVICES=""`!).
2. **NO CLAUDE (`H4`):** Never invoke Claude on ML/optimization/kernel work.
3. **ZERO LEAKS:** Zero secrets, API keys, credit codes, `unix_home_path` leaks, `[REDACTED_EXCLUDED:peer_doc]` peer doc, or `[REDACTED_EXCLUDED:recon_ref]` notes. Confirm `isPrivate == true` on `Foundation-0/wc-opti`.
4. **GITHUB APP 50-BRANCH DISCIPLINE:** Work cleanly on ONE feature branch (e.g. `feat/opti-v1-foundation`) or cleanly structured commits on `main` (let's commit cleanly on `feat/opti-v1-foundation` + open a crisp PR into `main` OR fast-forward to `main` — actually, since this is our initial repo population for team feedback AND `wc-opti` only has 1 commit on `main`, let's push cleanly to `main` with clear modular commits so collaborators see everything immediately on landing, while keeping branch count near 1 of 50!).
5. **Standalone Git/GH Commands (`SOP-20`):** Run `git -C ... push` and `gh` commands standalone (no `&&`/`;`/`||`/`$(...)`). `PYTHONDONTWRITEBYTECODE=1`.

## Concrete Deliverables to Build & Verify in `$HOME/Projects/wc-opti`
1. **Clone/Inspect `whitecircle/halo@competition` (`v1.3.0`) Read-Only** (into `/tmp/halo-ref-opti`, delete temp or keep outside repo — NEVER commit `whitecircle/halo` verbatim; maintain clean Apache-2.0 modular overlay!):
   - Read exact `opt-*` benchmark CLI, `GluCombine` (`#267`), `FrozenBank`, `*-cpu16` tokenization/packing pipeline, supported `opt-gemma` / `opt-inkling` configs, and `<30m` rerun scoring script!
   - Record exact pinned `whitecircle/halo` commit SHA & baseline profile targets in `docs/BASELINE_AUDIT.md`.
2. **Modular SiliStack Optimization Overlay (`src/wc_opti/`, each module `<150 LoC`, toggleable, Apache-2.0):**
   - `src/wc_opti/glu_combine.py`: Clean 1-GEMM `[gate|up]` fusion + `softcapped_silu` / GeGLU fused operator (PyTorch + Triton kernel ready for `PyTorch 2.11 + cu130` on `H100/H200/B200`), with deterministic CPU numerical-parity verification (`max|Δfwd|`, `max|Δgrad|` vs reference `GluCombine`!).
   - `src/wc_opti/frozen_bank_cache.py`: Clean `FrozenBank` caching layer eliminating HALO's `9s/19s` cold/recompute gap (with exact hash-keyed invalidation & equivalence test!).
   - `src/wc_opti/silitok_pack.py`: Clean `silitok` / Arrow zero-copy CPU tokenization & sequence-packing drop-in for `*-cpu16`! Locate our existing `silitok` implementation (`$HOME/Projects/` / `Moissanite-Labs/silitok` if present, or clean Arrow/Rust/Cython/NumPy vectorized packer) and **run a REAL Day-1 CPU benchmark (`tokens/sec` & wall-time speedup vs HALO baseline packer on identical synthetic/real text corpus, `3x` deterministic runs!)** -> save verified JSON + Markdown table in `results/DAY1_CPU_PACK_AND_PARITY.md` & `results/day1_baseline_metrics.json`!
   - `src/wc_opti/nvml_harness.py`: Clean `20 Hz` NVML J/step + step-time + E2E geomean telemetry wrapper (with `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`).
3. **Cloud GPU Launch Harness (`infra/modal_opti_bench.py` + `infra/nebius_run.sh`):**
   - Ready-to-run **Modal** script (`H100`, `H200`, `B200` selectable, `PyTorch 2.11 + cu130`, `Halo 1.3.0`, `<30m` budget guard, pulls `whitecircle/halo@competition`, applies toggleable `wc_opti` waterfall `[baseline, +glu, +frozen_bank, +silitok, +all]`, outputs exact E2E geomean + single-step + LoC + parity JSON!).
   - Validate Python syntax + dry-run CLI locally (`--dry-run`). Also check if `modal` CLI is installed in a clean venv or system (`uv tool` / pip check — do NOT touch `.venvs/aletheia-gpu`!).
4. **Pure-`Init` Lean 4.36.0 Equivalence Certificate (`lean/OptiEquiv.lean`):**
   - Compact, zero-Mathlib, zero-`Classical.choice` Lean 4.36.0 module proving exact algebraic equivalence of `[gate|up]` row-block GEMM concatenation/splitting and `FrozenBank` memoization invariance + `VerifyAxioms.lean` (`#print axioms`, live `lake build` PASS!).
5. **Comprehensive Deterministic Test Suite (`tests/test_opti_v1.py`):**
   - `3x -I -B` bit-identical PASS covering `glu_combine` fwd+bwd numerical parity, `frozen_bank_cache` hit/miss invariance, `silitok_pack` token-id bit-exact parity vs baseline, R5 negative controls (deliberately broken kernel/cache caught!), and LoC budget report (`<150 LoC` per module!).
6. **GitHub Team Update:**
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene` (0 findings/leaks; clean `.lake` build artifacts or `.gitignore` them — zero binary/ELF/`.olean` committed!).
   - Push cleanly to `Foundation-0/wc-opti` `main`, post a crisp Day-1 status & results comment on **`Foundation-0/wc-opti#2`** asking the team for feedback on the modules, baseline audit, Lean equivalence cert, and which `opt-*` target (`opt-gemma` / `opt-inkling`) to fire FIRST once Modal/Nebius auth is active!
   - Save receipt to `$HOME/Projects/expedition/scratch/WC_OPTI_V1_RECEIPT.md` + append `verification/AUDIT_LOG.md`.

## Handoff (`SOP-17`)
In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + commit SHA + Day-1 CPU/parity/Lean numbers + Issue `#2` URL + exact cloud auth needed + receipt SHA) and `swarm_wait` in the same turn.
