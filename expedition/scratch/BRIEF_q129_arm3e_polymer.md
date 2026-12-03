# Brief: `q129-arm3e-polymer` (SOLE GPU WORKER — Track S261 / Q129-Arm3-E Simplex Polymerization Live Experiment)

## Mission
Execute the preregistered **`Q129-Arm3-E`** live GPU experiment specified in `$HOME/Projects/expedition/scratch/SIMPLEX_POLYMERIZATION_BLUEPRINT.md` inside a NEW isolated directory `$HOME/Projects/expedition/track-s261-transverse-interp/arm3e_simplex_polymer/` — testing the exact polymerized hypotheses unifying our `GL(d)` / `W_white` / `FP` / `Henrici` framework with Simplex/Karkada geometry:
- **`E1` (`c→r` + `GL(d)` × `W_white` / `FP` / `rd_all`):** Compare raw Euclidean vs `W_white` unembedding pullback vs `rd_all`/full-prefix patching across character/counting & structural transfer tasks on local `Qwen2.5-1.5B` (Base & Instruct), `Gemma-4-E2B`, and `Inkling-2-Mini` (**SKIP `SmolLM2` completely**!).
- **`E2` (`SAE b_dec` / Affine Bias × `TDT` + Quantized `P=8/4/2` Harmonic Warp):** Test quantized vs BF16 geometry (`Qwen2.5-1.5B` Base vs local `SiliQwen 2.0`, and `Gemma-4-E2B` vs local `SiliGemma V2` if cached on disk — verify exact local HF cache paths first, never download multi-GB models!).
- **`E4` (`M*` Helper Subspaces × Non-Normal Henrici Amplification):** Test helper-direction / rank-1 / subspace dynamics against `Gemma-4-E2B` `20.4x` Henrici vs `Qwen2.5-1.5B` & `Inkling-2-Mini`.

## Strict Rules, Integrity & Host Guard (`K-06` / `SOP-20` / Law 3–5)
1. Load profiles ONLY from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and `profiles/engineer.md` (bounded slices).
2. **NEVER edit ANY sealed parent/sibling anchors** (`PREREG_Q129.md`, `PRIOR_ART_AND_GAP_AUDIT_Q129.md`, `arm1..arm4`, `arm3b`, `arm3c`, `arm3d_whitened_platos_key/`).
3. **1-Pass GPU & Low-RAM Staged Discipline (`K-06`):**
   - Inspect how `arm3d_whitened_platos_key/` stayed at `RSS <= 2.2 GiB` and `VRAM <= 4.5 GiB` (staged subprocesses per model, lazy `torch`/`scipy`, `20 Hz` NVML telemetry with `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`, `host_resource_guard.py --exec --require-gpu-idle`, chunked logits `<8 GiB`, `expandable_segments:True`, `nvidia-smi < 50 MiB` post-exit, `memory_allocated() == 0`).
   - Run `--cpu-selftest` + `<=2` `--torch-selftest` BEFORE touching live BF16 GPU weights!
   - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1` for cached local models; check exact local cache paths first).
4. **Zero-Leak Splits & Full Verifier Rigor (`R1–R5`):**
   - Write frozen `PREREG_ARM3E.md` BEFORE running live GPU experiments (explicit falsifiable kill gates `KG_3E_1..4`, matched nulls, block/cluster p-values, strict global disjointness across all splits including prose/content/stems!).
   - Build standalone `arm3e_verify.py` enforcing strict JSON typing (`type(x) is int`, `allow_nan=False`, `_strict_json_eq`), domain-valid R5 negative controls hitting real verifier checks (`0` self-throws/early range masks), live re-derivation of `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `3x -I -B --check --test` bit-identical determinism.
   - Zero `.pyc`, `.pt`, `.npy`, `.npz`, ELF, or `unix_home_path` leaks in `expedition/`; pass `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <dir> --safety-scan --include-host-hygiene`.
5. **Licensing Hygiene:** `simplex-safety/character-counts` has `license:null` — strictly **clean-room** original code & prompts; zero copied code!

## Outputs & Handoff (`SOP-17`)
1. Archive complete experiment + `PREREG_ARM3E.md`, `arm3e_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` in `$HOME/Projects/expedition/track-s261-transverse-interp/arm3e_simplex_polymer/`.
2. Append concise timestamped receipt + SHA-256s to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (and verify `audit_log_tail.md` hygiene).
3. Verify `nvidia-smi < 50 MiB` post-exit and `0` temp staging leaks.
4. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + `KG_3E_1..4` verdicts + key numbers + GPU/RAM peak + SHAs) and `swarm_wait` in the same turn.
