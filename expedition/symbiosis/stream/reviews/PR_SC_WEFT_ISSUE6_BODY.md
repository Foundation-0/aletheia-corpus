## Summary

Closes #6 by adding explicit, fail-closed real-weight provenance to Experiments E3, E4, and E5 so synthetic fallback weights can never silently masquerade as verified `roneneldan/TinyStories-1M` weights.

### Changes

1. **Shared fail-closed provenance resolver (`experiments/checkpoint_provenance.py`):**
   - Pins `roneneldan/TinyStories-1M` (`refs/pr/12`, `model.safetensors` SHA-256 `eb9c5893cb5dc6f78b9b5703ab77b9e94f0b056b7bd920c8fa0146c78af5b55b`) and the deterministic synthetic fallback fixture SHA-256 (`cd62ff6e11c703e627bfd8a362aba9fe3a027f1a8dfb08f4ceb976ca8c46fe92`).
   - Adds `RealWeightsRequiredError`, `CheckpointProvenance`, strict `env_requires_real_weights()` (`WEFT_REQUIRE_REAL_WEIGHTS` accepting `0`/`1`/`true`/`false`/`yes`/`no` and failing closed on typos), `discover_tinystories_cache_detailed()` (diagnosing stock `main` caches carrying `pytorch_model.bin` without `model.safetensors` as `tinystories_cache_missing_safetensors_use_refs_pr_12`), and `resolve_experiment_checkpoint()`.
   - When `require_real_weights=True`, `--require-real-weights`, `--expected-sha256`, or `WEFT_REQUIRE_REAL_WEIGHTS=1` is set:
     - Refuses synthetic fallback generation (`REAL_WEIGHTS_REQUIRED`).
     - Rejects synthetic fallback fixtures even if copied into `--checkpoint-dir` or a fake `HF_HOME` snapshot (matched by either SHA-256 or case-insensitive `tokenizer.json` `{"version": "synthetic"}` up to `256 KiB` -> `SYNTHETIC_FIXTURE_REJECTED`).
     - Rejects unpinned `--checkpoint-dir` or unverified HF caches (`UNVERIFIED_CHECKPOINT_SHA256` / `UNVERIFIED_CACHE_SHA256`) and SHA-256 mismatches in constant time via `hmac.compare_digest` (`SHA256_MISMATCH`), and wraps pre-existing destination/OS staging failures into `RealWeightsRequiredError("STAGING_DIR_ERROR", ...)`.
   - Strictly separates known pretrained provenance from caller self-pinning via explicit `pin_source` (`"known_pretrained_pin"` vs `"caller_supplied_pin"` vs `"none"`): `real_weights_verified=True` and `provenance_tier="verified_pretrained_safetensors"` are reserved strictly for `matches_known_tinystories_1m=True`, so caller-supplied SHA pins emit `pin_source="caller_supplied_pin"` and `real_weights_verified=False`.
   - Preserves offline fallback usability when real weights are not required while emitting explicit top-level `is_synthetic_fallback`, `real_weights_verified`, and `weights_provenance` fields in every E3/E4/E5 result payload.
2. **Experiment entrypoints (`experiments/e3_real_checkpoint_smoke.py`, `experiments/e4_asymmetric_quant_packing.py`, `experiments/e5_noise_k0_scaling_and_readout.py`):**
   - Replaces the duplicated checkpoint-resolution block in E3, E4, and E5 with `resolve_experiment_checkpoint(...)`.
   - Adds `--checkpoint-dir`, `--require-real-weights`, and `--expected-sha256` CLI flags to E3, E4, and E5 (exiting with status `2` and an explicit error on `stderr` on `RealWeightsRequiredError`).
   - *(Note on E1, E2, E6, E7: E1, E2, and E7 are inherently synthetic CPU benchmarks with no pretrained-checkpoint fallback path, and E6 already gates live weights behind `WEFT_LIVE_BASE_GGUF`.)*
3. **Tests (`tests/test_real_weights_provenance.py`, `tests/test_experiments.py`):**
   - Adds stdlib-only, zero-bare-`assert` `unittest` suite `tests/test_real_weights_provenance.py` covering env-flag validation, path/file guards (including valid HF blob symlinks, directories, FIFOs), stock `pytorch_model.bin` cache diagnostics, synthetic spoof rejection in both `checkpoint_dir` and `HF_HOME`, SHA-256 pinning, and live E3/E4/E5 CLI + API fail-closed behavior.
   - Adds `_check_weight_provenance_consistent()` to E3/E4/E5 tests in `tests/test_experiments.py` (zero new bare `assert`s) so `WEFT_REQUIRE_REAL_WEIGHTS=1 pytest -v` fails closed whenever real weights are absent.

## Verification

- **3-mode isolated stdlib parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `tests/test_real_weights_provenance.py` passes **`6/6 OK`** in all 3 modes.
- **Live E3/E4/E5 regression tests:** `test_e3`, `test_e4`, and `test_e5` in `tests/test_experiments.py` all pass offline and emit consistent `weights_provenance` metadata (`is_synthetic_fallback: true`, `real_weights_verified: false`).
- **Mutation & `BoolOp` coverage (`experiments/checkpoint_provenance.py`):** **`28/28` (`100.0%`)** guard/boundary mutants and **`44/44` (`100.0%`)** exhaustive AST `BoolOp` (`SWAP` + `SUBCOND_DEL`) mutants killed (`0` survivors).
- **Zero merge conflicts:** `git merge-tree --write-tree` exits `0` against `main` and open PRs `#10` and `#11`.
