## Summary

Adds **`scale-14b-31b/`**, a reproducible 14B–31B scale-up empirical benchmark (`Qwen/Qwen3-14B`, `google/gemma-4-26B-A4B-it`, and `google/gemma-4-31B-it` on `NVIDIA H200 141GB`) with exact SHA-256 receipts (`SHA256SUMS`), full measured JSON outputs (`results.json`), GPU runner (`run_modal_scale.py`), and hardened 3-mode isolated offline verifier (`verify_scale.py`).

### Preregistered Kill-Gate Outcomes (`MIXED_PARTIAL_FALSIFICATION_AT_SCALE`, `1/3` Promoted)
1. **Gate 1 — Cross-Family `W_white` Alignment (`>= 50%` closure, `<= 5%` shuffled null): `PROMOTE`**
   - Mean cross-family closure **`90.85%`** (min **`88.34%`**, range `88.34%–93.53%`) across all four `Qwen3-14B <-> Gemma-4 (26B-A4B / 31B)` ordered pairs versus worst shuffled null **`-58.90%`**.
   - Disjoint 1-to-1 aligned token corpus: `Train=6,952 / Val=1,721 / Test=3,381` (`word_overlap=0`, `stem4_overlap=0`, `passage_overlap=0`).
2. **Gate 2 — Gemma-4 Non-Normality KV-Sharing Drop (`>= 2.0x`): `FALSIFIED_AT_SCALE`**
   - Neither `gemma-4-26B-A4B-it` (`0` KV-shared layers) nor `gemma-4-31B-it` (`0` KV-shared layers) exhibits the small-scale KV-sharing drop; unscaling `layer_scalar` confirms the falsification is invariant to per-layer scaling (`E2B-Frac` ratio `0.95x`/`1.03x` on `26B-A4B`, `0.89x`/`1.02x` on `31B`).
3. **Gate 3 — `Had.16.3` vs `Block-H4` / `RandOrth16` Peak Drop (`4.50 bpw`, `g=32`): `FALSIFIED_AT_SCALE`**
   - `Had.16.3` beats `Block-H4` on `1/3` models (`gemma-4-31B-it`: `0.1083` vs `0.1208`) and `RandOrth16` on `0/3` models (`mean_clamped_drop`: `Had.16.3 = 0.0361`, `Block-H4 = 0.0403`, `RandOrth16 = 0.0000`), while reducing peak covariance spectral drift `3/3` (`Had < H4`).
4. **Companion Numerical Controls:**
   - Unnormalized `H_4`, `H_16`, and `Had.16.3` achieve exact `0.00000000` BF16 orthogonality/cast error versus `0.00060422` for normalized `H_8`.
   - Gemma-4 `512.0` proportional RoPE parity verified (`max_abs_err = 4.300e-08`, `parity_ok = True`).

### Compute & Energy Profile
- **Hardware & Cost:** `NVIDIA H200 141GB`, wall time `839.2 s`, estimated spend `$1.0584` (strictly within `$2.50` cap; `HF_HUB_OFFLINE=True`, read-only volume).
- **NVML Telemetry:** average power `284.42 W`, total energy `66.3008 Wh`, peak temperature `59.0 C`, peak VRAM `106.25 GiB`, `throttle_mask=0x5`, `fatal_hw_bits=0x0`, `telemetry_complete=True`.
- *Energy Disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

### Scope & Limitations
- Reports both positive (`Gate 1 PROMOTE`) and falsified (`Gate 2`, `Gate 3 FALSIFIED_AT_SCALE`) outcomes transparently without retroactive gate changes.
- `henrici_nn_*` measures dimensionless normalized Frobenius commutator non-normality on the `8x8` QR-projected residual update Jacobian (explicitly distinguished in `scale-14b-31b/REPORT.md` from Schur Henrici departure and unnormalized commutator norms).

### Verification
- `sha256sum -c scale-14b-31b/SHA256SUMS`: `4/4 OK` (`REPORT.md`, `results.json`, `run_modal_scale.py`, `verify_scale.py`; payload `sha256:27cfc9fc658ecc11015724eb1fe1d4dc6c9a31d39419b3c8562c70c12aa00468`).
- Independent multi-architecture Round-2 review: `PASS` (`P0=0, P1=0`), `3x -I` isolated replay verified, `0` bare `assert`s, `0` leaks, `0` host paths, 100% disjoint from open PRs `#6`, `#7`, `#8`.
