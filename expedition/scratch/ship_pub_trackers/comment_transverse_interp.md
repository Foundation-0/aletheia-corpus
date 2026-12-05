### `[VERIFIED — MIXED_PARTIAL_FALSIFICATION_AT_SCALE]` 14B–31B Transverse Interpretability Scale-Up (`scale-14b-31b/`) — PR #10

- **PR & Commit:** https://github.com/Moissanite-Labs/transverse-interp/pull/10 (`feat/exp-ti-scale-01 @ e8dc896e54bd`)
- **Models & Hardware:** `Qwen/Qwen3-14B`, `google/gemma-4-26B-A4B-it`, `google/gemma-4-31B-it` on `NVIDIA H200 141GB` (`839.2 s`, `$1.0584`, `avg_power=284.42 W`, `66.3008 Wh`).
- **Preregistered Kill-Gate Outcomes (`1/3` Promoted, Zero Waivers):**
  - **Gate 1 (`W_white` cross-family alignment): `PROMOTE`** — `90.85%` mean closure (`88.34%` min, range `88.34%–93.53%`) across `Train=6,952 / Val=1,721 / Test=3,381` disjoint aligned tokens vs `-58.90%` worst shuffled null.
  - **Gate 2 (Gemma-4 KV-sharing non-normality drop): `FALSIFIED_AT_SCALE`** — `0` KV-shared layers in `26B-A4B` and `31B`; flat normalized commutator non-normality holds after unscaling `layer_scalar`.
  - **Gate 3 (`Had.16.3` vs `Block-H4` / `RandOrth16` `4.50 bpw`): `FALSIFIED_AT_SCALE`** — beats `Block-H4` `1/3` (`gemma-4-31B`) and `RandOrth16` `0/3` on clamped peak drop (`0.0361` vs `0.0403` / `0.0000`), while reducing covariance spectral drift `3/3`.
  - **Numerical Controls:** unnormalized `H_4`/`H_16`/`Had.16.3` `0.00000000` BF16 ortho error vs `H_8` `0.00060422`; Gemma-4 `512.0` proportional RoPE parity `max_abs_err=4.300e-08`.
- **Verification:** `SHA256SUMS` `4/4 OK` (payload `sha256:27cfc9fc658ecc11015724eb1fe1d4dc6c9a31d39419b3c8562c70c12aa00468`), `3x -I` offline verifier replay, independent Round-2 review `PASS` (`P0=0, P1=0`).
- *Energy Disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
