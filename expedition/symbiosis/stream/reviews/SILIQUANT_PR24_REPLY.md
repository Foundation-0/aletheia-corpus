Thank you for the thorough review on `28ca241a` — all four blocking defects are now closed in fast-forward commit `91b64feaffaf69e6ee0e905a02cee967d9e3a730`:

1. **Whole-group scale-slot accounting (`siliquant_leech_shaping_r2.py`):**
   - Replaced prorated scale-slot accounting (`7.5` slots) with exact whole 128-value scale groups (`scale_slots = (n_total + 127) // 128 = 8` for the `16 x 64` matrix):
     `bpw_split = Fraction(16 * 64 + 28 * 120 + 16 * 8, 1024) = 4512 / 1024 = 4.40625 bpw` in-place (and `4576 / 1024 = 4.46875 bpw < 4.500 bpw` with the explicit 64-bit column bitmap).
   - Regenerated `studies/expedition-lattice-spectral-symbiosis/siliquant_leech_shaping_r2_certificate.json` (`canonical_sha256`: `47f8e3cdbc96c90a6ba9b2c28f343549b0ac5b72115c23d8bfc0e9496ada8f86`, file/stdout SHA-256 `43a8d77a934bc150618c0622b588efdcbbef0bbb18de5c83dd6bc3d61fb88be9`) and updated `studies/expedition-lattice-spectral-symbiosis/README.md` (also correcting the `128 x 64` -> `16 x 64` matrix-size typo).

2. **Semantic verification, pinned identity, and narrowed `--live` docs (`check_048_audit059_independent.py`):**
   - `verify_standalone` now pins `PINNED_CANONICAL_SHA256` (`4abe60205f6b6a43762a19711d4a72936ca34e67cf751410a825ef1e7f478289`), both upstream repo HEAD SHAs, and all `15` HTML page SHA-256 digests (`PINNED_PAGE_SHA256`), validated with strict lowercase ASCII hex checks prior to `hmac.compare_digest`.
   - `verify_certificate_semantics` derives all `part1`–`part5` recomputations directly from the supplied certificate fields (including `part3.layer_joins` L15/L19 exact hypergeometric & two-block stratified convolutions, `top40_linf_outliers_in_col_lt_512`, `q08_24layer_column_anisotropy`, `cross_layer_residual_axis_u15_u19`, `exp8_paired_mcnemar_1152_problems`, `part4`, and `part5`), so deleting `layer_joins` or tampering any summary field is rejected semantically even when `expected_sha256=None`, as well as by the identity pin in default mode.
   - Added Group 7 in `test_qwen_neuron_map_r5.py` (`7/7` groups PASS) verifying `7` re-signed semantic-tamper payloads (`empty_layer_joins`, `corrupt_top40_count`, `corrupt_middle_layers`, `corrupt_residual_axis`, `corrupt_mcnemar`, `corrupt_upstream_head_sha`, `corrupt_page_digest`) fail under both unpinned and pinned `verify_standalone`.
   - Narrowed `--live` documentation in `check_048_audit059_independent.py`, `studies/expedition-neuron-homology-unlock/README.md`, and `QWEN_NEURON_MAP_UNLOCK_REPORT.md` to clearly distinguish `check_048_audit059_independent.py --live` (HEAD SHAs/cleanliness, AST bare-asserts, all `15` HTML page digests, direct `q08.html` boundary layers and `base_l15`/`base_l19` `.npy` sub-$2^{-16}$ counts, raw Flint JSON row counts, optional `siliquant` README quote) from full 13-model/`.npz`/Gemma live extraction in `qwen_neuron_map_bridge.py --live`. `qwen_neuron_map_certificate.json` remains byte-identical.

3. **Hypergeometric feasibility bounds in `permutation_null_enrichment_exact` (`neuron_homology_exact.py`):**
   - Enforced `k_min = max(0, k_draw + total_targets - n_pop)` and `k_max = min(k_draw, total_targets)`, rejecting `obs < k_min or obs > k_max` with `ValueError`.
   - Replaced the impossible `[1], 1, 1, 0` fixture with feasible boundary assertions and added negative controls for both impossible boundaries (`([0,0,0], 1, 2, 1)`, `([1,1,0], 1, 2, 0)`, `([1,0,0], 1, 2, 2)`, `([1], 1, 1, 0)`) in `test_qwen_neuron_map_r5.py`.
   - `neuron_homology_exact.py` achieves `24/24` (`100.0%`, `0` survived) under `aletheia v2.0.0 mutate --max-mutants 0` and `9/9` (`100.0%`) under exhaustive AST `BoolOp` inversion.

4. **Read-only `--check-cert` and fail-closed `--write-cert` (`siliquant_lattice_symbiosis.py` & `siliquant_leech_shaping_r2.py`):**
   - Added read-only `--check-cert <path>` (exits `1` on mismatch, missing file, or symlink) and hardened `--write-cert <path>` to verify byte-for-byte parity when `<path>` already exists, exiting `1` without overwriting on mismatch unless `--force` is explicitly passed.
   - Updated `studies/expedition-lattice-spectral-symbiosis/README.md` to match.

### Verification Receipts (`91b64feaffaf69e6ee0e905a02cee967d9e3a730`)

```bash
# Neuron homology study (4/4 isolated -I modes bit-identical):
cd studies/expedition-neuron-homology-unlock
python3 -I -O -B -W error qwen_neuron_map_bridge.py --json | sha256sum
# d61f2dc4536ff13937caad0c116477479f56bb318ad3a83a28f4bda193efc372
python3 -I -O -B -W error test_qwen_neuron_map_r5.py | sha256sum
# 7ed5ee3594c196eb122aa3cf3090368ab37cbf29cad522d468847d3ce409becd
python3 -I -O -B -W error check_048_audit059_independent.py | sha256sum
# d2295af083202a39d2ac4e3d33420846988a8bf77044c5154a162b518bf9561b

# Lattice-spectral symbiosis study (4/4 isolated -I modes bit-identical + read-only --check-cert):
cd ../expedition-lattice-spectral-symbiosis
python3 -I -O -B -W error siliquant_lattice_symbiosis.py --check-cert siliquant_symbiosis_certificate.json --json | sha256sum
# 10125fdda88be6749c5e08d0a5f33eb002f23014dd4e6c6f51d84d26ddc7004c
python3 -I -O -B -W error siliquant_leech_shaping_r2.py --check-cert siliquant_leech_shaping_r2_certificate.json --json | sha256sum
# 43a8d77a934bc150618c0622b588efdcbbef0bbb18de5c83dd6bc3d61fb88be9
```
