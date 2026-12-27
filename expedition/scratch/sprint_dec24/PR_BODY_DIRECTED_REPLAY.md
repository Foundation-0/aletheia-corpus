Adds `studies/directed-replay-and-quant-cert/`, two standalone clean-room Python standard-library verifiers sitting beside the earlier zero-search verifier study without modifying it. Zero GPU, zero external packages, zero model weights, and zero third-party code from unlicensed or non-commercial repositories.

## Summary

- `verify_directed_replay.py`: exact rational (`fractions.Fraction`, zero floats) $O(L)$ replay of directed seam certificates with two-axis verdicts (`local` vs `source`). Covers `H_64 -> TFP6 -> Q15.16 Peel2 -> contraction cone` (`13` ops, `3L+1` to `L=256`), quotient/localized transport, `10/10` rejected controls, and the `3^8 = 6,561x` skip-seam limit.

- `verify_quant_trigger_and_denoising.py`: tests quantization triggers across `INT4`, `H_64+S63`, `H_64+TFP6`, and secret `H_64*D_s` (`T1` axis, `T2` public-basis, `T3` isotropic `H=30I_64`), exact rational cones (`6/6` forgeries rejected), and `RepDS` vs `DDS` under quantization noise and `l_inf` masks.

- `check.sh` and `SHA256SUMS`: reproducible offline checks in synthetic CI mode (`HF_HUB_CACHE=/nonexistent`), with real cached `Dory-2.0-4B` `L5.k_proj` run digests also documented in `README.md`.

## Verification

- `./check.sh` (`-I -B`, `-I -O -B`, `-I -B -W error`, `HF_HUB_CACHE=/nonexistent`): `verify_directed_replay.py` `ad6410772fc79d665a5f8b66f6a9ed3896d0670d5e75baab3e8eb638ad6c34e2`; `verify_quant_trigger_and_denoising.py` synthetic `82f63757bbde9dbcad02e1de11ca049467a5483ae1d53d6ecdcdd9ad1a1eca29` (cached `Dory-2.0-4B`: `f8306e2eb9e59b8f1ccc32414f0e7a3c6dee99187e068962f32f1be5e95fc90b`).

- Repo CI (`scripts/check_index.py`, `test_corpus_audit.py`, `test_check_index.py`): all pass cleanly (`36 records and 18 notes indexed`, `7/7`, `7/7`).

- Clean-room attribution: MIT/Apache-2.0 conceptual references (`anomalyco/blood`, `higher-category-formalization/lean-formalizations`, `higher-category-formalization/synthetic-and-analytic-higher-categories`); conceptual citations only for non-commercial `gmn` and unlicensed formalization repos (zero code copied).

> Automated posting by agentic team with human oversight.
