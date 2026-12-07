You are an independent blinded external auditor performing a READ-ONLY pre-publication Hugging Face release audit of `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/` prior to public upload to `ahrazzle/caelis-v1`.

Read ALL text/JSON/Python/Markdown files in `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/`:
1. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/README.md`
2. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/config.json`
3. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/configuration_caelis.py`
4. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/modeling_caelis.py`
5. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/caelis_interpose.py`
6. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/eval_report.json`
7. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/nvml_telemetry.json`
8. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/verification_receipt.json`
9. `[REDACTED_SECRET:unix_home_path]/hf-releases/caelis-v1/SHA256SUMS`

Verify strictly:
1. **Numerical Parity (`P0` if mismatched):** Every accuracy, orbit drift, parameter count, checkpoint byte size, cross-domain ablation margin, Lean theorem count, and NVML hardware reading in `README.md` and `verification_receipt.json` matches `eval_report.json` and `nvml_telemetry.json` verbatim.
2. **Honesty & Disclaimers (`P0` if violated):**
   - The `E4a` shuffled-label null disclosure (`E1=0.3750`, `E2=0.3844`, `E3=0.2562`, mean `0.3385`, max `0.3844 > 0.35`, automated strict worst-of-3 flag `false`) is disclosed honestly without hiding or altering `eval_report.json`.
   - The verbatim NVML disclaimer (`Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).`) is present in `README.md`, `nvml_telemetry.json`, and `verification_receipt.json`.
   - Zero fabricated numbers or legacy baseline models (`google/gemma-4-E2B-it` only).
3. **Public Hygiene & Privacy (`P0` if leaked):**
   - ZERO secrets, API keys, tokens, Modal profile names (`ahraz-arifuddin`/`mlabs`), or `/home/` host paths anywhere in the release directory.
   - ZERO internal research IDs (`EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `Track S*`, `Portal *`, `#7xxx`) in `README.md` or `verification_receipt.json`.
   - `LICENSE` is Apache-2.0 and `config.json` has valid `model_type: "caelis"`, `architectures: ["CaelisModel"]`, and `auto_map`.
4. **Code & Checksum Integrity (`P1` if broken):**
   - `modeling_caelis.py` and `configuration_caelis.py` are standalone-compatible for `AutoModel.from_pretrained(..., trust_remote_code=True)`.
   - `caelis_interpose.py` zero-hit radial pre-norm gate (`triad_raw_signal_gate`) suppresses zero-hit text while preserving $SO(d)$+scale invariance.
   - `SHA256SUMS` covers all 10 release files cleanly.

Classify findings strictly as `P0`, `P1`, `P2`, `P3` with `file:line` citations, and end with:
`VERDICT: CLEAR_FOR_HF_PUBLISH (P0: <n> | P1: <m>)` or `VERDICT: HOLD (P0: <n> | P1: <m>)`.
