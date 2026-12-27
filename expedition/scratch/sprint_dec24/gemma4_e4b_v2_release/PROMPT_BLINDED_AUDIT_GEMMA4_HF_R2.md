# Independent Blinded Pre-Upload Release Audit (Public Model Artifact)

You are performing a strict, independent, read-only audit of a staged public model release directory (`r2/`).

## Audit Scope
Inspect ALL authored human-readable files, manifests, receipts, configs, and checksums in `r2/`:
- `README.md`
- `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`
- `config.json` and generation config
- `SHA256SUMS`
- All JSON/text benchmark, evaluation, NVML energy, and verification receipts in `r2/`
- Note: unmodified upstream base-model tokenizer artifacts (`chat_template.jinja`, `tokenizer.json`, `tokenizer_config.json`) are intentionally preserved bit-identical to upstream and must NOT be modified; do not flag upstream prose/punctuation inside those unmodified tokenizer files.

## Required Checks (Fail-Closed & Exact)
1. **Number & Receipt Fidelity:**
   - Verify EVERY numerical claim in `README.md` (perplexity, KL divergence, top-1 accuracy, tokens/sec, latency, VRAM, model size, compression ratio, NVML power/energy `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, hardware specs, evaluation scope) matches the underlying primary receipt JSON files in `r2/` verbatim. Flag ANY discrepancy, rounding mismatch, or unsupported claim!
   - Confirm NVML energy measurements carry an explicit board-power / GPU-only disclaimer (vs CPU/DRAM/display/wall-socket system power).
2. **Licensing, Upstream Attribution & Metadata Hygiene:**
   - Verify YAML frontmatter (`license`, `license_link`, `base_model`, `library_name`) is valid and matches `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt` cleanly (ZERO unrelated third-party copyrights!).
   - Confirm `config.json` is present at repo root alongside `model.safetensors`.
   - Confirm `SHA256SUMS` lists all files in the staging directory (excluding `SHA256SUMS` itself) and no extra/missing entries exist, and verify hashes of text/json files against `SHA256SUMS`.
3. **Public-Facing Hygiene & Leak Scan (Authored files: `README.md`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `gemma4_spheremap.py`):**
   - ZERO local host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, `/tmp/...`)
   - ZERO internal research/tracking identifiers (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`, `#45xx`, etc.)
   - ZERO secrets, API keys, tokens, or emails
   - ZERO em-dashes (`—`, U+2014) in authored files, ZERO stock hype/filler prose, clear honest scope & limitations.

## Output Format
Write a concise structured verdict directly in your final response (do NOT attempt to write files — read-only mode):
- **VERDICT:** `PASS` or `FAIL`
- **BLOCKING DEFECTS (P0/P1):** exact file:line & discrepancy (or `NONE`)
- **NON-BLOCKING NOTES (P2):** brief list (or `NONE`)
- **EXACT CHECK TABLE:** pass/fail per check (1-3).
