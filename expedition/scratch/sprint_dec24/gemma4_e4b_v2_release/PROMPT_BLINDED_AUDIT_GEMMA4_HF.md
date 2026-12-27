# Independent Blinded Pre-Upload Release Audit (Public Model Artifact)

You are performing a strict, independent, read-only audit of a staged public model release directory (`r1/`).

## Audit Scope
Inspect ALL human-readable files, manifests, receipts, configs, and checksums in `r1/`:
- `README.md`
- `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`
- `config.json` and tokenizer/generation configs
- `SHA256SUMS`
- All JSON/text benchmark, evaluation, NVML energy, and verification receipts in `r1/`

## Required Checks (Fail-Closed & Exact)
1. **Number & Receipt Fidelity:**
   - Verify EVERY numerical claim in `README.md` (perplexity, KL divergence, top-1 accuracy, tokens/sec, latency, VRAM, model size, compression ratio, NVML power/energy `J/tok`, `tok/J`, `Wh`, hardware specs, evaluation scope) matches the underlying primary receipt JSON files in `r1/` verbatim. Flag ANY discrepancy, rounding mismatch, or unsupported claim!
   - Confirm NVML energy measurements carry an explicit wall-socket/GPU-only disclaimer (board power vs total system power).
2. **Licensing, Upstream Attribution & Metadata Hygiene:**
   - Verify YAML frontmatter (`license`, `license_link`, `base_model`, tags, `library_name`) is valid and matches `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt` cleanly.
   - Confirm `config.json` is present at repo root alongside `model.safetensors`.
   - Confirm `SHA256SUMS` lists all files in the staging directory (excluding `SHA256SUMS` itself) and no extra/missing entries exist (do not rewrite files; just inspect `SHA256SUMS` vs directory listing and verify hashes of text/json receipts).
3. **Public-Facing Hygiene & Leak Scan:**
   - ZERO local host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, `/tmp/...`)
   - ZERO internal research/tracking identifiers (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`, `#45xx`, etc.)
   - ZERO secrets, API keys, tokens, or emails
   - ZERO em-dashes (`—`, U+2014), ZERO stock hype/filler prose, clear honest scope & limitations.

## Output Format
Write a concise structured verdict directly in your final response (do NOT attempt to write files — read-only mode):
- **VERDICT:** `PASS` or `FAIL`
- **BLOCKING DEFECTS (P0/P1):** exact file:line & discrepancy (or `NONE`)
- **NON-BLOCKING NOTES (P2):** brief list (or `NONE`)
- **EXACT CHECK TABLE:** pass/fail per check (1-3).
