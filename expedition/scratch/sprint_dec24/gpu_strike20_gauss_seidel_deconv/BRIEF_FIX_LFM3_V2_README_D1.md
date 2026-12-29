# Surgical D1 Fix for Staged `LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md`

Apply ONLY the D1 documentation fix flagged in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/BLINDED_AUDIT_LFM3_DECONV_V2.md` to `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md`.

## Strict Non-Mutation Rules
- Do **NOT** touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/` AT ALL (specifically do NOT touch frozen `deliverable/PROTOCOL.md`, which is cryptographically bound by `results/freeze.sha256` with `0` apros failures).
- Inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/`, do **NOT** touch `model.safetensors`, `measurements.json`, `lut4.py`, `LICENSE`, `NOTICE`, or any other file — modify ONLY `README.md` and then refresh `SHA256SUMS`! Record pre/post SHA-256 digests to prove all 14 other payload files are byte-for-byte identical.

## Exact Required Edit to `README.md`
1. Add the exact causal caveat matching `deliverable/README.md:41` (in Raz's plain voice, zero em dashes, zero internal IDs): explain plainly that the sequential Gauss-Seidel comparison arms (`GS1`, `GS2`, `GS_block`) started from the baseline checkpoint with a uniform ridge penalty, whereas the selected 2-pass local Jacobi arm (`M2`) started from the pass-1 scaled state under a multi-point ridge grid, so the comparison changes starting point and penalty scheme alongside update order and does not isolate update order alone.
2. Also include baseline `A` reference-text perplexity (`39.8400 / 22.3622 / 6.0615 / 12.6814` across Wiki 2K / Wiki 16K / GSM8K / ARC-C, matching `deliverable/results/audit.json` — verify exact digits directly from `measurements.json` / `audit.json`!) alongside `v1` and `v2` (`M2`), keeping the honest disclosure that `v2` improves substantially over baseline `A` on every split while nudging slightly above `v1` in reference-text perplexity.
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md` -> MUST pass **`0/0`** (`RC=0`)!
4. Confirm `0` host paths (`/home/`, `shahid`), `0` internal IDs (`LPI-`, `SOP-`, `STRIKE`, `sprint_dec24`, etc.), `0` broken links in `README.md`.
5. Refresh `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/SHA256SUMS` (sorted cleanly, excluding `SHA256SUMS` itself), run `sha256sum -c SHA256SUMS` (`15/15 OK`, `0` strays), and record the new `SHA256SUMS` digest.

## Output Requirement
Write a compact receipt (`<= 18` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/FIX_LFM3_V2_README_D1_RECEIPT.md`
confirming `14/14` non-README staged files byte-identical, `deliverable/` completely untouched, `apros --dupes --strict 0/0`, `0` leaks, `15/15 SHA256SUMS OK`, and the new `SHA256SUMS` digest.
