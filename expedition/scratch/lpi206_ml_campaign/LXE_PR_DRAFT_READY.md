# PR draft — ready for PI sign-off

## Title

feat(corpus): document Hamming group-ball and dyadic cathedral quantization

## Body

Add two experimental weight-quantization entries with their measurements and limits:

- **Importance-weighted Hamming-lattice group-ball (`hA16BG128`).** On Gemma 3 27B, the Q8_0-reference WikiText KL was 0.017873 ± 0.000603 at 4.5018 counted block bpw, compared with 0.031029 ± 0.001252 at 4.8060 bpw for a decoded Q4_K_M-imat control. The arm does not use the Hadamard turn employed by separate variants. Its non-block tensor parity was not recorded; the bitrates differ, scoring used reconstructed FP16 blocks, and no serving speedup was measured.
- **Dyadic Schur gauge and cathedral mixed precision (`siliglimmer-cathedral-v1`).** On H200, held projection error was lower for 312/312 matrices against each of PC, SQ and searched SQ, with summed reductions of 23.32%, 21.93% and 16.42%, respectively. The payload was 4.4927 bpw / 16.72 GB; reload was exact, and BF16-reference forward KL was 0.05377 nats/token over 16,384 tokens. In paired OCR, both models scored 11/12, with 12/12 outputs identical, 11/11 BF16-correct cases retained, and case 0 exact for both. The loader reconstructs BF16 weights before inference, so packed size is not runtime VRAM; no steady-state decode speedup is claimed. The 124.54 Hz / 84.03 Wh NVML measurement is uncontrolled full-run telemetry.

The [Run 4 receipt](https://github.com/Moissanite-Labs/siliglimmer/blob/7322bfae0b3b424f838141df3a7f6314f766ddd7/receipts/h200-run4-cathedral-7d1bfe96fc/receipt.json), [manifest](https://github.com/Moissanite-Labs/siliglimmer/blob/7322bfae0b3b424f838141df3a7f6314f766ddd7/receipts/h200-run4-cathedral-7d1bfe96fc/cathedral_manifest.json), and [checksums](https://github.com/Moissanite-Labs/siliglimmer/blob/7322bfae0b3b424f838141df3a7f6314f766ddd7/receipts/h200-run4-cathedral-7d1bfe96fc/SHA256SUMS) are pinned to the published commit. The checksum list also covers files outside the receipt bundle.

The contribution is original analysis dedicated under the repository's CC0 terms.

Validation: reference generator passed; `npm test` passed 7/7; `npm run build` passed with Vite's large-chunk advisory.

## Changed files

- `techniques/quant-weights/hamming-group-ball-quantization.md`
- `techniques/quant-weights/dyadic-schur-cathedral-mixed-precision.md`
- `sources/github.com.md`

## Verification and branch

- Base: `1ea87ed9a5f672b291ba14560996920e4e4f6117`.
- Local branch: `feat/hamming-group-ball-and-dyadic-cathedral`; commit `c6bb7e4dc8a9d087ae5838449e85b34f4d523a97`.
- `node scripts/link-references.mjs`: passed; one technique updated.
- `npm test`: 7 passed, 0 failed; `npm run build`: passed, with the Vite large-chunk advisory.
- Full staged diff: zero matches for home/private paths, common credential patterns or internal-ID patterns; `git diff --check` passed. Pattern scans are not proof of absence; Gitleaks was unavailable.
- Run 4: 34/34 offline tests passed in each of three interpreter modes; scoped AST scan found 0 bare asserts in 20 files.
- Receipt bundle: 430,943 bytes, three files, zero weight files; receipt SHA-256 `a1d6c2e1a17b7a9c8bfa37368b9f81f562819f72f06f5e2cc526e1538fb4dd67`. All three raw URLs returned HTTP 200.
- The branch is local and has not been pushed; no PR has been opened.
