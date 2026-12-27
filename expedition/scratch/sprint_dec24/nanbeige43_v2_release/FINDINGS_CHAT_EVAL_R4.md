# Nanbeige4.3-3B Tier 2 IH-4 · R4 · RTX 3080 Laptop GPU
**VERDICT: HOLD** · The R3 runtime exceeded one local BF16 ULP. No release files were synced.
FP32 passed 620/620, max absolute error 8.58306884765625e-6, minimum cosine 0.9999999999999232.
BF16 failed 106/620 despite minimum cosine 0.9999931517733912. Of 9,546,240 outputs, 117 IH-4 and 283 INT8 head values exceeded one ULP against FP64.
Cancellation near zero matters. Head M=4, token 2, row 147457 gave +3.7252903e-6 vs −4.2305328e-6, a 266.953125 ULP error (spacing 2.9802322e-8).

| Batch 1, 22 layers × 2 | Tokens | tok/s | Avg W | J/tok | tok/J | Wh | Peak board MiB | Chat PPL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| BF16 R2 | 547 | 6.463177 | 52.678248 | 8.150519 | 0.122692 | 1.238426 | 7349.25 | 136.842598 |
| IH-4 unfused R2 | 511 | 6.041883 | 79.366036 | 13.135978 | 0.076127 | 1.864579 | 3287.25 | 119.681708 |
| BF16 R4 | 713 | 6.445616 | 53.019410 | 8.225654 | 0.121571 | 1.629137 | 7365.1875 | 136.842598 |
| IH-4 fused R4 | 721 | 13.405071 | 76.529265 | 5.708979 | 0.175163 | 1.143382 | 3329.1875 | 119.680844 |
| BF16 decode | 128 | 6.288319 | 51.981837 | 8.266412 | 0.120971 | 0.293917 | 7365.1875 | 139.364650 |
| IH-4 fused decode | 128 | 14.417769 | 74.563190 | 5.171618 | 0.193363 | 0.183880 | 3329.1875 | 120.383952 |
First four rows include prefill and EOS. Decode rows time P3 tokens 2–129 after warmup. Peaks cover each full arm. NVML laptop power was uncontrolled.
PPL uses 289 R1 targets in cached chunks of eight (R2 values from R1) or one for decode rows. Only M=1–4 uses activation-side H64. Longer prefills decode dense weights.
M=8 scoring · Top-1 229/289 (79.238754%), KL(BF16‖IH-4) 0.27767394 nats, logit RMSE 1.19617558.
M=1 scoring · Top-1 228/289 (78.892734%), KL(BF16‖IH-4) 0.27660356 nats, logit RMSE 1.19269287.

| Direct cap / thinking 512 | P1 | P2 | P3 | P4 | P5 | Think P1 | Think P2 |
|---|---|---|---|---|---|---|---|
| BF16 R2 192 | PASS 3 EOS | PASS 192 cap | PASS 192 cap | PASS 44 EOS | FAIL 116 EOS | PASS 41 EOS | PASS 150 EOS |
| IH-4 R2 192 | PASS 3 EOS | PASS 192 cap | FAIL 192 cap | PASS 51 EOS | FAIL 73 EOS | PASS 32 EOS | PASS 222 EOS |
| BF16 R4 384 | PASS 3 EOS | PASS 250 EOS | PASS 300 EOS | PASS 44 EOS | FAIL 116 EOS | PASS 41 EOS | PASS 150 EOS |
| IH-4 R4 384 | PASS 3 EOS | PASS 210 EOS | PASS 384 cap | PASS 51 EOS | FAIL 73 EOS | PASS 32 EOS | PASS 222 EOS |
R4 P3 · IH-4 hit the cap in optional examples after the complete function. Both functions passed 100,101 strict Boolean sieve checks (−100 through 100,000). P5 required two sentences explaining how outlier spreading reduces 4-bit error.
R4 EOS 13/14, triple repeats 0, NaN=0, Inf=0. Both arms used greedy generation with the original chat template.
CPU packed checks and independent 239-token BF16 replay passed in all three modes. Zero bare assertions.
POST_EXIT_VRAM_MIB=2 · WEIGHTS=0 changes across 988 expedition paths, sizes and mtimes.
IH-4 before and after SHA-256 `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.
[Verbatim completions, judgments, tokens, parity and NVML traces](metrics/nanbeige43_v2_chat_eval_r4_receipt.json)
