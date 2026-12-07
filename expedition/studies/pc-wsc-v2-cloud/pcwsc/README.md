# pcwsc — Proof-Carrying Weight-Space Compiler

Quantizing a multi-billion-parameter language model to 2 or 3 bits usually throws away two things at once: the geometry of the activations that keep benign fluency intact, and the narrower subspace where safety boundaries and targeted edits live. `pcwsc` compiles linear weight matrices with a shrunk Dual-Gram activation metric (`G_dual = (1 - alpha)(G_benign + lambda_tgt G_target + lambda_safe G_safe) + alpha (tr(G)/K) I`), block-16 Sloane `Had.16.3` pre-rotation, mid-riser symmetric quantization `(code + 0.5) * scale` with per-row FP16 scales (`scale = 0` on zero rows), and sequential layer-by-layer drift absorption, then emits a complete standalone Pure-`Init` Lean 4.36.0 Lake project (`[]` axioms, zero Mathlib) certifying the calibration-only telescopic drift bound, bit budget, Wishart sample-sufficiency condition, and full-rank 8-direction safety-cone envelope.

Every certificate is constructed strictly from calibration activations with zero access to evaluation data. When calibration tokens fall below the effective input dimension (`N_cal < (1 - alpha) K`), sequential error absorption overfits the calibration manifold; instead of papering over that regime, `pcwsc` flags the obstruction a priori and emits a machine-checked rejection proof.

## CLI

Compile a synthetic fixture, mock PyTorch model, or real HuggingFace/SafeTensors checkpoint and emit its exact-rational certificate and standalone Lean 4.36.0 Lake project:

```bash
python3 -m pcwsc compile \
  --model synthetic-4l \
  --bits 3 \
  --cal-tokens 256 \
  --shrinkage 0.15 \
  --mode dual-seq \
  --out ./out_bundle
```

Supported `--mode` values: `fp16`, `rtn`, `dual-static`, `dual-seq`, `null-rand-orth`.

Verify a compiled bundle (exact-rational arithmetic, strict JSON/AST hygiene, ancestor-safe file I/O, SHA-256 bindings, standalone Lake manifest validation, static Lean audit, and live `lake build` + `#print axioms` + `leanchecker --fresh` by default; pass `--static-lean` to run static-only inspection which exits `RC=1`):

```bash
python3 -m pcwsc verify ./out_bundle --require-accepted
```

## Bundle Contents

- `weights_pack.json`: Deterministic quantized layer pack metadata, full-tensor SHA-256 digests (`codes_sha256`, `scales_sha256`, `dequant_f16_sha256`, rolling `all_tensors_sha256`, optional embedded base64 payloads for compact models and source `.safetensors` shard digests for HuggingFace checkpoints), and `calibration_tokens_sha256`.
- `certificate.json`: Canonical finite JSON (`allow_nan=False`) carrying the calibration-only telescopic spectral parameters, Wishart conditioning terms, full-rank 8-direction safety-cone bound, independent target bit budget, standalone Lake file digests, and SHA-256 seals (`cert_core_sha256`, `lean_cert_sha256`, `payload_sha256`).
- Standalone Lake project: `lean-toolchain`, whitelisted `lakefile.toml`, zero-package `lake-manifest.json`, `CompiledModelCert.lean`, and `VerifyCertAxioms.lean` verified via isolated `lake build` and `leanchecker --fresh` (`RC=0`, `0` `.lake/` artifacts left behind).
