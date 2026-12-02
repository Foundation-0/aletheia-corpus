# site/models

The demo loads two files from this directory:

- `model_int8.onnx`: int8 ONNX export of the readable checkpoint (six heads:
  punct, punct_before, case, delete, break, contract)
- `tokenizer.json`: the tokenizer saved with that checkpoint

Both are build artifacts and never live in git (`site/models/*` is ignored;
only this README is tracked). To rebuild them locally from the sibling
training repo:

```bash
cd ../readable-training
uv run --with onnxruntime --with onnx python scripts/export_onnx.py \
  --ckpt runs/v4/final --out-dir models/export/v4 \
  --gold bench/gold/en.jsonl --parity-docs 10
cp models/export/v4/model_int8.onnx models/export/v4/tokenizer.json \
   ../readable/site/models/
```

The export refuses to write unless the torch-vs-onnxruntime parity gate
passes (per-head argmax agreement of at least 0.99 on the trained heads);
the per-head numbers for the current export are written to
`models/export/v4/README.md` and `models/export/v4/report.json` over there.

Current weights: `v4`, an early multilingual checkpoint. All six heads are
trained, including `contract` (apostrophe restoration from the closed
CONTRACTION_MAP: were -> we're, dont -> don't). The int8 export uses the full
250k SentencePiece vocab, so it is ~102 MB; the tokenizer is ~16 MB. Parity on
10 gold docs (3467 words): int8 punct 0.9974, punct_before 1.0000, case
0.9988, delete 1.0000, break 1.0000, contract 0.9986.
