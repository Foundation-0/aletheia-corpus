#!/usr/bin/env bash
# Step 8a (optional): convert a merged Inkling-2-Mini HF checkpoint to native NVFP4 GGUF
# (+ vision mmproj + DSpark speculative draft head) for llama.cpp.
#
# Why native NVFP4:
#   Inkling-2-Mini's layers 0-19 routed experts are already NVFP4 in the HF checkpoint.
#   With llama.cpp's Inkling2 NVFP4 pass-through (upstream PR #33062, --outtype auto),
#   convert_hf_to_gguf.py repacks layers 0-19 experts losslessly as GGML NVFP4, quantizes
#   non-experts + layers 20-23 MXFP8 experts to Q8_0, and keeps norms/loop controllers F32
#   — producing a single 17.6 GB <name>-NVFP4.gguf without dequantizing/requantizing!
#
# Critical PYTHONPATH trap:
#   Always prepend PYTHONPATH="$LLAMA_CPP/gguf-py" (done below) so an older `gguf` package
#   in your virtualenv does not shadow GGMLQuantizationType.NVFP4.
#
# Usage:
#   scripts/make_gguf.sh <merged_hf_dir> <out_dir> <model_name>
#
# Environment:
#   LLAMA_CPP   path to llama.cpp checkout (default: ~/src/llama.cpp)
#   PYTHON      interpreter with torch/safetensors/numpy/sentencepiece (default: python3)
#   OUTTYPE     auto (default -> 17.6 GB native NVFP4 when PR #33062 is present), q8_0, or bf16
#   QUANTS      optional space-separated llama-quantize targets when OUTTYPE=bf16 (e.g. "Q4_K_M Q8_0")
#   MMPROJ      1 (default) to export mmproj-<name>-BF16.gguf (642 MB), 0 to skip
#   DSPARK      1 (default) to export dspark-<name>-BF16.gguf (749 MB), 0 to skip
set -euo pipefail

usage() {
  sed -n '2,26p' "$0" | sed 's/^# \{0,1\}//'
}

if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
  usage
  exit 0
fi

if [[ $# -lt 3 ]]; then
  usage >&2
  exit 1
fi

MERGED="$1"
OUT="$2"
NAME="$3"

LLAMA_CPP="${LLAMA_CPP:-$HOME/src/llama.cpp}"
PYTHON="${PYTHON:-python3}"
OUTTYPE="${OUTTYPE:-auto}"
MMPROJ="${MMPROJ:-1}"
DSPARK="${DSPARK:-1}"
CONVERT="$LLAMA_CPP/convert_hf_to_gguf.py"

[[ -f "$CONVERT" ]] || { echo "missing $CONVERT (set LLAMA_CPP=/path/to/llama.cpp)" >&2; exit 1; }
[[ -f "$MERGED/config.json" ]] || { echo "missing $MERGED/config.json" >&2; exit 1; }
grep -q '"inkling2"' "$MERGED/config.json" || { echo "$MERGED/config.json is not model_type=inkling2" >&2; exit 1; }
mkdir -p "$OUT"

if [[ "$OUTTYPE" == "auto" ]]; then
  if ! grep -q "_repack_nvfp4_rows" "$LLAMA_CPP/conversion/inkling2.py" 2>/dev/null; then
    echo "error: $LLAMA_CPP/conversion/inkling2.py does not yet include native NVFP4 pass-through (upstream PR #33062)." >&2
    echo "Either pull/cherry-pick llama.cpp PR #33062 for the 17.6 GB native NVFP4 GGUF, or run with OUTTYPE=q8_0 (or OUTTYPE=bf16 QUANTS=Q4_K_M)." >&2
    exit 1
  fi
  TARGET_GGUF="$OUT/${NAME}-NVFP4.gguf"
else
  TAG="$(echo "$OUTTYPE" | tr '[:lower:]' '[:upper:]')"
  TARGET_GGUF="$OUT/${NAME}-${TAG}.gguf"
fi

echo ">> [1/3] convert backbone -> $TARGET_GGUF (--outtype $OUTTYPE --no-mtp)"
PYTHONPATH="$LLAMA_CPP/gguf-py" "$PYTHON" "$CONVERT" "$MERGED" \
  --outfile "$TARGET_GGUF" --outtype "$OUTTYPE" --no-mtp --model-name "$NAME"

if [[ -n "${QUANTS:-}" ]]; then
  QUANT_BIN="$LLAMA_CPP/build/bin/llama-quantize"
  [[ -x "$QUANT_BIN" ]] || { echo "missing $QUANT_BIN (build llama.cpp first)" >&2; exit 1; }
  for q in $QUANTS; do
    echo ">> quantize -> $OUT/${NAME}-${q}.gguf"
    "$QUANT_BIN" "$TARGET_GGUF" "$OUT/${NAME}-${q}.gguf" "$q"
  done
fi

if [[ "$MMPROJ" != "0" ]] && grep -q '"vision_config"' "$MERGED/config.json"; then
  echo ">> [2/3] export vision projector -> $OUT/mmproj-${NAME}-BF16.gguf"
  PYTHONPATH="$LLAMA_CPP/gguf-py" "$PYTHON" "$CONVERT" "$MERGED" \
    --outfile "$OUT/mmproj-${NAME}-BF16.gguf" --outtype bf16 --mmproj --model-name "$NAME"
fi

if [[ "$DSPARK" != "0" ]] && [[ -f "$MERGED/mtp.safetensors" ]]; then
  echo ">> [3/3] export DSpark speculative draft -> $OUT/dspark-${NAME}-BF16.gguf"
  PYTHONPATH="$LLAMA_CPP/gguf-py" "$PYTHON" "$CONVERT" "$MERGED" \
    --outfile "$OUT/dspark-${NAME}-BF16.gguf" --outtype bf16 --dspark --model-name "$NAME"
fi

echo ">> done:"
ls -lh "$OUT"
echo ">> next: scripts/serve_gguf.sh $TARGET_GGUF"
