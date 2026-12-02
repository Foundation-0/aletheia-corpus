#!/usr/bin/env bash
# Step 8b (optional): serve an Inkling-2-Mini GGUF with llama-server.
#
# Hardware profiles (PROFILE=auto|metal|cuda24):
#   metal   Apple Silicon (32 GB+ unified memory):
#           262,144 context + vision mmproj (if next to model) + DSpark speculative
#           decoding (--spec-type draft-dspark --spec-draft-n-max 7). ~49-68 tok/s.
#   cuda24  Single 24 GB NVIDIA GPU (e.g. RTX 4090):
#           262,144 context + -ngl 99 --fit off -ctk q8_0 -ctv q8_0, WITHOUT mmproj or
#           DSpark so flat VRAM stays at 23.3 / 24.5 GiB (~74-92 tok/s).
#           WARNING: on 24 GB VRAM, leaving --fit on + F16 KV + DSpark leaves ~533 MiB
#           headroom and crashes with a CUDA VMM OOM inside FlashAttention past ~27K
#           tokens! If you want DSpark (~158 tok/s) on 24 GB, set:
#             PROFILE=cuda24 CTX=204800 DSPARK=1 DRAFT_KV=q4_0
#
# Note on tool calls:
#   Always pass `tools` in /v1/chat/completions requests when sending an agentic system
#   prompt; if the model emits a tool call without `tools` declared, llama-server drops
#   it and returns empty content.
#
# Usage:
#   scripts/serve_gguf.sh <path/to/Model-NVFP4.gguf> [extra llama-server args...]
#
# Environment:
#   PROFILE       auto (default: metal on Darwin, cuda24 on Linux) | metal | cuda24
#   LLAMA_CPP     path to llama.cpp checkout (default: ~/src/llama.cpp)
#   LLAMA_SERVER  override path to llama-server binary
#   HOST          127.0.0.1 (default)
#   PORT          8787 (default)
#   CTX           262144 (default)
#   KV            KV cache type (default: f16 on metal, q8_0 on cuda24)
#   MMPROJ        auto-detected mmproj-*.gguf in same dir (set 0 to disable, or file path)
#   DSPARK        auto-detected dspark-*.gguf in same dir (set 0 to disable, or file path)
#   DRAFT_KV      optional draft KV type (e.g. q4_0 when using DSpark on 24 GB GPU)
#   DRAFT_N_MAX   7 (default)
set -euo pipefail

usage() {
  sed -n '2,35p' "$0" | sed 's/^# \{0,1\}//'
}

if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
  usage
  exit 0
fi

if [[ $# -lt 1 ]]; then
  usage >&2
  exit 1
fi

MODEL="$1"
shift || true
[[ -f "$MODEL" ]] || { echo "missing model file: $MODEL" >&2; exit 1; }

LLAMA_CPP="${LLAMA_CPP:-$HOME/src/llama.cpp}"
SERVER="${LLAMA_SERVER:-$LLAMA_CPP/build/bin/llama-server}"
[[ -x "$SERVER" ]] || SERVER="$(command -v llama-server || true)"
[[ -n "$SERVER" && -x "$SERVER" ]] || { echo "llama-server not found (set LLAMA_CPP or LLAMA_SERVER)" >&2; exit 1; }

PROFILE="${PROFILE:-auto}"
if [[ "$PROFILE" == "auto" ]]; then
  if [[ "$(uname -s)" == "Darwin" ]]; then
    PROFILE="metal"
  else
    PROFILE="cuda24"
  fi
fi

DIR="$(cd "$(dirname "$MODEL")" && pwd)"
STEM="$(basename "$MODEL" .gguf)"
ALIAS="${ALIAS:-$STEM}"
CTX="${CTX:-262144}"
HOST="${HOST:-127.0.0.1}"
PORT="${PORT:-8787}"
DRAFT_N_MAX="${DRAFT_N_MAX:-7}"

if [[ "$PROFILE" == "cuda24" ]]; then
  KV="${KV:-q8_0}"
  MMPROJ="${MMPROJ:-0}"
  DSPARK="${DSPARK:-0}"
  FIT_ARGS=(-ngl "${NGL:-99}" --fit off)
else
  KV="${KV:-}"
  MMPROJ="${MMPROJ:-1}"
  DSPARK="${DSPARK:-1}"
  FIT_ARGS=(-ngl "${NGL:-99}")
fi

ARGS=(
  -m "$MODEL"
  "${FIT_ARGS[@]}"
  -c "$CTX"
  -np "${PARALLEL:-1}"
  -fa on
  --jinja
  --reasoning-preserve
  --temp "${TEMP:-1.0}"
  --top-p "${TOP_P:-0.95}"
  --min-p "${MIN_P:-0.0}"
  --host "$HOST"
  --port "$PORT"
  --alias "$ALIAS"
)

[[ -n "$KV" ]] && ARGS+=(-ctk "$KV" -ctv "$KV")

resolve_companion() {
  local flag_val="$1" prefix="$2"
  if [[ "$flag_val" == "0" ]]; then
    return 1
  elif [[ -f "$flag_val" ]]; then
    echo "$flag_val"; return 0
  fi
  local found
  found="$(compgen -G "$DIR/${prefix}-*.gguf" | head -n 1 || true)"
  [[ -n "$found" && -f "$found" ]] && { echo "$found"; return 0; }
  return 1
}

if MM_PATH="$(resolve_companion "$MMPROJ" "mmproj")"; then
  ARGS+=(-mm "$MM_PATH")
fi

if DS_PATH="$(resolve_companion "$DSPARK" "dspark")"; then
  ARGS+=(--spec-type draft-dspark -md "$DS_PATH" --spec-draft-n-max "$DRAFT_N_MAX" -ngld "${NGLD:-99}")
  [[ -n "${DRAFT_KV:-}" ]] && ARGS+=(-ctkd "$DRAFT_KV" -ctvd "$DRAFT_KV")
fi

echo "+ [$PROFILE] $SERVER ${ARGS[*]} $*"
exec "$SERVER" "${ARGS[@]}" "$@"
