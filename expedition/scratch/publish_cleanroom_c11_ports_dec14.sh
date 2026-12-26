#!/usr/bin/env bash
# Post-cutoff publish script for clean-room C11 ports (Hone & Weft).
# Cutoff: 2026-12-14 00:05 PT (2026-12-14T08:05:00Z).
# Usage:
#   ./publish_cleanroom_c11_ports_dec14.sh --dry-run
#   ./publish_cleanroom_c11_ports_dec14.sh          # pushes after cutoff & prints gh pr create commands
#   ./publish_cleanroom_c11_ports_dec14.sh --force  # bypass cutoff gate if PI chooses early ship

set -euo pipefail

DRY_RUN=0
FORCE=0
for arg in "$@"; do
  case "$arg" in
    --dry-run) DRY_RUN=1 ;;
    --force) FORCE=1 ;;
    *)
      echo "Unknown flag: $arg (supported: --dry-run, --force)" >&2
      exit 2
      ;;
  esac
done

CUTOFF_EPOCH=1797235500  # 2026-12-14T08:05:00Z (2026-12-14 00:05 PT)
NOW_EPOCH="$(date -u +%s)"

HONE_DIR="$HOME/Projects/hone-c11-port"
HONE_BRANCH="feat/cleanroom-c11-bpe-edge-runtime"
HONE_BASE="feat/hone-0-scale2-braided"
HONE_REPO="Moissanite-Labs/hone"
HONE_EXPECTED_SHA="f2eadcc626e860e2d52599bc69d2cb28b12ee76f"

WEFT_DIR="$HOME/Projects/weft-c11-port"
WEFT_BRANCH="feat/cleanroom-c11-parquet-bpe-bfd"
WEFT_BASE="main"
WEFT_REPO="siliconcordat/weft"
WEFT_EXPECTED_SHA="f8d948cf62e3cce718ba76d5c32b720904e20180"

verify_repo() {
  local dir="$1" branch="$2" expected_sha="$3"
  if [ ! -d "$dir/.git" ]; then
    echo "FAIL: missing git repo at $dir" >&2
    exit 1
  fi
  local cur_branch cur_sha dirty bad_bins
  cur_branch="$(git -C "$dir" rev-parse --abbrev-ref HEAD)"
  cur_sha="$(git -C "$dir" rev-parse HEAD)"
  dirty="$(git -C "$dir" status --porcelain)"
  if [ "$cur_branch" != "$branch" ]; then
    echo "FAIL: $dir on branch '$cur_branch', expected '$branch'" >&2
    exit 1
  fi
  if [ "$cur_sha" != "$expected_sha" ]; then
    echo "FAIL: $dir HEAD=$cur_sha, expected $expected_sha" >&2
    exit 1
  fi
  if [ -n "$dirty" ]; then
    echo "FAIL: $dir has uncommitted changes" >&2
    exit 1
  fi
  bad_bins="$(git -C "$dir" ls-files '*.so' '*.o' '*.hsram' '*.wpatch' '*.safetensors' '*.pyc')"
  if [ -n "$bad_bins" ]; then
    echo "FAIL: $dir tracks forbidden binary/weight files: $bad_bins" >&2
    exit 1
  fi
  echo "OK: $dir ($branch @ ${cur_sha:0:8}, clean tree, 0 binaries/weights)"
}

verify_repo "$HONE_DIR" "$HONE_BRANCH" "$HONE_EXPECTED_SHA"
verify_repo "$WEFT_DIR" "$WEFT_BRANCH" "$WEFT_EXPECTED_SHA"

if [ "$DRY_RUN" -eq 0 ] && [ "$FORCE" -eq 0 ] && [ "$NOW_EPOCH" -lt "$CUTOFF_EPOCH" ]; then
  echo "BLOCKED: current UTC $(date -u +%Y-%m-%dT%H:%M:%SZ) is before cutoff 2026-12-14T08:05:00Z." >&2
  echo "Re-run after 2026-12-14 00:05 PT, or pass --dry-run / --force." >&2
  exit 1
fi

if [ "$DRY_RUN" -eq 1 ]; then
  echo ""
  echo "[DRY-RUN] Would execute:"
  echo "  git -C \"$HONE_DIR\" push -u origin \"$HONE_BRANCH\""
  echo "  git -C \"$WEFT_DIR\" push -u origin \"$WEFT_BRANCH\""
else
  git -C "$HONE_DIR" push -u origin "$HONE_BRANCH"
  git -C "$WEFT_DIR" push -u origin "$WEFT_BRANCH"
fi

echo ""
echo "=== Exact gh pr create commands ==="
cat <<'EOF'
gh pr create -R Moissanite-Labs/hone \
  --base feat/hone-0-scale2-braided \
  --head feat/cleanroom-c11-bpe-edge-runtime \
  --title "feat(edge): pure-C11 BPE + UTF-8 DFA tokenizer and Hone-0 text runtime" \
  --body "$(cat <<'PRBODY'
Adds a zero-dependency pure-C11 BPE + UTF-8 DFA tokenizer (`csrc/hone_bpe_dfa.{c,h}`, `csrc/hone_unicode_tbl.h`, `hone/bpe_c11.py`) wired directly with `csrc/hone_sram_lut.c` to run end-to-end text-in -> 23.82 MiB L3-resident 130.55M Hone-0 forward pass -> UTF-8 text-out without importing PyTorch.

Verified locally (`gcc -std=c11 -O2 -Wall -Wextra -Werror`, `pytorch_imported=false`, RSS delta `153.14 MiB`):
- Pure-C11 BPE throughput: `42.76M tok/s` (`65.68 MB/s`), `40.61x` faster than pure-Python reference (`1.05M tok/s`) and `3.94x` faster than Rust `tokenizers 0.23.3` (`10.86M tok/s`), with 100% bit-exact token ID parity across GPT-2 ByteLevel, o200k, Tekken, Qwen2 NFC, and raw ByteLevel modes plus fail-closed fallback.
- Tied INT8 LM-head C11 bridge (`hone_int8_lm_head_argmax`): `max_abs_err = 9.537e-07`, `100%` top-1 agreement; end-to-end adaptive early-exit text-in -> Hone-0 -> text-out at `33.66 tok/s` decode (`39.94 tok/s` e2e including `33.6 us` encode and `88.1 us` detokenize).
- R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts) and `aletheia audit-check --safety-scan --include-host-hygiene` PASS (0/0/0); 0 weights and 0 `.so` files tracked.
PRBODY
)"

gh pr create -R siliconcordat/weft \
  --base main \
  --head feat/cleanroom-c11-parquet-bpe-bfd \
  --title "feat(ingest): clean-room 10-TU C11 Snappy Parquet, UTF-8 DFA/BPE, and FIFO BFD spine" \
  --body "$(cat <<'PRBODY'
Ports a zero-dependency 10-TU pure-C11 deterministic ingestion spine (`src/weft/csrc/*`, `src/weft/c11_ingest.py`) behind `ctypes` with automatic fail-closed Python fallback: zero-`mmap` parallel `readinto()`, edge-byte SHA-256 fingerprinting, single-pass multi-threaded Snappy Parquet v1 (`PLAIN` / `RLE_DICTIONARY`) string reading, Unicode 16.0 multi-family UTF-8 DFAs + GIL-free BPE (`o200k`, `tekken`, `qwen2`, `qwen35`, `gemma`, `gpt2`), and 64-word bitset exact FIFO Best-Fit-Decreasing (BFD) packing.

Verified locally (`gcc -std=c11 -O2 -Wall -Wextra -Werror`, 10-TU compile `353.58 ms`, `pytorch_imported=false`, peak HWM `238.79 MiB < 250 MiB`):
- Single-pass 8-thread Snappy Parquet v1 reader: `4,306.5 MB/s` (`2.14x` vs PyArrow `2,014.4 MB/s`, 100% bit-exact parity on both `PLAIN` and `RLE_DICTIONARY`), edge fingerprint `0.158 ms`.
- End-to-end 8-thread Snappy Parquet -> C11 BPE -> C11 FIFO BFD (8,000 rows, 100% SHA-256 parity vs Python reference & Rust `tokenizers 0.23.3`): `o200k` `820.3 MB/s` (`824.4M tok/s`, `252.45x` vs PyArrow+HF+PyBFD), `gemma` `779.4 MB/s` (`799.1M tok/s`, `194.76x`), `qwen2` NFC `112.4 MB/s` (`113.0M tok/s`, `37.90x`); standalone 20k-item bitset FIFO BFD `4.291 ms` (`5.44x`).
- Full `pytest` suite (`68 passed`), R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts), and `aletheia audit-check --safety-scan --include-host-hygiene` PASS (0/0/0) on all new code/tests/benchmarks; 0 `.so` files tracked.
PRBODY
)"
EOF
