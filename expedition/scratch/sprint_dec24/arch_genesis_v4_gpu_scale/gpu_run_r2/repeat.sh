#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
scratch="$(mktemp -d /tmp/cdqi-repeat.XXXXXXXX)"
trap 'rm -rf -- "$scratch"' EXIT
bash run.sh train.py alibi_370_repeat alibi 370 .001 8192 "$scratch"
