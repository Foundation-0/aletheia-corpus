#!/bin/bash
set -euo pipefail
find "$HOME/Projects/expedition" -type f -regextype posix-extended -iregex '.*\.(safetensors|pt|pth|bin|gguf|slqi|slqw|slhs|slgb|ckpt)' -printf '%p\t%s\t%T@\n' | LC_ALL=C sort > after.weights
wc -l before.weights after.weights
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B inventory_check.py
