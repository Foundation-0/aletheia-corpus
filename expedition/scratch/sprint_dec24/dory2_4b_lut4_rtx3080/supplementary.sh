#!/bin/bash
set -eu
cd "$(dirname "$0")"
bash queue.sh evaluate-protected 'chat bf16' 'chat ih4' 'chat lut' 'chat protected' 'decode fused' 'extra controls'
