#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
bash queue.sh evaluate-ih4 'select_pins validation' 'build lut' 'build protected' 'micro lut' 'decode lut' 'decode protected' 'evaluate lut' 'evaluate protected'
