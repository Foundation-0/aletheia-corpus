#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash core.sh
bash lib.sh > lib.log
bash rebuild-sharp.sh > sharp.log
bash upstream.sh | LC_ALL=C sort > upstream.log
bash book.sh > book.log
bash checkapp.sh SharpApplication Computability RealHall SharpAudit StockAudit Digit
python3 -I -B dependencies.py > dependencies.txt
python3 -I -B audit.py > RECEIPT.txt
sha256sum -c INPUTS.sha256
