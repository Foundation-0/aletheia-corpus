set -eo pipefail
source env.sh
bash stages.sh select
"$PYTHON" -I -B deliverable/freeze.py | tee freeze.log
"$PYTHON" -I -B deliverable/overlap.py
bash stages.sh reference parity arms cold local decode
"$PYTHON" -I -B deliverable/decision.py
