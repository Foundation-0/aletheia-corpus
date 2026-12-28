set -euo pipefail
cd ../deliverable
python3 -I -B -W error scripts/masks.py >data/distances.txt
bash scripts/verify.sh | tee ../research/oracle.log
../research/venv/bin/python -I -B -W error scripts/quantize.py >data/distortion.csv
cat data/distortion.csv
