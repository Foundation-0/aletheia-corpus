set -euo pipefail
P=$HOME/.venvs/aletheia-gpu/bin/python3
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  "$P" $flags check_codecs.py > "verification/codec$flags.txt"
  "$P" $flags verify_results.py > "verification/verified$flags.txt"
  "$P" $flags check_report.py > "verification/report$flags.txt"
done
for name in codec exact verified report; do
  cmp "verification/${name}-I -B.txt" "verification/${name}-I -O -B.txt"
  cmp "verification/${name}-I -B.txt" "verification/${name}-I -B -W error.txt"
  tail -1 "verification/${name}-I -B.txt"
done
python3 -I -B verify_results.py
python3 -I -B check_report.py
python3 -I -B plot.py
rsvg-convert scaling.svg > ../verification_preview.png
"$P" -I -B ../.audit.py > verification/statistics.txt
cat verification/statistics.txt
"$P" -I -B ../.read_metrics > verification/scores.txt
cat verification/scores.txt
"$P" -I -B ../.report.py
