cd "$(dirname "$0")/.."; : > search/log/r4.txt
i=1; for f in "-I -B" "-I -O -B" "-I -B -W error"; do
python3 $f verify_mott_curve.py > verify_run$i.log 2> verify_run$i.err; rc=$?
echo "\`python3 $f verify_mott_curve.py\`: rc $rc, stdout sha256 \`$(sha256sum < verify_run$i.log | cut -d' ' -f1)\`, stderr $(stat -c %s verify_run$i.err) bytes" >> search/log/r4.txt; i=$((i+1)); done
i=1; for f in "-I -B" "-I -O -B" "-I -B -W error"; do
echo "\`python3 $f ed_sanity.py\`: $(sed -n ${i}p search/log/ed.rc), stdout sha256 \`$(sha256sum < ed_run$i.log | cut -d' ' -f1)\`" >> search/log/r4.txt; i=$((i+1)); done
