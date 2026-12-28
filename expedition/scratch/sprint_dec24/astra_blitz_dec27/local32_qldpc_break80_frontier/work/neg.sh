set -eu
cd deliverable
for opt in "" "-O" "-W error"; do
 python3 -I -B $opt src/tamper.py ../work/prove > "../work/neg$opt.csv"
 cmp ../work/neg.csv "../work/neg$opt.csv"
 echo "tamper $opt passed"
done
cp ../work/neg.csv results/negative.csv
