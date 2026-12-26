# Replaying the evidence

Run from this directory. Requires GCC supporting unsigned 128-bit integers, C++20, gzip and Python 3.10 or later. Each comparison reads the saved result rather than replacing it.

```bash
set -eo pipefail
g++ -std=c++20 -O3 circulant.cpp -o circulant
g++ -std=c++20 -O3 check_circulant.cpp -o check_circulant
g++ -std=c++20 -O3 slack.cpp -o slack
gzip -dc circulant-witnesses.tsv.gz | ./check_circulant | cmp - checked-summary.tsv
cmp checked-summary.tsv circulant-summary.tsv
python -B plant.py | cmp - plant-results.json
PYTHONHASHSEED=0 python -B tight_oracle.py | cmp - tight-41.json
for pair in '3-10-39-1 9' '3-11-46-1 10' '3-12-52-1 11' '3-13-59-1 12' '3-13-60-1 12' '3-14-66-1 13'; do
  read -r seed b <<< "$pair"
  ./slack "$b" <"$seed.adj" | cmp - "$seed.slack.tsv"
done
python -B check_slack.py | cmp - slack-summary.json
python -B profiles.py | cmp - profile-results.json
python -B check_profiles.py | cmp - checked-profiles.json
```

To regenerate the cyclic witnesses and summary, run `./circulant 1 68 2>new-summary.tsv | gzip -n -1 >new-witnesses.tsv.gz`. Compare the decompressed rows if gzip versions differ. The case for order zero is mathematical and has no data row.
