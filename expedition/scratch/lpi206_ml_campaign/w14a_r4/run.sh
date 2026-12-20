set -euo pipefail
source w14a_r4/env.sh
script=scripts/probe_w14a_unembed_scalpel_and_q_inversion.py
TIMEFORMAT='wall %3R'
for i in 1 2 3; do
 flags=(-I -B)
 if [[ $i == 2 ]]; then flags=(-I -O -B); elif [[ $i == 3 ]]; then flags=(-I -B -W error); fi
 { date -u; echo "${flags[@]}"; time guarded_probe "${flags[@]}" "$script"; } 2>&1 | tee w14a_r4/$i.log
 cp w14a_results.json w14a_r4/$i.json
 cmp w14a_r4/1.json w14a_r4/$i.json
done
cmp w14a_r4/2.json w14a_r4/3.json
sha256sum w14a_r4/{1,2,3}.json w14a_results.json "$script" | tee w14a_r4/hashes
