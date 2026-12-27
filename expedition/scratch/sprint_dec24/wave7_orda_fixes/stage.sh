set -euo pipefail
for n in 56 57 12; do
 case $n in
 56) cd "$K"; msg="Reject nonfinite live bounds and invalid WD-CSD v6 inputs in CPU replay" ;;
 57) cd "$Z"; msg="Check the full Dory profile, charge drift once and classify difference cycles" ;;
 12) cd "$S"; msg="Control for wire neighbours, matched code search, trace order and bank bases" ;;
 esac
 test "$(git rev-parse HEAD)" = "$(jq -r .head.sha "$W"/pr$n.json)"
 test "$(git branch --show-current)" = "$(jq -r .head.ref "$W"/pr$n.json)"
 git add README.md SHA256SUMS check.sh
 if [ "$n" = 56 ]; then git add wd_csd_v6_triton.py test_v6_cpu.py; else git add verify_tfp6_s8_codesign.py; fi
 git diff --cached --check
 git diff --cached --stat
 git show :./README.md > "$W"/staged$n.md
 printf '%s\n' "$msg" > "$W"/msg$n.txt
 python3 -I -B "$GATE" --dupes --strict "$W"/staged$n.md "$W"/msg$n.txt |tee "$W"/gate-stage$n.log
 grep -q '0 failure(s), 0 warning(s)' "$W"/gate-stage$n.log
 sha256sum -c SHA256SUMS
done
