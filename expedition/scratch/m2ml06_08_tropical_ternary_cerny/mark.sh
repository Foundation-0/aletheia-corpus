set -eu
checker="$r/scripts/breakthrough_autopeel_check.py"
cid=m2ml06_08_tropical_ternary_cerny
python3 -I -B "$checker" --state "$s/peel_state.json" --mark-peeled "$cid" --treatise "$s/SOP27_WHY_PEEL_M2ML06_08.md"
python3 -I -B "$checker" --state "$s/peel_state.json" --mark-peeled "${cid}__emergence" --treatise "$s/SOP27_WHY_PEEL_M2ML06_08_D2.md"
python3 -I -B "$checker" --scan | grep -E "breakthroughs=|m2ml06_08"
