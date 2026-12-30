#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
source env.sh
mkdir -p evidence
if [[ "${1:-}" == "--elaborate" ]]; then
  cp ../../raw/mit_gln_challenge.lean Challenge.lean
  jq -r '.theorem_names[]' ../../raw/mit_gln_comparator.json > evidence/all_names.txt
  lean -j2 -o Challenge.olean Challenge.lean > evidence/elaboration.log 2>&1
  lean -j2 Extract.lean > evidence/extraction.log 2>&1
  lean -j2 Premises.lean > evidence/premises.log 2>&1
  lean -j2 Dump.lean > evidence/dump.log 2>&1
  bash offlist.sh > evidence/offlist.log 2>&1
fi
test -s evidence/offlist.ndjson
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' evidence/offlist.log)" -eq 2
lean -j1 Standalone.lean > evidence/standalone.log 2>&1
cat evidence/standalone.log
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' evidence/standalone.log)" -eq 4
test -s evidence/types.ndjson
for mode in normal optimized warnings; do
  flags=(-I -B)
  if [[ $mode == optimized ]]; then flags=(-I -O -B); fi
  if [[ $mode == warnings ]]; then flags=(-I -B -W error); fi
  {
    python3 "${flags[@]}" classify_516_targets.py
    python3 "${flags[@]}" audit_graph.py
    python3 "${flags[@]}" small_checks.py
    python3 "${flags[@]}" render_report.py
    sha256sum targets_516_catalog.json comparator_3858.json layers.md audit_516.json result_closures.json CLAUSES.md DEFINITIONS.md coverage.md topic_scan.json offlist_closures.json results_reachability.json ISSUES.md DOOR2_516_TARGETS_AND_CLOSED_DOORS_REPORT.md
  } > "evidence/r4-$mode.txt"
done
cmp evidence/r4-normal.txt evidence/r4-optimized.txt
cmp evidence/r4-normal.txt evidence/r4-warnings.txt
cat evidence/r4-normal.txt
