#!/bin/bash
# Slow per-repo code search (code search API: 10 req/min)
out=n0_code_search.log; : > $out
for r in Caleshu/math-conjectures blakestone-x/math Matthew-Eucaristo/math-problems the-omega-institute/trureturing 1337isnot1337/solved-conjectures google-deepmind/formal-conjectures; do
 for q in 15484 "strong chromatic" "Ore degree" "Ore-degree" 38967 "rainbow independent" "chromatic index"; do
  res=$(gh search code "$q" --repo $r --limit 30 --json path -q '.[].path' 2>&1 | tr '\n' ' ')
  echo "$r | code '$q' | ${res:-<no hits>}" >> $out
  sleep 7
 done
done
for r in Caleshu/math-conjectures blakestone-x/math Matthew-Eucaristo/math-problems the-omega-institute/trureturing 1337isnot1337/solved-conjectures google-deepmind/formal-conjectures; do
 for q in 15484 "strong chromatic" "Ore-degree" 38967 "rainbow independent"; do
  res=$(gh search issues "$q" --repo $r --include-prs --limit 30 --json number,title,state -q '.[] | "#\(.number)[\(.state)] \(.title)"' 2>&1 | tr '\n' ';')
  echo "$r | issues '$q' | ${res:-<no hits>}" >> $out
  sleep 3
 done
done
echo DONE >> $out
