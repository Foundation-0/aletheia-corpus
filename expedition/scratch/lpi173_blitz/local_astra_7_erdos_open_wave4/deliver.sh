#!/usr/bin/env bash
set -euo pipefail
cd "$W"
for report in all.log final2.log fivefinal.log trfinal.log; do
  grep -Fqx 'Fresh replay passed' "$report"
  grep -Fqx 'Replay with imports passed' "$report"
done
grep -h "^'Erdos700" all.log final2.log fivefinal.log trfinal.log > public.axioms
cmp r1 r2
cmp r2 r3
sha256sum -c <(tail -n 2 SHA256SUMS)
cd "$S"
bash -n verify.sh
sed -n '/^from pathlib/,/^print("Checked/p' verify.sh | python3 -I -B - "$W/public.axioms"
sha256sum -c <(head -n 8 "$W/SHA256SUMS")
git diff --exit-code
git diff --cached --check
cd "$R"
test "$(git branch --show-current)" = 'feat/erdos-open-solves-wave4'
test "$(git rev-parse HEAD)" = 7e3f3369c5d14cf56bb27ded4ca5afc6ae5ef4c7
test "$(git diff --cached --name-only | wc -l)" = 8
git diff --cached --name-only | grep '^studies/erdos-open-solves-wave4/' | sort > "$W/ready"
diff -u <(head -n 8 "$W/SHA256SUMS" | awk '{print "studies/erdos-open-solves-wave4/" $2}' | sort) "$W/ready"
git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "Prove the exact close-triple formula and five-prime minima for Erdős 700(a)"
git diff-tree --no-commit-id --name-only -r HEAD | sort | diff -u "$W/ready" -
test -z "$(git status --porcelain -uall)"
git status -sb
git log -1 --format='%H %an %ae%n%s'
cd "$W"
{
  echo 'Erdős #700(a) — two sharp variants. Onishi previously gave general criteria. Part (c) stays open.'
  echo 'For primes p<q<r with (r-p)²<p, the exact minimum is p, q or pq according to three gap tests.'
  echo 'Five distinct primes give least product 21630 and least largest prime 37 uniquely at 48174. Nine proposed examples fail.'
  echo 'Lean 4.36.0 with Mathlib, 36 public theorems and 113 private lemmas. All axiom audits and eight replays passed.'
  echo "Commit $(git -C "$R" rev-parse HEAD) on $(git -C "$R" branch --show-current), local only."
  echo "Stage $S"
  echo "PR body $W/PR_BODY.md"
  echo "Checksums $W/SHA256SUMS"
  echo "Python parity SHA-256 $(sha256sum r1 | cut -d ' ' -f1)"
  cat SHA256SUMS
} > SUMMARY.md
test "$(wc -l < SUMMARY.md)" -le 20
cat SUMMARY.md
sha256sum SHA256SUMS
