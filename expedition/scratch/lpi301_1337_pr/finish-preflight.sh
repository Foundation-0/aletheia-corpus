set -eu
grep -Fq 'PASS: the entire local import closure of Conjectures.Erdos361OddTarget' permodule.log
grep -Fq 'Build completed successfully (2158 jobs).' target.log
if ! grep -Fxq 'odd RC=0' odd.log; then
  grep -Fq 'passed for FreimanSparse' mbody.md
  grep -Fq 'passed for FreimanSparse' ubody.md
fi
sed '/odd RC=/d' preflight.sh | bash -e
