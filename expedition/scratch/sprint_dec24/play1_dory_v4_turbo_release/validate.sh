#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
H="$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4"
(cd "$H" && sha256sum -c SHA256SUMS) > evidence/hf-check.log
(cd github_engine_pkg && sha256sum -c SHA256SUMS) > evidence/github-check.log
wc -l evidence/{hf,github}-check.log
rc=0
bash dry-run.sh > evidence/dry-run.log 2>&1 || rc=$?
cat evidence/dry-run.log
echo "$rc" > evidence/dry-run.rc
exit "$rc"
