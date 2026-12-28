#!/bin/bash
set -e
W=$(cd "$(dirname "$0")" && pwd); D=$W/../deliverable
rm -rf "$D"; mkdir -p "$D/FmmRigidity"
cp "$W"/pkg/{lakefile.toml,lean-toolchain,lake-manifest.json,FmmRigidity.lean,AxiomAudit.lean} "$D/"
cp "$W"/pkg/FmmRigidity/*.lean "$D/FmmRigidity/"
cp "$W"/docs/{README.md,PR_BODY.md} "$D/"
cp "$W"/upstream/LICENSE.mat_mul "$D/"
printf '.lake/\n' > "$D/.gitignore"
cd "$D"; find . -type f ! -name SHA256SUMS | sed 's#^\./##' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS
