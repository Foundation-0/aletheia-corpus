#!/bin/bash
# 3-mode parity: each mode runs in its own copy of deliverable/, in parallel; prints exits and hashes
W=$(cd "$(dirname "$0")" && pwd); D=$(mktemp -d); export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
n=0; for f in "-I -B" "-I -O -B" "-I -B -W error"; do n=$((n+1)); (
  cp -r "$W/deliverable" $D/m$n; cd $D/m$n; s=$SECONDS
  python3 $f verify_continuum_suite.py >$D/suite$n 2>$D/err$n; a=$?
  python3 $f check_certificate.py certificates/*.json >$D/check$n 2>>$D/err$n; b=$?
  diff -r certificates "$W/deliverable/certificates" >/dev/null; c=$?
  echo "mode [$f] suite=$a checker=$b certs_identical=$c stderr_bytes=$(wc -c <$D/err$n) secs=$((SECONDS-s)) suite_sha=$(sha256sum <$D/suite$n|cut -c1-64) check_sha=$(sha256sum <$D/check$n|cut -c1-64)" ) & done; wait
echo "$D"
