#!/bin/sh
# usage: run.sh DIR CMD... ; read-only root, no network, only blood_tc + blood_probe writable
W=$(cd "$(dirname "$0")/.." && pwd); D=$1; shift
exec bwrap --ro-bind / / --dev /dev --proc /proc --unshare-net --unshare-pid --bind "$W/blood_tc" "$W/blood_tc" --bind "$W/blood_probe" "$W/blood_probe" \
  --setenv HOME "$W/blood_tc/home" --setenv TMPDIR "$W/blood_tc/tmp" --setenv BLOOD_CACHE_DIR "$W/blood_tc/cache" --setenv BLOOD_TOOLCHAIN local \
  --setenv PATH "$W/blood_tc/root/bin:/usr/bin" --chdir "$D" "$@"
