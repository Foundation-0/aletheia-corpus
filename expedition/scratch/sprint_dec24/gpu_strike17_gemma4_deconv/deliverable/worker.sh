#!/bin/bash
set -eu
P="$HOME/.venvs/aletheia-gpu/bin/python3"
rc=0
"$P" -I -B -u launch.py "$@" || rc=$?
mem=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits)
echo "$* rc=$rc post_exit_mib=$mem" | tee -a ../post.log
test "$mem" -lt 50
exit "$rc"
