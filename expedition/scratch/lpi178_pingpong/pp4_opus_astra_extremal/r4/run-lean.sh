set -eu
export LEAN_PATH="$PWD"
lean --version >version.log
sha256sum "$L.lean" >source.sha256
run_step() {
  local log=$1
  shift
  local start=$(date +%s)
  echo "start $log $(date -u)" >>receipt
  local rc=0
  "$@" >"$log.log" 2>&1 || rc=$?
  echo "$log rc=$rc $(($(date +%s)-start))s" | tee -a receipt
  if test "$rc" != 0; then head -80 "$log.log"; return "$rc"; fi
}
run_step build lean -j3 -DwarningAsError=true -o "$L.olean" "$L.lean"
run_step fresh leanchecker --fresh -v "$L" &
freshpid=$!
run_step replay leanchecker -v "$L"
wait "$freshpid"
sha256sum --check source.sha256
