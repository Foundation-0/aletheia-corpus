set -eu
d=$(mktemp -d)
cp ClocklessPareto.lean "$d/"
cd "$d"
export LEAN_PATH="$d"
time lean -o ClocklessPareto.olean ClocklessPareto.lean
time timeout 55 leanchecker -v --fresh ClocklessPareto
