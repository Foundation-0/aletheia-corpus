#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d .controls.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
reject_change() {
  local label=$1 source=$2 transform=$3 match=$4
  sed "$transform" "$source" > "$scratch/mutant.py"
  if cmp -s "$source" "$scratch/mutant.py"; then exit 2; fi
  if python3 -I -O -B -W error "$scratch/mutant.py" >"$scratch/log" 2>&1; then
    echo "Unexpected success $label"
    exit 1
  fi
  grep -Fq "ArithmeticError: $match" "$scratch/log" || grep -Fq "ValueError: $match" "$scratch/log"
  echo "Rejected $label"
}
reject_change 'reversed telescope' verify.py 's/sub(old, z)/sub(z, old)/' telescope
reject_change 'weakened cut' verify.py 's/ok = min(slack)>=0/ok = min(slack)>=-1/' 'cut vs table'
reject_change 'missing circulation sign' verify.py 's/2\*(b-a)\*h\*h/2*(a-b)*h*h/' curl
reject_change 'free reset' verify.py 's/(1,-2)/(1,0)/' potential
reject_change 'swapped left and right projections' independent.py 's/x\*left_z\[j\]+y\*z_right\[i\]/x*z_right[i]+y*left_z[j]/' residual
reject_change 'permission omitted' extensions.py 's/if permission else/if ready else/' partition
reject_change 'wrong parity sign' verify_parity.py 's/expected = (Fraction(-3, 8)/expected = (Fraction(3, 8)/' 'small three-way check'
